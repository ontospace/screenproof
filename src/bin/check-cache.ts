import type { ProjectSnapshot, ScreenproofConfig } from "../kernel/types"
import { computeAnalysisCacheKey, resolveAnalysisCacheDir, type AnalysisCacheKeyInput } from "../verify/analysis-cache"
import { findBayleafBinary, getBayleafVersion } from "../verify/bayleaf"
import { canUseBayleafNodeForSmt, getBayleafNodeVersionTag, getBayleafNodeZ3VersionTag, prepareBayleafNode } from "../verify/bayleaf-node"
import { getZ3Version } from "../verify/smt"
import { loadTypeScript, isCodeRel } from "../verify/ast-utils"
import { getCliVersion, type ParsedCli } from "./cli-args"
import { getBayleafWasmTag } from "./commands-doctor"
import { isFuzzableMachineSource } from "../standard/fuzz-probe"

interface CacheInput extends Pick<AnalysisCacheKeyInput, "features" | "chart" | "onlyFiles" | "machines"> {
  readonly config: ScreenproofConfig
  readonly cli: ParsedCli
  readonly snapshot: ProjectSnapshot
  readonly bypass: boolean
  readonly signal: AbortSignal
  readonly skipSmt: boolean
}

/** Cache only closed, static snapshots. Runtime code can consult files and
 * process state that aren't in the scan, so its observations are never reused. */
export const analysisCacheFor = async (input: CacheInput) => {
  const { config, cli, snapshot, signal, skipSmt, features, chart, onlyFiles, machines } = input
  const { files, rootDir } = snapshot
  if (
    input.bypass ||
    cli.noCache ||
    cli.skip.size ||
    cli.crawl !== undefined ||
    config.plugins?.length ||
    config.frameworkPlugins?.length ||
    machines.length ||
    signal.aborted ||
    cli.watch ||
    cli.fix ||
    cli.maxDuration !== undefined ||
    cli.maxFiles !== undefined
  )
    return
  for (const file of files) {
    const source = snapshot.readFile(file)
    if (source === undefined || (isCodeRel(file) && isFuzzableMachineSource(source))) return
  }
  if (!skipSmt && canUseBayleafNodeForSmt({})) await prepareBayleafNode(signal)
  const solver = skipSmt ? ["no-smt"] : [getZ3Version(), getBayleafNodeVersionTag(), getBayleafNodeZ3VersionTag(), findBayleafBinary() ? getBayleafVersion() : getBayleafWasmTag()]
  const ts = await loadTypeScript()
  if (!ts || signal.aborted) return
  const solverVersionTag = JSON.stringify([ts.version, ...solver, process.env.BAYLEAF_MODE, process.env.BAYLEAF_PATH, process.env.Z3_PATH])
  const options: AnalysisCacheKeyInput = {
    packageVersion: getCliVersion(),
    rootDir,
    config,
    profile: cli.profile,
    runs: cli.runs,
    seed: cli.seed,
    twice: cli.twice,
    solverVersionTag,
    timeoutMs: cli.timeout ?? config.engines?.smtTimeoutMs,
    seeds: cli.seeds,
    checkMutations: cli.checkMutations,
    entry: cli.entry,
    features,
    onlyFiles,
    chart,
    machines,
    files,
  }
  const key = computeAnalysisCacheKey({ ...options, readFile: snapshot.readFile })
  return { key, dir: resolveAnalysisCacheDir(rootDir, cli.cacheDir), unchanged: () => computeAnalysisCacheKey(options) === key }
}
