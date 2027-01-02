// Public entry point for zero-annotation TypeScript proofs.
import { isCodeRel, loadTypeScript, type TsSourceFile } from "../ast-utils"
import { resolvePoolConcurrency } from "../pool"
import { createVcCache } from "../cache"
import { getOrCreateDataflowProgram } from "../ts-dataflow"
import { beginQueries } from "./float-solver"
import { entryGraphs } from "./float-scope"
import { lowerProgram } from "./float-program"
import { captureSources } from "./float-replay"
import { captureScenario, runScenario } from "./float-scenario"
import { reportFloatProgram } from "./float-report"
import { AUTO_PROOF_RULE_IDS, type AutoProofFile, type AutoProofOptions, type AutoProofResult } from "./types"

export type { BranchImport, BranchScenario, BranchScenarioResult } from "./float-scenario"
export type { BranchCase, BranchInput, BranchTrace } from "./float-replay"
export { AUTO_PROOF_RULE_IDS, MAX_SAFE_INT, MIN_SAFE_INT } from "./types"
export type { AutoProofFile, AutoProofOptions, AutoProofResult, AutoProofRuleId, BranchEvidence } from "./types"

/** Run the zero-annotation rules over a symbol-resolved JavaScript control-flow model. */
export const runAutoProofs = async (files: readonly AutoProofFile[], opts: AutoProofOptions = {}): Promise<AutoProofResult> => {
  const none: AutoProofResult = { findings: [], proved: [], trustBoundary: [], coveredRuleIds: new Set() }
  if (opts.enabledRuleIds !== undefined && AUTO_PROOF_RULE_IDS.every((id) => !opts.enabledRuleIds?.has(id))) return none
  const eligible = opts.includeTests || files.every((f) => isCodeRel(f.path)) ? files : files.filter((f) => isCodeRel(f.path))
  if (eligible.length === 0) return none
  if (opts.signal?.aborted)
    return { ...none, trustBoundary: [{ surface: "auto-proof:cancelled", reason: "Auto-proof was cancelled before lowering.", mitigation: "Run auto-proof again." }] }
  const scenario = opts.branchScenario && (!opts.enabledRuleIds || opts.enabledRuleIds.has("ts/unreachable-or-assertion-fail")) ? captureScenario(opts.branchScenario) : undefined
  const chosen = scenario ? captureSources(eligible) : eligible
  const ts = await loadTypeScript()
  if (ts === undefined)
    return {
      ...none,
      trustBoundary: [{ surface: "auto-proof:typescript", reason: "TypeScript compiler is unavailable.", mitigation: "Install TypeScript to lower automatic proof obligations." }],
    }
  const program = await getOrCreateDataflowProgram(ts, chosen)
  const all: TsSourceFile[] = []
  const paths = new Map<TsSourceFile, string>()
  for (const f of chosen) {
    const sf = program.getSourceFile(f.path)
    if (sf === undefined) continue
    all.push(sf)
    if (opts.onlyFiles === undefined || opts.onlyFiles.has(f.path)) paths.set(sf, f.path)
  }
  if (paths.size === 0) return none
  const link = entryGraphs(program, all)
  const shared = beginQueries({ ...opts, cache: opts.cache ?? createVcCache({ maxMemoryEntries: 1024 }) })
  const findings: AutoProofResult["findings"][number][] = []
  const proved: AutoProofResult["proved"][number][] = []
  const trustBoundary: AutoProofResult["trustBoundary"][number][] = []
  const coveredRuleIds = new Set<string>()
  // Entries have distinct heaps. Let another file lower while a solver
  // waits, and retain source order regardless of which solver finishes first.
  const entries = [...paths]
  const reports: AutoProofResult[] = []
  let next = 0
  // Large import closures share checker nodes but not heaps. Overlapping
  // four of these retains four independent sets of loop and call stores.
  // Serialize only their execution. Do not cut the graph or the proof.
  let largeEntry = Promise.resolve()
  const analyze = async () => {
    for (let i = next++; i < entries.length && !opts.signal?.aborted; i = next++) {
      const [sf, path] = entries[i]!
      const sources = await link(sf)
      const run = async () => {
        if (opts.signal?.aborted) return
        const start = performance.now()
        const lowered = await lowerProgram(program, sources, new Set([sf]), shared)
        const mid = performance.now()
        const result = await reportFloatProgram(lowered, new Map([[sf, path]]))
        reports[i] = result
        if (process.env.SCREENPROOF_TIMINGS === "1") {
          process.stderr.write(
            JSON.stringify({
              pass: "auto-proof",
              path,
              lowerMs: Math.round(mid - start),
              solveMs: Math.round(performance.now() - mid),
              obligations: lowered.model.obligations.length,
              findings: result.findings.length,
            }) + "\n"
          )
        }
      }
      if (sources.reduce((size, file) => size + file.end, 0) >= 65536) {
        largeEntry = largeEntry.then(run)
        await largeEntry
      } else await run()
    }
  }
  await Promise.all(Array.from({ length: Math.min(entries.length, 4, resolvePoolConcurrency()) }, analyze))
  for (const report of reports) {
    if (!report) continue
    findings.push(...report.findings)
    proved.push(...report.proved)
    trustBoundary.push(...report.trustBoundary)
    for (const id of report.coveredRuleIds) coveredRuleIds.add(id)
  }
  const branchScenario = scenario && !opts.signal?.aborted ? await runScenario(program, chosen, new Set(paths.values()), scenario, shared) : undefined
  return {
    findings,
    proved,
    trustBoundary,
    coveredRuleIds,
    ...(branchScenario ? { branchScenario } : {}),
    ...(opts.explainBranches ? { branches: reports.flatMap((r) => r?.branches ?? []) } : {}),
  }
}
