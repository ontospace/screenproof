import { readFileSync, statSync } from "node:fs"
import { resolve } from "node:path"
import { setImmediate } from "node:timers/promises"
import { languageOf } from "../lang/registry"
import { computeDigest } from "../receipt"
import { createAstCache, loadTypeScript, type AstCache, type TsModule, type TsSourceFile } from "../verify/ast-utils"
import { createVcCache, type VcCache } from "../verify/cache"
import { resolvePoolConcurrency } from "../verify/pool"
import { DEFAULT_SOLVER_TIMEOUT_MS } from "../verify/timeouts"
import { parseContracts } from "../verify/ts-dafny/contracts"
import { collectFnEntries } from "../verify/ts-dafny/lower-stmt-decls"
import type { ContractDirective, ContractFinding, TsDafnyVerifyResult } from "../verify/ts-dafny/types"
import { verifyTsModuleWithBayleaf } from "../verify/ts-dafny/verify"
import { EXIT_CANCELLED, EXIT_FAIL, EXIT_INCONCLUSIVE, EXIT_OK, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { createDeadlineSignal } from "./commands-doctor"
import { checkContractCoverage, type ContractCoverageIssue } from "./contracts-coverage"
import { writeContractsReport, type ContractFileResult } from "./contracts-report"
import { contractDisplayPath, includesContractShard, MAX_TIMER_MS, parseContractShard, resolveContractTargets, type ContractTarget } from "./contracts-targets"

const validateOptions = (cli: ParsedCli): void => {
  if (cli.format !== undefined && cli.format !== "json" && cli.format !== "pretty") throw new Error("The contracts command accepts --format pretty or --format json.")
  if (cli.json && cli.format === "pretty") throw new Error("--json conflicts with --format pretty.")
  if (cli.noCache && cli.cacheDir !== undefined) throw new Error("Use --no-cache or --cache-dir.")
  if (cli.cacheDir === "") throw new Error("--cache-dir requires a directory path.")
  if ((cli.timeout ?? 0) > MAX_TIMER_MS - 500 || (cli.maxDuration ?? 0) > MAX_TIMER_MS) throw new Error("Timeout or maximum duration is out of range.")
}

const sourceReader = (signal: AbortSignal) => {
  const texts = new Map<string, string | undefined>()
  return (path: string): string | undefined => {
    signal.throwIfAborted()
    if (texts.has(path)) return texts.get(path)
    let text: string | undefined
    try {
      if (statSync(path, { throwIfNoEntry: false })?.isFile()) text = readFileSync(path, "utf8")
    } catch (error: unknown) {
      const code = (error as NodeJS.ErrnoException).code
      if (code !== "ENOENT" && code !== "ENOTDIR") throw error
    }
    texts.set(path, text)
    return text
  }
}

const contractCache = (cli: ParsedCli, rootDir: string): VcCache => {
  if (!cli.noCache) return createVcCache(cli.cacheDir === undefined ? { repoRoot: rootDir } : { diskDir: resolve(cli.cacheDir) })
  return {
    ...createVcCache(),
    get: () => undefined,
    has: () => false,
    set: (_key, value) => ({ ...value, cachedAtMs: Date.now() }),
  }
}

interface FileRun {
  readonly seed: number
  readonly target: ContractTarget
  readonly selected: boolean
  readonly timeoutMs: number
}

const fileMeta = ({ target, selected, timeoutMs }: FileRun) => ({
  filePath: target.filePath,
  selected,
  isolateAssertions: target.isolateAssertions,
  timeoutMs,
  ...(target.manifestLine !== undefined ? { manifestLine: target.manifestLine } : {}),
})

const noResult = (run: FileRun, status: ContractFileResult["status"], reason: string): ContractFileResult => ({
  ...fileMeta(run),
  status,
  reason,
  verifiedCount: 0,
  failedCount: 0,
  durationMs: 0,
  findings: [],
  counterexamples: [],
  members: [],
})

const directiveIssue = (filePath: string, directive: ContractDirective, functionDirectives: ReadonlySet<ContractDirective>): ContractFinding | undefined => {
  const location = { filePath, line: directive.line, column: directive.column }
  if (directive.kind === "skip" || directive.kind === "extern") {
    return { ...location, ruleId: "ts/trust-boundary", severity: "inconclusive", message: `The ${directive.kind} directive leaves this target incomplete.` }
  }
  if (directive.kind === "verify" && !functionDirectives.has(directive)) {
    return {
      ...location,
      ruleId: "ts/contract-error",
      severity: "inconclusive",
      message: `Attach the verify directive to a supported ${languageOf(filePath)?.displayName ?? "TypeScript"} function.`,
    }
  }
  const option = directive.expr.replaceAll(/\s+/g, " ")
  const unsupported =
    (directive.kind === "backend" && option !== "dafny") ||
    (directive.kind === "option" && option !== "string-semantics javascript-utf16" && option !== "dafny-library local" && option !== "unread-annotations error")
  return unsupported ? { ...location, ruleId: "ts/contract-error", severity: "error", message: `Unsupported contract configuration ${JSON.stringify(directive.raw)}.` } : undefined
}

const strictDirectiveIssues = (ts: TsModule, source: TsSourceFile, filePath: string): readonly ContractFinding[] => {
  const parsed = parseContracts(ts, source)
  const functionDirectives = new Set<ContractDirective>()
  if (parsed.directives.some((directive) => directive.kind === "verify")) {
    for (const entry of collectFnEntries(ts, source, parsed)) {
      for (const directive of entry.directives) functionDirectives.add(directive)
    }
  }
  return parsed.directives.flatMap((directive) => directiveIssue(filePath, directive, functionDirectives) ?? [])
}

const formatVerification = (run: FileRun, rootDir: string, code: string, res: TsDafnyVerifyResult, directiveIssues: readonly ContractFinding[]): ContractFileResult => {
  const display = (path: string) => (path === run.target.absolutePath ? run.target.filePath : contractDisplayPath(rootDir, resolve(path)))
  const findings = [...directiveIssues, ...res.findings.map((finding) => ({ ...finding, filePath: display(finding.filePath) }))]
  const receipt = res.receipt
  const engineProved =
    res.status === "verified" && res.verifiedCount > 0 && res.failedCount === 0 && receipt?.status === "verified" && receipt.assertionCount > 0 && receipt.queryDigest.length > 0
  const passed = engineProved && directiveIssues.length === 0 && res.findings.length === 0
  const status = res.status !== "verified" || passed ? res.status : directiveIssues.some((finding) => finding.severity === "error") ? "error" : "unknown"
  const reason = res.reason ?? findings[0]?.message ?? (!passed && res.status === "verified" ? "The verifier returned no complete, nonempty receipt." : undefined)
  return {
    ...fileMeta(run),
    status,
    sourceDigest: computeDigest(code),
    durationMs: res.durationMs,
    verifiedCount: res.verifiedCount,
    failedCount: res.failedCount,
    ...(res.verifiedFunctions !== undefined ? { verifiedFunctions: res.verifiedFunctions } : {}),
    ...(res.exceptionalCompletions !== undefined ? { exceptionalCompletions: res.exceptionalCompletions } : {}),
    ...(res.backendUsed !== undefined ? { backendUsed: res.backendUsed } : {}),
    ...(res.cached !== undefined ? { cached: res.cached } : {}),
    ...(passed && receipt !== undefined ? { receipt, level: "smt-proved" as const } : {}),
    ...(reason !== undefined ? { reason } : {}),
    findings,
    counterexamples: res.counterexamples.map((witness) => (witness.filePath === undefined ? witness : { ...witness, filePath: display(witness.filePath) })),
    members: res.members.map(({ name, kind, outcome }) => ({ name, kind, outcome })),
  }
}

const runFile = async (
  run: FileRun,
  rootDir: string,
  ts: TsModule,
  astCache: AstCache,
  readFile: (path: string) => string | undefined,
  cache: VcCache,
  signal: AbortSignal
): Promise<ContractFileResult> => {
  const { target } = run
  let code: string | undefined
  try {
    code = readFile(target.absolutePath)
  } catch (error: unknown) {
    return noResult(run, "invalid", `Cannot read source (${(error as NodeJS.ErrnoException).code ?? "read error"}).`)
  }
  if (code === undefined) return noResult(run, "invalid", "Cannot read source.")

  const sf = await astCache.get(target.absolutePath, code)
  const directives = strictDirectiveIssues(ts, sf, target.filePath)
  const res = await verifyTsModuleWithBayleaf(code, {
    ts,
    filePath: target.absolutePath,
    astCache,
    readFile,
    cache,
    signal,
    timeoutMs: run.timeoutMs,
    seeds: [run.seed],
    isolateAssertions: target.isolateAssertions,
  })
  return formatVerification(run, rootDir, code, res, directives)
}

export const runContractsCommand = async (cli: ParsedCli, callerSignal: AbortSignal): Promise<number> => {
  validateOptions(cli)
  const shard = parseContractShard(cli.shard)
  const json = cli.json || cli.format === "json"
  const deadline = createDeadlineSignal(callerSignal, cli.maxDuration)
  const stoppedStatus = () => (callerSignal.aborted ? "cancelled" : "timeout")
  const stopReason = () => (callerSignal.aborted ? "Verification cancelled." : "Verification exceeded --max-duration.")
  const reportBase = { shard, seed: cli.seed ?? 0, ...(cli.manifest !== undefined ? { manifest: cli.manifest } : {}) }
  try {
    const { rootDir, targets } = await resolveContractTargets(cli, deadline.signal)
    const subset = cli.manifest && cli.positionals.length ? new Set(cli.positionals.map((name) => resolve(name))) : undefined
    if (subset) {
      const declared = new Set(targets.map((target) => target.absolutePath))
      for (const path of subset) {
        if (!declared.has(path)) throw new Error("File is outside the contract manifest: " + contractDisplayPath(rootDir, path))
      }
    }
    const runs = targets.map((target): FileRun => ({
      seed: cli.seed ?? 0,
      target,
      selected: (!subset || subset.has(target.absolutePath)) && includesContractShard(shard, target.filePath),
      timeoutMs: target.timeoutMs ?? cli.timeout ?? DEFAULT_SOLVER_TIMEOUT_MS,
    }))
    const selectedCount = runs.filter((run) => run.selected).length
    const results = runs.map((run) => (run.target.error === undefined ? undefined : noResult(run, "invalid", run.target.error)))
    const pending = runs.flatMap((run, index) => (run.selected && results[index] === undefined ? [{ run, index }] : []))
    const jobs = Math.min(resolvePoolConcurrency(cli.jobs), pending.length)
    const ts = await loadTypeScript()
    const coveragePaths = cli.coverage ?? []
    const astCache = ts === undefined ? undefined : createAstCache(ts)
    const coverage: readonly ContractCoverageIssue[] | Promise<readonly ContractCoverageIssue[]> =
      coveragePaths.length === 0
        ? []
        : ts === undefined || astCache === undefined
          ? coveragePaths.map((path) => ({ code: "coverage-unavailable", filePath: path, message: "Coverage requires the TypeScript peer dependency." }))
          : checkContractCoverage(
              rootDir,
              coveragePaths,
              new Set(targets.filter((target) => target.error === undefined).map((target) => target.absolutePath)),
              ts,
              astCache,
              deadline.signal
            )
    const readFile = sourceReader(deadline.signal)
    const cache = contractCache(cli, rootDir)
    // Assign the next file to the first free slot. Queue order is stable, so the
    // report remains in input order despite differences in proof time.
    let next = 0
    const worker = async (): Promise<void> => {
      while (!deadline.signal.aborted && next < pending.length) {
        await setImmediate()
        if (deadline.signal.aborted || next >= pending.length) break
        const { run, index } = pending[next++]!
        if (ts === undefined || astCache === undefined) {
          results[index] = noResult(run, "unavailable", "The TypeScript peer dependency is unavailable.")
          continue
        }
        try {
          const result = await runFile(run, rootDir, ts, astCache, readFile, cache, deadline.signal)
          results[index] = deadline.signal.aborted ? noResult(run, stoppedStatus(), stopReason()) : result
        } catch (error: unknown) {
          results[index] = deadline.signal.aborted ? noResult(run, stoppedStatus(), stopReason()) : noResult(run, "unknown", error instanceof Error ? error.message : String(error))
        }
      }
    }
    await Promise.all(Array.from({ length: jobs }, worker))
    for (const { run, index } of pending) if (results[index] === undefined) results[index] = noResult(run, stoppedStatus(), stopReason())
    const files = results.filter((result) => result !== undefined)
    const coverageIssues = await coverage
    await setImmediate()
    const exitCode = callerSignal.aborted
      ? EXIT_CANCELLED
      : files.some((file) => file.status === "invalid") || coverageIssues.some((issue) => issue.code === "coverage-error")
        ? EXIT_USAGE
        : files.some((file) => file.status === "sat" || file.status === "error") || coverageIssues.some((issue) => issue.code === "unlisted-contracts")
          ? EXIT_FAIL
          : deadline.signal.aborted || selectedCount === 0 || files.some((file) => file.status !== "verified") || coverageIssues.length > 0
            ? EXIT_INCONCLUSIVE
            : EXIT_OK
    const reason = deadline.signal.aborted ? stopReason() : selectedCount === 0 ? "This shard has no contract targets." : undefined
    await writeContractsReport(
      {
        ...reportBase,
        passed: exitCode === EXIT_OK,
        exitCode,
        jobs,
        targetCount: targets.length,
        selectedCount,
        files,
        coverageIssues,
        ...(reason !== undefined ? { reason } : {}),
      },
      json
    )
    return exitCode
  } catch (error: unknown) {
    if (!deadline.signal.aborted) throw error
    const exitCode = callerSignal.aborted ? EXIT_CANCELLED : EXIT_INCONCLUSIVE
    await writeContractsReport({ ...reportBase, passed: false, exitCode, jobs: 0, targetCount: 0, selectedCount: 0, files: [], coverageIssues: [], reason: stopReason() }, json)
    return exitCode
  } finally {
    deadline.cleanup()
  }
}
