// Batched per-file Bayleaf verification with vacuity guards, VC caching, and human counterexamples.
import { loadTypeScript } from "./../ast-utils"
import { proveDafnyWithBayleaf, type BayleafMemberOutcome } from "./../bayleaf"
import { createVcCache } from "./../cache"
import { sanitizeSolverCounterexample } from "./../counterexample-human"
import { runPool } from "./../pool"
import { checkDafnyVacuity } from "./../vacuity"
import { resolveCrossModuleUnit } from "./cross-module"
import { emitTsModuleDafny } from "./emit"
import { lowerTsModule } from "./lower-stmt"
import type { ContractFinding, TranslatedCounterexample, TsDafnyVerifyOptions, TsDafnyVerifyResult } from "./types"

const translateCounterexamples = (
  members: readonly BayleafMemberOutcome[],
  fallbackCe: string | undefined,
  memberMap: ReadonlyMap<string, { readonly name: string; readonly line: number; readonly filePath: string }>
): readonly TranslatedCounterexample[] => {
  const out: TranslatedCounterexample[] = []
  for (const m of members) {
    if (m.outcome !== "Errors") continue
    const cleanName = m.name.replace(/^[^.]+\./, "")
    const info = memberMap.get(m.name) ?? memberMap.get(cleanName)
    const clean = sanitizeSolverCounterexample(m.counterexample)
    const where = info !== undefined ? `${info.name} (line ${info.line})` : cleanName
    out.push({
      ...(info !== undefined ? { functionName: info.name, line: info.line } : {}),
      message: clean !== undefined ? `Contract violation in ${where}: ${clean}` : `Contract violation in ${where}: postcondition could not be proved.`,
    })
  }
  if (out.length === 0 && fallbackCe !== undefined) {
    const clean = sanitizeSolverCounterexample(fallbackCe)
    out.push({ message: clean ?? "Contract violation: postcondition could not be proved." })
  }
  return out
}

const makeEmptyResult = (
  filePath: string,
  status: TsDafnyVerifyResult["status"],
  startedAt: number,
  reason: string,
  extra: Partial<TsDafnyVerifyResult> = {}
): TsDafnyVerifyResult => ({
  filePath,
  status,
  verifiedCount: 0,
  failedCount: 0,
  members: [],
  findings: [],
  trustBoundary: [],
  counterexamples: [],
  dfySource: "",
  durationMs: Date.now() - startedAt,
  reason,
  ...extra,
})

/** Compile and verify a single TypeScript module's contracts against Bayleaf in one batched call. */
export const verifyTsModuleWithBayleaf = async (code: string, opts: TsDafnyVerifyOptions = {}): Promise<TsDafnyVerifyResult> => {
  const startedAt = Date.now()
  const filePath = opts.filePath ?? "module.ts"
  const ts = await loadTypeScript(opts.ts)
  if (ts === undefined) return makeEmptyResult(filePath, "unavailable", startedAt, "typescript peer dependency is unavailable")

  const unit = resolveCrossModuleUnit({
    ts,
    entryPath: filePath,
    entryCode: code,
    ...(opts.files !== undefined ? { files: opts.files } : {}),
    ...(opts.readFile !== undefined ? { readFile: opts.readFile } : {}),
    ...(opts.astCache !== undefined ? { astCache: opts.astCache } : {}),
    maxDepth: opts.resolveImports === false ? 0 : 4,
  })
  const mod = lowerTsModule(ts, unit.entry, unit.dependencies)

  const assumeErrors = mod.findings.filter((f) => f.ruleId === "ts/contract-assume-forbidden")
  if (assumeErrors.length > 0) {
    return makeEmptyResult(filePath, "error", startedAt, assumeErrors[0]!.message, {
      failedCount: assumeErrors.length,
      findings: mod.findings,
      trustBoundary: mod.trustNotes,
    })
  }

  const emitted = emitTsModuleDafny(mod)
  const contractFns = mod.functions.filter((f) => f.hasContracts)
  if (contractFns.length === 0) {
    return makeEmptyResult(filePath, "skipped", startedAt, "no contract-bearing functions found", {
      findings: mod.findings,
      trustBoundary: mod.trustNotes,
      dfySource: emitted.dfySource,
    })
  }

  if (!opts.skipVacuityCheck) {
    const vac = checkDafnyVacuity(emitted.dfySource)
    if (vac.vacuous) {
      const finding: ContractFinding = {
        ruleId: "ts/contract-error",
        severity: "error",
        message: `Vacuous contract rejected: ${vac.reasons.join("; ")}`,
        filePath,
        line: contractFns[0]?.line ?? 1,
        column: 1,
      }
      return makeEmptyResult(filePath, "unknown", startedAt, finding.message, {
        findings: [...mod.findings, finding],
        trustBoundary: mod.trustNotes,
        dfySource: emitted.dfySource,
      })
    }
  }

  const cache = opts.cache ?? createVcCache()
  const seeds = opts.seeds && opts.seeds.length > 0 ? opts.seeds : [0]
  let lastRes: Awaited<ReturnType<typeof proveDafnyWithBayleaf>> | undefined
  for (const seed of seeds) {
    lastRes = await proveDafnyWithBayleaf(emitted.dfySource, {
      fileName: `${mod.name}.dfy`,
      timeoutMs: opts.timeoutMs ?? 15_000,
      seed,
      ruleId: "ts-dafny/contract",
      backend: opts.backend ?? "auto",
      ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      cache,
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
      skipVacuityCheck: opts.skipVacuityCheck === true,
    })
    if (lastRes.status !== "verified") break
  }

  const res = lastRes!
  const counterexamples = res.status === "sat" ? translateCounterexamples(res.members, res.counterexample, emitted.memberMap) : []
  const verifiedCount = res.members.length > 0 ? res.members.filter((m) => m.outcome === "Correct").length : res.status === "verified" ? contractFns.length : 0
  const failedCount = res.members.length > 0 ? res.members.filter((m) => m.outcome === "Errors").length : res.status === "sat" ? 1 : 0
  const violationFindings: ContractFinding[] = counterexamples.map((ce) => ({
    ruleId: "ts/contract-violation",
    severity: "error",
    message: ce.message,
    filePath,
    line: ce.line ?? 1,
    column: 1,
    ...(ce.functionName !== undefined ? { functionName: ce.functionName } : {}),
  }))
  const firstCe = counterexamples[0]?.message

  return {
    filePath,
    status: res.status,
    ...(res.backendUsed !== undefined ? { backendUsed: res.backendUsed } : {}),
    verifiedCount,
    failedCount,
    members: res.members,
    findings: [...mod.findings, ...violationFindings],
    trustBoundary: mod.trustNotes,
    ...(firstCe !== undefined ? { counterexample: firstCe } : {}),
    counterexamples,
    dfySource: emitted.dfySource,
    durationMs: Date.now() - startedAt,
    ...(res.cached !== undefined ? { cached: res.cached } : {}),
    ...(res.reason !== undefined ? { reason: res.status === "sat" && firstCe !== undefined ? firstCe : res.reason } : {}),
    ...(res.receipt !== undefined ? { receipt: res.receipt } : {}),
  }
}

/** Verify multiple TypeScript files with bounded concurrency, sharing AST and VC caches. */
export const verifyTsFilesWithBayleaf = async (
  files: readonly { readonly filePath: string; readonly code: string }[],
  opts: Omit<TsDafnyVerifyOptions, "filePath"> = {}
): Promise<readonly TsDafnyVerifyResult[]> => {
  const fileMap = new Map(files.map((f) => [f.filePath, f.code]))
  const cache = opts.cache ?? createVcCache()
  return runPool(
    files,
    (f, _idx, signal) =>
      verifyTsModuleWithBayleaf(f.code, {
        ...opts,
        filePath: f.filePath,
        cache,
        files: opts.files ?? fileMap,
        ...(signal !== undefined ? { signal } : {}),
      }),
    { ...(opts.signal !== undefined ? { signal: opts.signal } : {}) }
  )
}
