import { readSource } from "../lang/sources"
// Core verification facade wiring lazy EngineProviders, shared TS AST cache, and zero-lsc proveUiMachineSource.
import type { EngineProviders } from "../kernel/runner"
import { createPluginAstSync } from "../plugins/ast"
import type { EngineReceipt, ProofLevel } from "../receipt"
import type { SharedAstCache, TsModule } from "./ast-utils"
import { getBayleafVersion, proveDafnyWithBayleaf, type BayleafBackend, type BayleafMemberOutcome } from "./bayleaf"
import { createVcCache, type VcCache } from "./cache"
import { findConcreteMachineCounterexample, sanitizeSolverCounterexample } from "./counterexample-human"
import { emitDafnyFromHir } from "./emitter"
import { lowerTypeScriptToHir, type HirModule } from "./hir"
import { getZ3Version, runZ3Smt2 } from "./smt"
import { checkDafnyVacuity } from "./vacuity"

export interface VerifyProvidersOptions {
  readonly cache?: VcCache
  readonly cacheDir?: string
  readonly astCache?: SharedAstCache
  readonly ts?: TsModule
  readonly z3Path?: string
  readonly bayleafPath?: string
  readonly bayleafBackend?: BayleafBackend
  readonly signal?: AbortSignal
}

/** Build `EngineProviders` backed by lazy standalone `z3` and dual native/WASM `bayleaf` (zero startup subprocess tax). */
export const createVerifyProviders = (opts: VerifyProvidersOptions = {}): EngineProviders => {
  const cache = opts.cache ?? (opts.cacheDir !== undefined ? createVcCache({ diskDir: opts.cacheDir }) : createVcCache())
  let cachedVersionTag: string | undefined
  const getVersionTag = (): string => {
    if (cachedVersionTag === undefined) {
      cachedVersionTag = `${getZ3Version(opts.z3Path)}|${getBayleafVersion(opts.bayleafPath)}`
    }
    return cachedVersionTag
  }
  const tsMod = opts.ts
  return {
    solverVersionTag: "lazy",
    source: readSource,
    ...(opts.signal ? { signal: opts.signal } : {}),
    ...(opts.astCache !== undefined ? { astCache: opts.astCache } : {}),
    ...(tsMod !== undefined ? { ts: tsMod, parseAst: async (rel: string, source: string) => await createPluginAstSync(tsMod, rel, source, undefined, opts.astCache) } : {}),
    smtCheck: async (smt2, smtOpts) => {
      const res = await runZ3Smt2(smt2, {
        logic: smtOpts.logic,
        ...(smtOpts.timeoutMs !== undefined ? { timeoutMs: smtOpts.timeoutMs } : {}),
        seed: smtOpts.seed,
        cache,
        ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
        ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
      })
      getVersionTag()
      return {
        status: res.status,
        ...(res.model !== undefined ? { model: res.model } : {}),
        ...(res.reason !== undefined ? { reason: res.reason } : {}),
      }
    },
    bayleafProve: async (dfySource, blOpts) => {
      const res = await proveDafnyWithBayleaf(dfySource, {
        ...(blOpts.timeoutMs !== undefined ? { timeoutMs: blOpts.timeoutMs } : {}),
        cache,
        backend: opts.bayleafBackend ?? "auto",
        ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
        ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
        ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
      })
      getVersionTag()
      return {
        status: res.status,
        ...(res.counterexample !== undefined ? { model: res.counterexample } : {}),
        ...(res.reason !== undefined ? { reason: res.reason } : {}),
      }
    },
  }
}

export interface ProveUiMachineOptions {
  readonly fileName?: string
  readonly ruleId?: string
  readonly timeoutMs?: number
  readonly seed?: number
  readonly backend?: BayleafBackend
  readonly bayleafPath?: string
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface ProveUiMachineResult {
  readonly ok: boolean
  readonly status: "proved" | "refuted" | "unsupported" | "vacuous" | "timeout" | "unknown" | "unavailable"
  readonly level: ProofLevel | "unverified"
  readonly hir: HirModule
  readonly dfy: string
  readonly counterexample?: string
  readonly reason?: string
  readonly receipt?: EngineReceipt
  readonly backendUsed?: "native" | "wasm"
  readonly cached?: boolean
  readonly unsupported: readonly string[]
}

const SAFE_INT_LEMMA_RE = /(?:^|\.)UiMachine(?:Init|Update)SafeIntegers(?:$|\.)/
const SAFE_INT_BOUND_MSG = "Safe-integer representation bound exceeded; invariant not refuted."

const isSafeIntOnlyFailure = (members: readonly BayleafMemberOutcome[]): boolean => {
  const failed = members.filter((m) => m.outcome === "Errors")
  return failed.length > 0 && members.every((m) => m.outcome === "Correct" || (m.outcome === "Errors" && SAFE_INT_LEMMA_RE.test(m.name)))
}

/**
 * Prove a flat-export UI machine directly from TypeScript source with ZERO `lsc` dependency:
 * TypeScript AST -> SSA-HIR -> Dafny `.dfy` -> vacuity check -> Bayleaf proof + receipt.
 */
export const proveUiMachineSource = async (source: string, opts: ProveUiMachineOptions = {}): Promise<ProveUiMachineResult> => {
  const fileName = opts.fileName ?? "machine.ts"
  const ruleId = opts.ruleId ?? `screenproof/ui-machine/${fileName}`
  const hir = await lowerTypeScriptToHir(source, fileName)
  if (hir.unsupported.length > 0) {
    return {
      ok: false,
      status: "unsupported",
      level: "unverified",
      hir,
      dfy: "",
      reason: `HIR lowering failed closed: ${hir.unsupported[0]}`,
      unsupported: hir.unsupported,
    }
  }
  if (hir.machine === undefined) {
    return {
      ok: false,
      status: "unsupported",
      level: "unverified",
      hir,
      dfy: "",
      reason: "source does not export flat UI machine functions (init, update, invariant)",
      unsupported: ["missing exported init/update/invariant"],
    }
  }
  const emitted = emitDafnyFromHir(hir, { emitPreservationLemmas: true, emitLawLemmas: true })
  if (!emitted.ok) {
    // Failure to encode all JavaScript inputs in Dafny leaves the universal
    // claim open. A concrete reachable violation of the source HIR is still
    // decisive. Absence of a witness in this search proves nothing.
    const witness = opts.signal?.aborted ? undefined : findConcreteMachineCounterexample(hir)
    if (witness)
      return {
        ok: false,
        status: "refuted",
        level: "bounded-model-checked",
        hir,
        dfy: emitted.dfy,
        reason: witness.summary,
        counterexample: witness.trace,
        unsupported: emitted.unsupported,
      }
    return {
      ok: false,
      status: "unsupported",
      level: "unverified",
      hir,
      dfy: emitted.dfy,
      reason: `Dafny emission failed closed: ${emitted.unsupported[0] ?? "unsupported construct"}`,
      unsupported: emitted.unsupported,
    }
  }
  const vacuity = checkDafnyVacuity(emitted.dfy)
  if (vacuity.vacuous) {
    return {
      ok: false,
      status: "vacuous",
      level: "unverified",
      hir,
      dfy: emitted.dfy,
      reason: `vacuous proof obligation rejected: ${vacuity.reasons.join("; ")}`,
      unsupported: [],
    }
  }
  const proof = await proveDafnyWithBayleaf(emitted.dfy, {
    fileName: fileName.replace(/\.(?:tsx|ts|jsx|js)$/, ".dfy"),
    ruleId,
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    seed: opts.seed ?? 0,
    backend: opts.backend ?? "auto",
    ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
  })
  if (proof.status === "verified") {
    return {
      ok: true,
      status: "proved",
      level: "smt-proved",
      hir,
      dfy: emitted.dfy,
      ...(proof.receipt !== undefined ? { receipt: proof.receipt } : {}),
      ...(proof.backendUsed !== undefined ? { backendUsed: proof.backendUsed } : {}),
      cached: proof.cached ?? false,
      unsupported: [],
    }
  }
  const mappedStatus = proof.status === "sat" ? "refuted" : proof.status === "timeout" ? "timeout" : proof.status === "unavailable" ? "unavailable" : "unknown"
  const humanCe = mappedStatus === "refuted" ? findConcreteMachineCounterexample(hir) : undefined
  if (mappedStatus === "refuted" && humanCe === undefined && isSafeIntOnlyFailure(proof.members)) {
    return {
      ok: false,
      status: "unsupported",
      level: "unverified",
      hir,
      dfy: emitted.dfy,
      reason: SAFE_INT_BOUND_MSG,
      ...(proof.backendUsed !== undefined ? { backendUsed: proof.backendUsed } : {}),
      cached: proof.cached ?? false,
      unsupported: [SAFE_INT_BOUND_MSG],
    }
  }
  const fallbackCe = sanitizeSolverCounterexample(proof.counterexample)
  const cleanReason =
    humanCe !== undefined
      ? humanCe.summary
      : mappedStatus === "refuted"
        ? "Invariant violation detected."
        : (sanitizeSolverCounterexample(proof.reason) ?? (proof.reason?.trim() || `Verification ${mappedStatus}.`))
  const cleanCe = humanCe !== undefined ? humanCe.trace : fallbackCe
  return {
    ok: false,
    status: mappedStatus,
    level: "unverified",
    hir,
    dfy: emitted.dfy,
    ...(cleanCe !== undefined ? { counterexample: cleanCe } : {}),
    ...(cleanReason !== undefined ? { reason: cleanReason } : {}),
    ...(proof.backendUsed !== undefined ? { backendUsed: proof.backendUsed } : {}),
    cached: proof.cached ?? false,
    unsupported: [],
  }
}

export { proveDafnyWithBayleaf, findBayleafBinary, getBayleafVersion, loadBayleafWasm, formatCounterexample, getActiveBayleafChildCount } from "./bayleaf"
export type { BayleafBackend, BayleafMemberOutcome, BayleafRunOptions, BayleafRunResult } from "./bayleaf"
export { computeVcCacheKey, createVcCache } from "./cache"
export type { VcCache, VcCacheEntry, VcCacheKey, VcCacheOptions } from "./cache"
export { emitDafnyFromHir } from "./emitter"
export type { EmitDafnyOptions, EmitDafnyResult } from "./emitter"
export { isHirLoweringSupported, loadTypeScript, lowerTypeScriptToHir } from "./hir"
export type { HirComponentSkeleton, HirExpr, HirFunction, HirMachineInfo, HirModule, HirParam, HirType, HirTypeDecl } from "./hir"
export { solveLinearSpec } from "./linear"
export type { LinearSolverBackend, SolveLinearOptions, SolveLinearResult } from "./linear"
export { createWorkerPool, PoolAbortedError, resolvePoolConcurrency, runPool } from "./pool"
export type { WorkerPool, WorkerPoolOptions } from "./pool"
export { findZ3Binary, getActiveSmtChildCount, getZ3Version, runZ3Smt2 } from "./smt"
export type { SmtRunOptions, SmtRunResult } from "./smt"
export { buildSmtPreconditionProbe, checkDafnyVacuity, checkSmtPreconditionsSatisfiable, checkSmtVacuity, stripDafnyComments, stripSmtCommentsAndStrings } from "./vacuity"
export type { VacuityReport } from "./vacuity"
