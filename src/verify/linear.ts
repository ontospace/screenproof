// Shared LinearSpec adapter dispatching QF_LRA constraints to z3 (.smt2) or bayleaf (.dfy).
import { emitLayoutDafny, emitLayoutSmt2, validateLinearSpec, type LinearSpec } from "../check/layout/constraints"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../receipt"
import { proveDafnyWithBayleaf, findBayleafBinary, type BayleafBackend } from "./bayleaf"
import type { VcCache } from "./cache"
import { findZ3Binary, runZ3Smt2 } from "./smt"

export type LinearSolverBackend = "auto" | "smt" | "bayleaf"

export interface SolveLinearOptions {
  readonly backend?: LinearSolverBackend
  readonly bayleafBackend?: BayleafBackend
  readonly ruleId?: string
  readonly timeoutMs?: number
  readonly seed?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly z3Path?: string
  readonly bayleafPath?: string
}

export interface SolveLinearResult {
  readonly ok: boolean
  readonly status: "proved" | "refuted" | "unknown" | "timeout" | "unavailable" | "invalid"
  readonly backendUsed?: "smt" | "bayleaf"
  readonly query: string
  readonly queryDigest: string
  readonly model?: string
  readonly counterexample?: string
  readonly reason?: string
  readonly receipt?: EngineReceipt
  readonly cached?: boolean
}

const solveViaSmt = async (spec: LinearSpec, ruleId: string, opts: SolveLinearOptions): Promise<SolveLinearResult> => {
  const query = emitLayoutSmt2(spec)
  const queryDigest = computeDigest(query)
  const res = await runZ3Smt2(query, {
    logic: spec.logic,
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    seed: opts.seed ?? 0,
    ruleId,
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
  })
  if (res.status === "unavailable") {
    return { ok: false, status: "unavailable", backendUsed: "smt", query, queryDigest, reason: res.reason ?? "z3 unavailable" }
  }
  if (res.status === "unsat") {
    const receipt = res.receipt ?? mintEngineReceipt({ ruleId, engine: "smt", status: "unsat", queryDigest, assertionCount: Math.max(1, res.assertionCount) })
    return { ok: true, status: "proved", backendUsed: "smt", query, queryDigest, receipt, cached: res.cached ?? false }
  }
  if (res.status === "sat") {
    return {
      ok: false,
      status: "refuted",
      backendUsed: "smt",
      query,
      queryDigest,
      ...(res.model !== undefined ? { model: res.model, counterexample: res.model } : {}),
      reason: `property '${spec.property?.id ?? spec.name}' violated by concrete linear model`,
      cached: res.cached ?? false,
    }
  }
  return {
    ok: false,
    status: res.status === "timeout" ? "timeout" : "unknown",
    backendUsed: "smt",
    query,
    queryDigest,
    ...(res.reason !== undefined ? { reason: res.reason } : {}),
    cached: res.cached ?? false,
  }
}

const solveViaBayleaf = async (spec: LinearSpec, ruleId: string, opts: SolveLinearOptions): Promise<SolveLinearResult> => {
  const query = emitLayoutDafny(spec)
  const queryDigest = computeDigest(query)
  const res = await proveDafnyWithBayleaf(query, {
    fileName: `${spec.name.replaceAll(/[^A-Za-z0-9_]/g, "_")}.dfy`,
    backend: opts.bayleafBackend ?? "auto",
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    seed: opts.seed ?? 0,
    ruleId,
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
  })
  if (res.status === "unavailable") {
    return { ok: false, status: "unavailable", backendUsed: "bayleaf", query, queryDigest, reason: res.reason ?? "bayleaf unavailable" }
  }
  if (res.status === "verified") {
    const receipt = res.receipt ?? mintEngineReceipt({ ruleId, engine: "bayleaf", status: "verified", queryDigest, assertionCount: Math.max(1, res.assertionCount) })
    return { ok: true, status: "proved", backendUsed: "bayleaf", query, queryDigest, receipt, cached: res.cached ?? false }
  }
  if (res.status === "sat") {
    return {
      ok: false,
      status: "refuted",
      backendUsed: "bayleaf",
      query,
      queryDigest,
      ...(res.counterexample !== undefined ? { counterexample: res.counterexample } : {}),
      reason: res.reason ?? `property '${spec.property?.id ?? spec.name}' violated`,
      cached: res.cached ?? false,
    }
  }
  return {
    ok: false,
    status: res.status === "timeout" ? "timeout" : "unknown",
    backendUsed: "bayleaf",
    query,
    queryDigest,
    ...(res.reason !== undefined ? { reason: res.reason } : {}),
    cached: res.cached ?? false,
  }
}

/**
 * Solve a shared `LinearSpec` (`QF_LRA`) via standalone `z3` (`.smt2`) or native/WASM `bayleaf` (`.dfy`).
 * In `"auto"` mode, transparently falls back between installed solvers so rules work when only one is present.
 */
export const solveLinearSpec = async (spec: LinearSpec, opts: SolveLinearOptions = {}): Promise<SolveLinearResult> => {
  const ruleId = opts.ruleId ?? `screenproof/linear/${spec.name}`
  const invalid = validateLinearSpec(spec)
  if (invalid.length > 0) {
    return { ok: false, status: "invalid", query: "", queryDigest: computeDigest(spec.name), reason: invalid.map((d) => d.message).join("; ") }
  }
  const backend = opts.backend ?? "auto"
  if (backend === "smt") return solveViaSmt(spec, ruleId, opts)
  if (backend === "bayleaf") return solveViaBayleaf(spec, ruleId, opts)

  if (findZ3Binary(opts.z3Path) !== undefined) {
    const smtRes = await solveViaSmt(spec, ruleId, opts)
    if (smtRes.status !== "unavailable") return smtRes
  }
  if (findBayleafBinary(opts.bayleafPath) !== undefined) {
    return solveViaBayleaf(spec, ruleId, opts)
  }
  const wasmRes = await solveViaBayleaf(spec, ruleId, { ...opts, bayleafBackend: "wasm" })
  if (wasmRes.status !== "unavailable") return wasmRes
  return { ok: false, status: "unavailable", query: emitLayoutSmt2(spec), queryDigest: computeDigest(spec.name), reason: "neither z3 nor bayleaf is available" }
}
