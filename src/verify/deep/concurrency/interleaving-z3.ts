// Shared symbolic 2-request / 2-tab Z3 QF_LIA interleaving runner, model parser, and promise/event-loop encoders.
import type { EngineReceipt, ProofLevel } from "../../../receipt"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"

export {
  checkAuthResurrectionSmt,
  checkIdbTxAutoCommitSmt,
  checkIdbVersionChangeSmt,
  checkOptimisticCancelSmt,
  checkOptimisticRollbackSmt,
  checkQueryPrefixSmt,
  checkSwSplitBrainSmt,
} from "./interleaving-z3-state"

export interface ConcurrencySmtOptions {
  readonly useSmt?: boolean
  readonly smtTimeoutMs?: number
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface SmtCheckOutcome {
  readonly status: "sat" | "unsat" | "fallback"
  readonly level?: ProofLevel
  readonly witness?: string
  readonly receipt?: EngineReceipt
  readonly query: string
  readonly cached?: boolean
}

export type SmtModelMap = ReadonlyMap<string, number>

/** Parse integer bindings from a Z3 / Bayleaf `(get-model)` S-expression block. */
export const parseSmtIntModel = (model: string | undefined): SmtModelMap => {
  const out = new Map<string, number>()
  if (model === undefined || model.length === 0) return out
  const negRe = /\(define-fun\s+([A-Za-z_][\w-]*)\s*\(\s*\)\s*Int\s+\(\s*-\s+(\d+)\s*\)\s*\)/g
  let m = negRe.exec(model)
  while (m !== null) {
    const name = m[1]
    const digits = m[2]
    if (name !== undefined && digits !== undefined) out.set(name, -Number(digits))
    m = negRe.exec(model)
  }
  const posRe = /\(define-fun\s+([A-Za-z_][\w-]*)\s*\(\s*\)\s*Int\s+(\d+)\s*\)/g
  m = posRe.exec(model)
  while (m !== null) {
    const name = m[1]
    const digits = m[2]
    if (name !== undefined && digits !== undefined && !out.has(name)) out.set(name, Number(digits))
    m = posRe.exec(model)
  }
  return out
}

export const mv = (model: SmtModelMap, key: string, fallback: number): number => model.get(key) ?? fallback

export const smtBool = (flag: boolean): number => (flag ? 1 : 0)

const buildSmtOpts = (ruleId: string, opts: ConcurrencySmtOptions) => ({
  logic: "QF_LIA",
  ruleId,
  ...(opts.smtTimeoutMs !== undefined ? { timeoutMs: opts.smtTimeoutMs } : {}),
  ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

/** Execute a QF_LIA interleaving refutation query via `runZ3Smt2` and synthesize an English witness on `sat`. */
export const runConcurrencyQuery = async (ruleId: string, query: string, opts: ConcurrencySmtOptions, formatWitness: (model: SmtModelMap) => string): Promise<SmtCheckOutcome> => {
  if (opts.useSmt !== true || opts.signal?.aborted === true) {
    return { status: "fallback", query }
  }
  const res = await runZ3Smt2(query, buildSmtOpts(ruleId, opts))
  if (res.status === "sat") {
    return {
      status: "sat",
      level: "smt-proved",
      witness: formatWitness(parseSmtIntModel(res.model)),
      query,
      ...(res.cached !== undefined ? { cached: res.cached } : {}),
    }
  }
  if (res.status === "unsat") {
    return {
      status: "unsat",
      level: "smt-proved",
      query,
      ...(res.receipt !== undefined ? { receipt: res.receipt } : {}),
      ...(res.cached !== undefined ? { cached: res.cached } : {}),
    }
  }
  return { status: "fallback", query }
}

export const checkStaleOverwriteSmt = (
  params: {
    readonly setter: string
    readonly hasEpochGuard: boolean
    readonly hasAbortFlagGuard: boolean
    readonly signalCancelsLeaf: boolean
  },
  opts: ConcurrencySmtOptions
): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const e1 Int)",
    "(declare-const e2 Int)",
    "(declare-const t1_start Int)",
    "(declare-const t2_start Int)",
    "(declare-const t2_end Int)",
    "(declare-const t1_end Int)",
    "(declare-const aborted Int)",
    "(declare-const has_epoch_guard Int)",
    "(declare-const has_abort_guard Int)",
    "(declare-const signal_cancels_leaf Int)",
    "(declare-const r1_commits Int)",
    "(declare-const data_epoch Int)",
    "(declare-const stale_overwrite Int)",
    "(assert (>= e1 0))",
    "(assert (< e1 e2))",
    "(assert (>= t1_start 0))",
    "(assert (< t1_start t2_start))",
    "(assert (< t2_start t2_end))",
    "(assert (< t2_end t1_end))",
    `(assert (= has_epoch_guard ${smtBool(params.hasEpochGuard)}))`,
    `(assert (= has_abort_guard ${smtBool(params.hasAbortFlagGuard)}))`,
    `(assert (= signal_cancels_leaf ${smtBool(params.signalCancelsLeaf)}))`,
    "(assert (= aborted (ite (or (= has_abort_guard 1) (= signal_cancels_leaf 1)) 1 0)))",
    "(assert (= r1_commits (ite (or (and (= has_epoch_guard 1) (< e1 e2)) (and (= has_abort_guard 1) (= aborted 1)) (= signal_cancels_leaf 1)) 0 1)))",
    "(assert (= data_epoch (ite (= r1_commits 1) e1 e2)))",
    "(assert (= stale_overwrite (ite (< data_epoch e2) 1 0)))",
    "(assert (= stale_overwrite 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/promise-graph/stale-overwrite", query, opts, (m) => {
    const e1 = mv(m, "e1", 0)
    const e2 = mv(m, "e2", 1)
    const t1s = mv(m, "t1_start", 0)
    const t2s = mv(m, "t2_start", 1)
    const t2e = mv(m, "t2_end", 2)
    const t1e = mv(m, "t1_end", 3)
    const ab = mv(m, "aborted", 0)
    return `Request #1 (epoch ${e1}, started at t=${t1s}, aborted=${ab}) resolves at t=${t1e} after Request #2 (epoch ${e2}, started at t=${t2s}) committed at t=${t2e} without an epoch or abort guard and overwrites newer state via ${params.setter}().`
  })
}

export const checkFinallyClearSmt = (hasGuard: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const t1_start Int)",
    "(declare-const t2_start Int)",
    "(declare-const t1_finally Int)",
    "(declare-const t2_end Int)",
    "(declare-const in_flight_after_r1 Int)",
    "(declare-const has_guard Int)",
    "(declare-const clears_loading Int)",
    "(declare-const r2_still_active Int)",
    "(declare-const premature_idle Int)",
    "(assert (>= t1_start 0))",
    "(assert (< t1_start t2_start))",
    "(assert (< t2_start t1_finally))",
    "(assert (<= t1_finally t2_end))",
    "(assert (= r2_still_active (ite (< t1_finally t2_end) 1 0)))",
    "(assert (= in_flight_after_r1 (ite (= r2_still_active 1) 1 0)))",
    `(assert (= has_guard ${smtBool(hasGuard)}))`,
    "(assert (= clears_loading (ite (or (= has_guard 0) (= in_flight_after_r1 0)) 1 0)))",
    "(assert (= premature_idle (ite (and (= clears_loading 1) (= r2_still_active 1)) 1 0)))",
    "(assert (= premature_idle 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/promise-graph/finally-loading", query, opts, (m) => {
    const t1s = mv(m, "t1_start", 0)
    const t2s = mv(m, "t2_start", 1)
    const t1f = mv(m, "t1_finally", 2)
    const t2e = mv(m, "t2_end", 3)
    const active = mv(m, "in_flight_after_r1", 1)
    return `Request #1 (started at t=${t1s}) enters finally at t=${t1f} while Request #2 (started at t=${t2s}, finishes at t=${t2e}) is still in flight (inFlight=${active}), clearing loading prematurely.`
  })
}

export const checkUnhandledAbortSmt = (hasAbortErrorGuard: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const t1_start Int)",
    "(declare-const t2_abort Int)",
    "(declare-const t1_catch Int)",
    "(declare-const aborted Int)",
    "(declare-const has_abort_error_guard Int)",
    "(declare-const sets_error Int)",
    "(declare-const bogus_abort_error Int)",
    "(assert (>= t1_start 0))",
    "(assert (< t1_start t2_abort))",
    "(assert (< t2_abort t1_catch))",
    "(assert (= aborted 1))",
    `(assert (= has_abort_error_guard ${smtBool(hasAbortErrorGuard)}))`,
    "(assert (= sets_error (ite (and (= aborted 1) (= has_abort_error_guard 1)) 0 1)))",
    "(assert (= bogus_abort_error (ite (and (= aborted 1) (= sets_error 1)) 1 0)))",
    "(assert (= bogus_abort_error 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/promise-graph/abort-error", query, opts, (m) => {
    const t1s = mv(m, "t1_start", 0)
    const t2a = mv(m, "t2_abort", 1)
    const t1c = mv(m, "t1_catch", 2)
    const ab = mv(m, "aborted", 1)
    return `Request #1 (started at t=${t1s}) is aborted (aborted=${ab}) by Request #2 at t=${t2a} and enters catch at t=${t1c} without an AbortError/signal.aborted guard, calling setError() on cancellation.`
  })
}

export const checkSignalDropSmt = (chain: string, leafCallee: string, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const t1_dispatch Int)",
    "(declare-const t2_abort Int)",
    "(declare-const t1_leaf_runs Int)",
    "(declare-const aborted Int)",
    "(declare-const signal_forwarded Int)",
    "(declare-const leaf_still_running Int)",
    "(assert (>= t1_dispatch 0))",
    "(assert (< t1_dispatch t2_abort))",
    "(assert (< t2_abort t1_leaf_runs))",
    "(assert (= aborted 1))",
    "(assert (= signal_forwarded 0))",
    "(assert (= leaf_still_running (ite (and (= aborted 1) (= signal_forwarded 0)) 1 0)))",
    "(assert (= leaf_still_running 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/promise-graph/signal-drop", query, opts, (m) => {
    const td = mv(m, "t1_dispatch", 0)
    const ta = mv(m, "t2_abort", 1)
    const tl = mv(m, "t1_leaf_runs", 2)
    const ab = mv(m, "aborted", 1)
    return `Request #1 dispatches ${chain} at t=${td} without forwarding AbortSignal; Request #2 calls abort() at t=${ta} (aborted=${ab}), yet leaf ${leafCallee}() keeps running at t=${tl}.`
  })
}

export const checkDoubleSubmitSmt = (guarded: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const t_click1 Int)",
    "(declare-const t_click2 Int)",
    "(declare-const t_commit Int)",
    "(declare-const has_sync_guard Int)",
    "(declare-const duplicate_post Int)",
    "(assert (>= t_click1 0))",
    "(assert (< t_click1 t_click2))",
    "(assert (< t_click2 t_commit))",
    `(assert (= has_sync_guard ${smtBool(guarded)}))`,
    "(assert (= duplicate_post (ite (and (= has_sync_guard 0) (< t_click2 t_commit)) 1 0)))",
    "(assert (= duplicate_post 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/event-loop/double-submit", query, opts, (m) => {
    const c1 = mv(m, "t_click1", 0)
    const c2 = mv(m, "t_click2", 1)
    const cm = mv(m, "t_commit", 2)
    return `Click #1 at t=${c1} queues setBusy(true), but Click #2 fires at t=${c2} before React commits busy state at t=${cm} without a synchronous lock, dispatching a duplicate mutating request.`
  })
}

export const checkBlurClickSmt = (guarded: boolean, opts: ConcurrencySmtOptions): Promise<SmtCheckOutcome> => {
  const query = [
    "(set-logic QF_LIA)",
    "(declare-const t_pointerdown Int)",
    "(declare-const t_blur Int)",
    "(declare-const t_commit Int)",
    "(declare-const t_click Int)",
    "(declare-const has_guard Int)",
    "(declare-const click_lost Int)",
    "(assert (>= t_pointerdown 0))",
    "(assert (< t_pointerdown t_blur))",
    "(assert (< t_blur t_commit))",
    "(assert (< t_commit t_click))",
    `(assert (= has_guard ${smtBool(guarded)}))`,
    "(assert (= click_lost (ite (and (= has_guard 0) (< t_commit t_click)) 1 0)))",
    "(assert (= click_lost 1))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runConcurrencyQuery("screenproof/event-loop/blur-unmounts-click", query, opts, (m) => {
    const pd = mv(m, "t_pointerdown", 0)
    const bl = mv(m, "t_blur", 1)
    const cm = mv(m, "t_commit", 2)
    const ck = mv(m, "t_click", 3)
    return `pointerdown starts at t=${pd}, onBlur fires at t=${bl} and commits unmount at t=${cm} before click dispatches at t=${ck}, dropping the click event.`
  })
}
