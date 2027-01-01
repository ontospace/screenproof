// Bounded 2-invocation DPOR race-exploration helpers for promise-graph async CFG verification.
import type { EngineReceipt, ProofLevel } from "../../../receipt"
import { exploreRaces, type RaceOperation, type RaceTraceStep } from "../../../testing/race-explorer"
import { checkFinallyClearSmt, checkSignalDropSmt, checkStaleOverwriteSmt, checkUnhandledAbortSmt, type ConcurrencySmtOptions } from "./interleaving-z3"

export type PromiseGraphFindingCode = "stale-response-overwrite" | "premature-finally-loading" | "unhandled-abort-error" | "abortsignal-not-threaded"
export interface PromiseGraphFinding {
  readonly code: PromiseGraphFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly witness: string
  readonly trace?: readonly RaceTraceStep[]
  readonly replayToken?: string
}

export interface SignalDropSite {
  readonly line: number
  readonly chain: string
  readonly leafCallee: string
  readonly isHelperDrop: boolean
  readonly helperName?: string
  readonly signalParam?: string
}
export interface AsyncFnFacts {
  readonly hasAbortContext: boolean
  readonly hasEpochGuard: boolean
  readonly hasAbortFlagGuard: boolean
  readonly hasInFlightGuard: boolean
  readonly hasAbortErrorGuard: boolean
  readonly awaitWrite?: { readonly line: number; readonly setter: string; readonly passesSignal: boolean }
  readonly finallyClear?: { readonly line: number }
  readonly catchSetError?: { readonly line: number }
  readonly signalDrops: readonly SignalDropSite[]
}
interface AsyncRaceState {
  readonly latestReqId: number
  readonly r1Aborted: boolean
  readonly dataEpoch: number
  readonly r2Active: boolean
  readonly r2Done: boolean
  readonly inFlight: number
  readonly loading: boolean
  readonly staleOverwrite: boolean
  readonly prematureIdle: boolean
  readonly bogusAbortError: boolean
  readonly abortedKeepRunning: boolean
}

const INIT_STATE: AsyncRaceState = {
  latestReqId: 0,
  r1Aborted: false,
  dataEpoch: 0,
  r2Active: false,
  r2Done: false,
  inFlight: 0,
  loading: false,
  staleOverwrite: false,
  prematureIdle: false,
  bogusAbortError: false,
  abortedKeepRunning: false,
}

const formatTrace = (trace: readonly RaceTraceStep[] | undefined): string => (trace === undefined || trace.length === 0 ? "initial state" : trace.map((s) => s.label).join(" -> "))

const makeDporFinding = (
  code: PromiseGraphFindingCode,
  line: number,
  message: string,
  trace: readonly RaceTraceStep[] | undefined,
  replayToken: string | undefined
): PromiseGraphFinding => ({
  code,
  severity: "error",
  line,
  level: "bounded-model-checked",
  message,
  witness: formatTrace(trace),
  ...(trace !== undefined ? { trace } : {}),
  ...(replayToken !== undefined ? { replayToken } : {}),
})

const baseOps = (abortsR1: boolean): RaceOperation<AsyncRaceState>[] => [
  { id: "r1_start", channel: "http", label: "R1 start", writes: ["req", "loading", "inFlight"], apply: (s) => ({ ...s, latestReqId: 1, inFlight: s.inFlight + 1, loading: true }) },
  {
    id: "r2_start",
    channel: "http",
    label: abortsR1 ? "R2 start (aborts R1)" : "R2 start",
    dependsOn: ["r1_start"],
    reads: ["req"],
    writes: ["req", "loading", "inFlight", "r1_abort"],
    apply: (s) => ({ ...s, latestReqId: 2, r2Active: true, r1Aborted: abortsR1 || s.r1Aborted, inFlight: s.inFlight + 1, loading: true }),
  },
]

export const runStaleDpor = (f: AsyncFnFacts): { explored: number; finding?: PromiseGraphFinding } => {
  const w = f.awaitWrite
  if (!w) return { explored: 0 }
  const protectedWrite = f.hasEpochGuard || f.hasAbortFlagGuard || (w.passesSignal && f.signalDrops.length === 0)
  const res = exploreRaces({
    init: () => INIT_STATE,
    maxDepth: 6,
    maxInterleavings: 64,
    invariant: (s) => !s.staleOverwrite,
    operations: [
      ...baseOps(w.passesSignal && f.signalDrops.length === 0),
      {
        id: "r2_write",
        channel: "http",
        label: `R2 resolves & calls ${w.setter}()`,
        dependsOn: ["r2_start"],
        writes: ["data"],
        apply: (s) => ({ ...s, dataEpoch: 2, r2Active: false, r2Done: true }),
      },
      {
        id: "r1_write",
        channel: "http",
        label: `R1 resolves late & calls ${w.setter}()`,
        dependsOn: ["r1_start"],
        reads: ["req", "r1_abort"],
        writes: ["data"],
        apply: (s) => (protectedWrite ? s : { ...s, staleOverwrite: s.dataEpoch === 2, dataEpoch: 1 }),
      },
    ],
  })
  return {
    explored: res.explored,
    ...(res.status === "violated"
      ? {
          finding: makeDporFinding(
            "stale-response-overwrite",
            w.line,
            `Async call writes state via ${w.setter}(...) after await without a monotonic reqId/epoch guard or threaded AbortSignal.`,
            res.trace,
            res.replayToken
          ),
        }
      : {}),
  }
}

export const runFinallyDpor = (f: AsyncFnFacts): { explored: number; finding?: PromiseGraphFinding } => {
  if (!f.finallyClear) return { explored: 0 }
  const skips = f.hasInFlightGuard || f.hasEpochGuard || f.hasAbortFlagGuard
  const res = exploreRaces({
    init: () => INIT_STATE,
    maxDepth: 6,
    maxInterleavings: 64,
    invariant: (s) => !s.prematureIdle,
    operations: [
      ...baseOps(f.hasAbortFlagGuard),
      {
        id: "r1_finally",
        channel: "http",
        label: "R1 finally clears loading",
        dependsOn: ["r1_start"],
        reads: ["inFlight", "req"],
        writes: ["loading", "inFlight"],
        apply: (s) => ({ ...s, inFlight: Math.max(0, s.inFlight - 1), loading: skips ? s.loading : false, prematureIdle: !skips && s.r2Active && !s.r2Done }),
      },
      {
        id: "r2_done",
        channel: "http",
        label: "R2 finishes",
        dependsOn: ["r2_start"],
        writes: ["inFlight"],
        apply: (s) => ({ ...s, r2Active: false, r2Done: true, inFlight: Math.max(0, s.inFlight - 1) }),
      },
    ],
  })
  const hit =
    res.status === "violated"
      ? {
          finding: makeDporFinding(
            "premature-finally-loading",
            f.finallyClear.line,
            "finally block unconditionally clears loading state while a newer concurrent async invocation may still be in flight.",
            res.trace,
            res.replayToken
          ),
        }
      : {}
  return { explored: res.explored, ...hit }
}

export const runAbortDpor = (f: AsyncFnFacts): { explored: number; finding?: PromiseGraphFinding } => {
  if (!f.catchSetError || !f.hasAbortContext) return { explored: 0 }
  const res = exploreRaces({
    init: () => INIT_STATE,
    maxDepth: 5,
    maxInterleavings: 32,
    invariant: (s) => !s.bogusAbortError,
    operations: [
      ...baseOps(true),
      {
        id: "r1_abort_catch",
        channel: "http",
        label: "R1 catch runs after abort & calls setError()",
        dependsOn: ["r2_start"],
        reads: ["r1_abort"],
        writes: ["error"],
        apply: (s) => ({ ...s, bogusAbortError: s.r1Aborted && !f.hasAbortErrorGuard }),
      },
    ],
  })
  return {
    explored: res.explored,
    ...(res.status === "violated"
      ? {
          finding: makeDporFinding(
            "unhandled-abort-error",
            f.catchSetError.line,
            "catch block calls setError(...) when an AbortController is active without ignoring AbortError or signal.aborted.",
            res.trace,
            res.replayToken
          ),
        }
      : {}),
  }
}

export const runSignalDpor = (drop: SignalDropSite): { explored: number; finding?: PromiseGraphFinding } => {
  const res = exploreRaces({
    init: () => INIT_STATE,
    maxDepth: 4,
    maxInterleavings: 16,
    invariant: (s) => !s.abortedKeepRunning,
    operations: [
      { id: "r1_dispatch", channel: "http", label: `R1 calls ${drop.chain}`, writes: ["r1_inflight"], apply: (s) => ({ ...s, latestReqId: 1 }) },
      { id: "r2_abort", channel: "http", label: "R2 calls controller.abort()", dependsOn: ["r1_dispatch"], writes: ["r1_abort"], apply: (s) => ({ ...s, r1Aborted: true }) },
      {
        id: "r1_leaf_runs",
        channel: "http",
        label: `leaf ${drop.leafCallee}() keeps running without signal`,
        dependsOn: ["r2_abort"],
        reads: ["r1_abort"],
        writes: ["r1_inflight"],
        apply: (s) => ({ ...s, abortedKeepRunning: s.r1Aborted }),
      },
    ],
  })
  const msg = drop.isHelperDrop
    ? `Helper "${drop.helperName}" accepts signal "${drop.signalParam}" but does not forward it to leaf ${drop.leafCallee}(...).`
    : `AbortController is active, but ${drop.leafCallee}(...) does not receive its signal.`
  return { explored: res.explored, ...(res.status === "violated" ? { finding: makeDporFinding("abortsignal-not-threaded", drop.line, msg, res.trace, res.replayToken) } : {}) }
}

export interface PromiseGraphSmtResult {
  readonly usedSmt: boolean
  readonly receipts: readonly EngineReceipt[]
  readonly findings: readonly PromiseGraphFinding[]
}

const upgradeFinding = (f: PromiseGraphFinding, witness: string): PromiseGraphFinding => ({
  ...f,
  level: "smt-proved",
  witness,
})

/** Refine DPOR findings and guarded claims for one async function with real Z3 QF_LIA interleaving proofs. */
export const refinePromiseGraphWithSmt = async (f: AsyncFnFacts, dporFindings: readonly PromiseGraphFinding[], opts: ConcurrencySmtOptions): Promise<PromiseGraphSmtResult> => {
  if (opts.useSmt !== true || opts.signal?.aborted === true) return { usedSmt: false, receipts: [], findings: dporFindings }
  let usedSmt = false
  const receipts: EngineReceipt[] = []
  const byCode = new Map<PromiseGraphFindingCode, PromiseGraphFinding>()
  for (const item of dporFindings) byCode.set(item.code, item)
  const record = (res: Awaited<ReturnType<typeof checkStaleOverwriteSmt>>, code: PromiseGraphFindingCode): void => {
    if (res.status === "fallback") return
    usedSmt = true
    if (res.status === "unsat" && res.receipt !== undefined) receipts.push(res.receipt)
    const hit = byCode.get(code)
    if (res.status === "sat" && res.witness !== undefined && hit !== undefined) byCode.set(code, upgradeFinding(hit, res.witness))
  }
  if (f.awaitWrite !== undefined) {
    const signalCancelsLeaf = f.awaitWrite.passesSignal && f.signalDrops.length === 0
    record(
      await checkStaleOverwriteSmt({ setter: f.awaitWrite.setter, hasEpochGuard: f.hasEpochGuard, hasAbortFlagGuard: f.hasAbortFlagGuard, signalCancelsLeaf }, opts),
      "stale-response-overwrite"
    )
  }
  if (f.finallyClear !== undefined) {
    const guarded = f.hasInFlightGuard || f.hasEpochGuard || f.hasAbortFlagGuard
    record(await checkFinallyClearSmt(guarded, opts), "premature-finally-loading")
  } else if (f.hasInFlightGuard) {
    record(await checkFinallyClearSmt(true, opts), "premature-finally-loading")
  }
  if (f.catchSetError !== undefined && f.hasAbortContext) {
    record(await checkUnhandledAbortSmt(f.hasAbortErrorGuard, opts), "unhandled-abort-error")
  }
  const out = dporFindings.map((item) => byCode.get(item.code) ?? item)
  return { usedSmt, receipts, findings: out }
}

/** Refine a single AbortSignal-drop finding via Z3 QF_LIA interleaving proof. */
export const refineSignalDropWithSmt = async (
  drop: SignalDropSite,
  finding: PromiseGraphFinding | undefined,
  opts: ConcurrencySmtOptions
): Promise<{ readonly usedSmt: boolean; readonly finding?: PromiseGraphFinding }> => {
  if (opts.useSmt !== true || opts.signal?.aborted === true || finding === undefined) {
    return { usedSmt: false, ...(finding !== undefined ? { finding } : {}) }
  }
  const res = await checkSignalDropSmt(drop.chain, drop.leafCallee, opts)
  if (res.status === "sat" && res.witness !== undefined) {
    return { usedSmt: true, finding: upgradeFinding(finding, res.witness) }
  }
  return { usedSmt: res.status !== "fallback", finding }
}
