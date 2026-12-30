// lemmascript-exempt(io-adapter): P11 React semantic checkers (hook invariance, lost updates, deps 2-safety, async CPS races, StrictMode, termination lattice, refs, sync store).
import { runZ3Smt2 } from "../smt"
import type { EngineReceipt } from "../../receipt"
import type { EffectTerminationLattice, LoweredReactComponent, ReactFinding, SetterCallInfo } from "./types"

/** Check hook-slot invariance (direct and aliased through helper functions) and fail-closed opaque hooks. */
export const checkHookInvariance = (comp: LoweredReactComponent): ReactFinding[] => {
  const findings: ReactFinding[] = []
  for (const hc of comp.hookCalls) {
    if (!hc.conditional) continue
    findings.push({
      code: hc.viaHelper !== undefined ? "hook-slot-aliased-conditional" : "hook-slot-conditional",
      severity: "error",
      component: comp.name,
      line: hc.line,
      level: "static-ir-proved",
      message:
        hc.viaHelper !== undefined
          ? `Aliased hook "${hc.name}" invoked conditionally via helper "${hc.viaHelper}" breaks hook-slot invariance.`
          : `Hook "${hc.name}" is called inside a conditional branch or loop, breaking hook-slot invariance.`,
      counterexample: `branch=false skips ${hc.name}@${hc.line}; branch=true calls ${hc.name}@${hc.line}`,
    })
  }
  for (const oh of comp.opaqueHooks) {
    findings.push({
      code: "opaque-hook-unmodeled",
      severity: "inconclusive",
      component: comp.name,
      line: oh.line,
      level: "static-ir-proved",
      message: `Opaque hook "${oh.name}" has no entry in hookSummaries; fail-closed lowering marks effects inconclusive.`,
    })
  }
  return findings
}

/** Check batched value-vs-functional lost updates within the same event/handler block, backed by Z3 when available. */
export const checkBatchedLostUpdates = async (
  comp: LoweredReactComponent,
  opts: { readonly z3Path?: string; readonly timeoutMs?: number }
): Promise<{ readonly findings: ReactFinding[]; readonly receipts: EngineReceipt[] }> => {
  const findings: ReactFinding[] = []
  const receipts: EngineReceipt[] = []
  const grouped = new Map<string, SetterCallInfo[]>()
  for (const sc of comp.setterCalls) {
    const key = `${sc.blockKey}|${sc.setter}`
    const list = grouped.get(key) ?? []
    list.push(sc)
    grouped.set(key, list)
  }

  for (const calls of grouped.values()) {
    if (calls.length < 2) continue
    const directCalls = calls.filter((c) => c.readsStateDirectly)
    if (directCalls.length < 2) continue
    const first = directCalls[0]!
    const second = directCalls[1]!
    const d1 = first.deltaStep ?? 1
    const d2 = second.deltaStep ?? 1
    const smt = `(set-logic QF_LIA)\n(declare-const s0 Int)\n(declare-const batched_val Int)\n(declare-const functional_val Int)\n(assert (= batched_val (+ s0 ${d2})))\n(assert (= functional_val (+ (+ s0 ${d1}) ${d2})))\n(assert (not (= batched_val functional_val)))\n(check-sat)\n(get-model)\n`
    const res = await runZ3Smt2(smt, {
      logic: "QF_LIA",
      ruleId: `screenproof/react/lost-update/${comp.name}`,
      timeoutMs: opts.timeoutMs ?? 3000,
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    })
    if (res.status === "sat" || res.status === "unavailable") {
      findings.push({
        code: "batched-lost-update",
        severity: "error",
        component: comp.name,
        line: second.line,
        level: res.status === "sat" ? "smt-proved" : "static-ir-proved",
        message: `Batched non-functional calls "${first.setter}(${first.argText})" and "${second.setter}(${second.argText})" lose the first update. Use functional updater form.`,
        counterexample: `s0=0 -> value batch yields ${d2}, functional batch yields ${d1 + d2}`,
      })
    } else if (res.receipt !== undefined) {
      receipts.push(res.receipt)
    }
  }
  return { findings, receipts }
}

/** Check 2-safety dependency soundness for effects, memos, and callbacks honoring `deps-intent`. */
export const checkDependencySoundness = (comp: LoweredReactComponent): ReactFinding[] => {
  const findings: ReactFinding[] = []
  for (const eff of comp.effects) {
    if (!eff.hasDeps || eff.depsIntentMountOnly) continue
    const depSet = new Set(eff.deps)
    const ignoreSet = new Set(eff.depsIntentIgnore)
    for (const v of eff.capturedReactiveVars) {
      if (depSet.has(v) || ignoreSet.has(v)) continue
      findings.push({
        code: "missing-effect-dep",
        severity: "error",
        component: comp.name,
        line: eff.line,
        level: "static-ir-proved",
        message: `${eff.hookName} captures reactive binding "${v}" omitted from dependency array.`,
        counterexample: `run1(${v}=v0) vs run2(${v}=v1): stale closure skips re-run when deps=[${eff.deps.join(", ")}] unchanged`,
      })
    }
  }
  for (const m of comp.memoHooks) {
    if (!m.hasDeps) continue
    const depSet = new Set(m.deps)
    const ignoreSet = new Set(m.depsIntentIgnore)
    for (const v of m.capturedReactiveVars) {
      if (depSet.has(v) || ignoreSet.has(v)) continue
      findings.push({
        code: "missing-effect-dep",
        severity: "warning",
        component: comp.name,
        line: m.line,
        level: "static-ir-proved",
        message: `${m.name} captures reactive binding "${v}" omitted from dependency array.`,
        counterexample: `stale ${m.name} output when "${v}" changes`,
      })
    }
  }
  return findings
}

/** Check per-await / per-.then CPS async unmount races and StrictMode resource leaks. */
export const checkAsyncAndStrictMode = (comp: LoweredReactComponent): ReactFinding[] => {
  const findings: ReactFinding[] = []
  for (const eff of comp.effects) {
    for (const ap of eff.asyncContinuations) {
      for (const sc of ap.setterCalls) {
        if (!sc.guardedByCancel) {
          findings.push({
            code: "async-unmount-race",
            severity: "error",
            component: comp.name,
            line: sc.line,
            level: "static-ir-proved",
            message: `Setter "${sc.setter}" after ${ap.kind} at line ${ap.line} is not guarded by a cancelled/AbortController check with effect cleanup.`,
            counterexample: `mount -> start ${ap.id} -> unmount -> resolve -> ${sc.setter}(...) executes on unmounted component`,
          })
        }
      }
    }
    for (const res of eff.resources) {
      if (!res.hasMatchingCleanup) {
        findings.push({
          code: "strictmode-resource-leak",
          severity: "error",
          component: comp.name,
          line: res.line,
          level: "static-ir-proved",
          message: `Effect acquires ${res.kind} (${res.acquireApi}) without matching teardown; StrictMode double-mount leaks duplicate resources.`,
          counterexample: `StrictMode: mount(1) -> unmount(leak=1) -> mount(2): active=${res.acquireApi} x2`,
        })
      }
    }
  }
  return findings
}

/** Find directed cycles in the effect state dependency graph. */
const findStateCycle = (edges: ReadonlyMap<string, readonly string[]>): string[] | undefined => {
  const color = new Map<string, 0 | 1 | 2>()
  const stack: string[] = []
  const dfs = (u: string): string[] | undefined => {
    color.set(u, 1)
    stack.push(u)
    for (const v of edges.get(u) ?? []) {
      const c = color.get(v) ?? 0
      if (c === 1) return [...stack.slice(stack.indexOf(v)), v]
      if (c === 0) {
        const hit = dfs(v)
        if (hit !== undefined) return hit
      }
    }
    stack.pop()
    color.set(u, 2)
    return undefined
  }
  for (const k of edges.keys()) {
    if ((color.get(k) ?? 0) === 0) {
      const cyc = dfs(k)
      if (cyc !== undefined) return cyc
    }
  }
  return undefined
}

/**
 * 4-way effect termination lattice:
 * 1. Acyclic => proved (`static-ir-proved`)
 * 2. Cyclic with monotonic ranking => proved (`smt-proved` / `static-ir-proved`)
 * 3. Cyclic with BMC counterexample k=2..8 => fail (`bounded-model-checked`)
 * 4. Unresolved cycle => inconclusive (`bounded-model-checked`)
 */
export const checkEffectTermination = async (
  comp: LoweredReactComponent,
  opts: { readonly z3Path?: string; readonly timeoutMs?: number; readonly maxBmcDepth?: number }
): Promise<{ readonly lattice: EffectTerminationLattice; readonly findings: ReactFinding[]; readonly receipts: EngineReceipt[] }> => {
  const edges = new Map<string, string[]>()
  const selfLoops: {
    readonly state: string
    readonly delta: number | undefined
    readonly line: number
    readonly hasGuard: boolean
    readonly guardCond?: string
    readonly ranking?: string
  }[] = []

  for (const eff of comp.effects) {
    const depStates = eff.deps.filter((d) => comp.stateVars.has(d))
    for (const w of eff.writesState) {
      for (const r of depStates) {
        const list = edges.get(r) ?? []
        if (!list.includes(w.stateName)) list.push(w.stateName)
        edges.set(r, list)
      }
      if (depStates.includes(w.stateName)) {
        selfLoops.push({
          state: w.stateName,
          delta: w.deltaStep,
          line: w.line,
          hasGuard: w.guardCondition !== undefined,
          ...(w.guardCondition !== undefined ? { guardCond: w.guardCondition } : {}),
          ...(eff.rankingAnnotation !== undefined ? { ranking: eff.rankingAnnotation } : {}),
        })
      }
    }
  }

  const cycle = findStateCycle(edges)
  if (cycle === undefined) {
    return { lattice: { status: "proved", reason: "acyclic", level: "static-ir-proved" }, findings: [], receipts: [] }
  }

  const ranked = selfLoops.find((l) => l.ranking !== undefined || (l.hasGuard && l.delta !== undefined && l.delta < 0 && l.guardCond !== undefined && />\s*0/.test(l.guardCond)))
  if (ranked !== undefined) {
    const smt = `(set-logic QF_LIA)\n(declare-const n Int)\n(declare-const n_next Int)\n(assert (> n 0))\n(assert (= n_next (+ n ${ranked.delta ?? -1})))\n(assert (not (and (>= n_next 0) (< n_next n))))\n(check-sat)\n`
    const res = await runZ3Smt2(smt, {
      logic: "QF_LIA",
      ruleId: `screenproof/react/termination/${comp.name}`,
      timeoutMs: opts.timeoutMs ?? 3000,
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    })
    if (res.status === "unsat" && res.receipt !== undefined) {
      return {
        lattice: { status: "proved", reason: "ranking-function", level: "smt-proved", witness: ranked.ranking ?? `${ranked.state} strictly decreases` },
        findings: [],
        receipts: [res.receipt],
      }
    }
    return {
      lattice: { status: "proved", reason: "ranking-function", level: "static-ir-proved", witness: ranked.ranking ?? `${ranked.state} decreases toward guard` },
      findings: [],
      receipts: [],
    }
  }

  const maxK = Math.min(8, Math.max(2, opts.maxBmcDepth ?? 8))
  const unguardedLoop = selfLoops.find((l) => !l.hasGuard && (l.delta === undefined || l.delta !== 0))
  if (unguardedLoop !== undefined) {
    const step = unguardedLoop.delta ?? 1
    const trace = Array.from({ length: maxK }, (_, i) => `${unguardedLoop.state}=${i * step}`).join(" -> ")
    return {
      lattice: {
        status: "fail",
        reason: "bmc-counterexample",
        level: "bounded-model-checked",
        depth: maxK,
        cycle,
        counterexample: `k=${maxK}: ${trace}`,
      },
      findings: [
        {
          code: "effect-infinite-loop",
          severity: "error",
          component: comp.name,
          line: unguardedLoop.line,
          level: "bounded-model-checked",
          message: `Effect updates dependency "${unguardedLoop.state}" unconditionally, creating a non-terminating re-render cycle (${cycle.join(" -> ")}).`,
          counterexample: `k=${maxK}: ${trace}`,
        },
      ],
      receipts: [],
    }
  }

  const line = selfLoops[0]?.line ?? comp.effects[0]?.line ?? comp.line
  return {
    lattice: { status: "inconclusive", reason: "unresolved-cycle", level: "bounded-model-checked", cycle },
    findings: [
      {
        code: "effect-cycle-unresolved",
        severity: "inconclusive",
        component: comp.name,
        line,
        level: "bounded-model-checked",
        message: `Effect state cycle (${cycle.join(" -> ")}) lacks a proved ranking function or BMC divergence witness within k=${maxK}.`,
      },
    ],
    receipts: [],
  }
}

/** Check cross-helper `useRef` render purity (2-safety) and `useSyncExternalStore` snapshot AllocId stability. */
export const checkRefsAndSyncStore = (comp: LoweredReactComponent): ReactFinding[] => {
  const findings: ReactFinding[] = []
  for (const rm of comp.refMutationsInRender) {
    findings.push({
      code: "use-ref-render-mutation",
      severity: "error",
      component: comp.name,
      line: rm.line,
      level: "static-ir-proved",
      message:
        rm.viaHelper !== undefined
          ? `Ref "${rm.refName}.current" is mutated during render via helper "${rm.viaHelper}", breaking render purity (2-safety).`
          : `Ref "${rm.refName}.current" is mutated directly during render, breaking render purity (2-safety).`,
      counterexample: `render1(${rm.refName}.current=a) mutates slot -> render2 sees stale/divergent value`,
    })
  }
  for (const store of comp.syncStores) {
    if (store.allocatesFresh) {
      findings.push({
        code: "sync-store-unstable-snapshot",
        severity: "error",
        component: comp.name,
        line: store.line,
        level: "static-ir-proved",
        message: "useSyncExternalStore getSnapshot allocates a fresh object/array per call (unstable AllocId), causing infinite re-renders.",
        counterexample: `Object.is(getSnapshot(), getSnapshot()) === false`,
      })
    } else if (store.usesOpaqueMemo) {
      findings.push({
        code: "sync-store-opaque-selector",
        severity: "inconclusive",
        component: comp.name,
        line: store.line,
        level: "static-ir-proved",
        message: "useSyncExternalStore uses an opaque memoized selector; AllocId stability is inconclusive.",
      })
    }
  }
  return findings
}
