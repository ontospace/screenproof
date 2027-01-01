// P11 React semantic checkers (hook invariance, lost updates, deps 2-safety, async CPS races, StrictMode, termination lattice, refs, sync store).
import type { VcCache } from "../cache"
import { runZ3Smt2 } from "../smt"
import type { EngineReceipt } from "../../receipt"
import { isRefAccess } from "./lower-effects"
import type { EffectTerminationLattice, LoweredReactComponent, ReactFinding, SetterCallInfo } from "./types"

/** Check hook-slot invariance (direct and aliased through helper functions) and fail-closed opaque hooks. */
export const checkHookInvariance = (comp: LoweredReactComponent): ReactFinding[] => {
  const findings: ReactFinding[] = []
  for (const hc of comp.hookCalls) {
    if (!hc.conditional) continue
    const msg =
      hc.viaHelper !== undefined
        ? `Aliased hook "${hc.name}" invoked conditionally via helper "${hc.viaHelper}" breaks hook-slot invariance.`
        : `Hook "${hc.name}" is called inside a conditional branch or loop, breaking hook-slot invariance.`
    findings.push({
      code: hc.viaHelper !== undefined ? "hook-slot-aliased-conditional" : "hook-slot-conditional",
      severity: "error",
      component: comp.name,
      line: hc.line,
      level: "static-ir-proved",
      message: msg,
      counterexample: `branch=false skips ${hc.name}@${hc.line}; branch=true calls ${hc.name}@${hc.line}`,
    })
  }
  for (const oh of comp.opaqueHooks)
    findings.push({
      code: "opaque-hook-unmodeled",
      severity: "inconclusive",
      component: comp.name,
      line: oh.line,
      level: "static-ir-proved",
      message: `Opaque hook "${oh.name}" has no entry in hookSummaries; fail-closed lowering marks effects inconclusive.`,
    })
  return findings
}

const escapeRegex = (raw: string): string => raw.replaceAll(/[.*+?^${}()|[\]\\]/g, "\\$&")
const referencesStateExpr = (argText: string, stateName: string): boolean => {
  const stripped = argText.replaceAll(/"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'/g, "")
  const re = new RegExp(`(?<![.\\w$])${escapeRegex(stateName)}(?![\\w$])`)
  return re.test(stripped)
}

const isDirectLostUpdate = (c: SetterCallInfo): boolean => c.readsStateDirectly && referencesStateExpr(c.argText, c.stateName)

/** Check batched value-vs-functional lost updates within the same event/handler block, backed by Z3 when available. */
export const checkBatchedLostUpdates = async (
  comp: LoweredReactComponent,
  opts: { readonly z3Path?: string; readonly timeoutMs?: number; readonly cache?: VcCache; readonly skipSmt?: boolean }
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

  for (const [key, calls] of grouped.entries()) {
    const directCalls = calls.filter(isDirectLostUpdate)
    if (directCalls.length === 0) continue
    if (directCalls.length === 1) {
      const only = directCalls[0]!
      if (only.inLoopOrAsync === true)
        findings.push({
          code: "batched-lost-update",
          severity: "error",
          component: comp.name,
          line: only.line,
          level: "static-ir-proved",
          message: `Stale state update "${only.setter}(${only.argText})" inside a loop or async callback drops concurrent updates; use "${only.setter}((prev) => ...)".`,
        })
      else if (!key.startsWith("effect") && only.deltaStep !== undefined)
        findings.push({
          code: "batched-lost-update",
          severity: "info",
          component: comp.name,
          line: only.line,
          level: "static-ir-proved",
          message: `Single direct update "${only.setter}(${only.argText})" may drop updates if batched; prefer "${only.setter}((prev) => prev ${only.deltaStep >= 0 ? "+" : "-"} ${Math.abs(only.deltaStep)})".`,
        })
      continue
    }
    const [first, second] = [directCalls[0]!, directCalls[1]]
    if (second === undefined) continue
    if (opts.skipSmt !== true && first.deltaStep !== undefined && second.deltaStep !== undefined && first.deltaStep !== 0) {
      const [d1, d2] = [first.deltaStep, second.deltaStep]
      const smt = `(set-logic QF_LIA)\n(declare-const s0 Int)\n(declare-const batched_val Int)\n(declare-const functional_val Int)\n(assert (= batched_val (+ s0 ${d2})))\n(assert (= functional_val (+ (+ s0 ${d1}) ${d2})))\n(assert (not (= batched_val functional_val)))\n(check-sat)\n(get-model)\n`
      const res = await runZ3Smt2(smt, {
        logic: "QF_LIA",
        ruleId: `screenproof/react/lost-update/${comp.name}`,
        ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
        ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      })
      if (res.status === "sat" || res.status === "unavailable")
        findings.push({
          code: "batched-lost-update",
          severity: "error",
          component: comp.name,
          line: second.line,
          level: res.status === "sat" ? "smt-proved" : "static-ir-proved",
          message: `Batched non-functional calls "${first.setter}(${first.argText})" and "${second.setter}(${second.argText})" lose the first update. Use functional updater form.`,
          counterexample: `s0=0 -> value batch yields ${d2}, functional batch yields ${d1 + d2}`,
        })
      else if (res.receipt !== undefined) receipts.push(res.receipt)
    } else
      findings.push({
        code: "batched-lost-update",
        severity: "error",
        component: comp.name,
        line: second.line,
        level: "static-ir-proved",
        message: `Batched non-functional calls "${first.setter}(${first.argText})" and "${second.setter}(${second.argText})" lose the first update. Use "${first.setter}((prev) => ...)".`,
      })
  }
  return { findings, receipts }
}

const normDep = (d: string): string => d.replaceAll("?.", ".")
const PROTO_METHOD_TAILS = new Set(
  "map filter some every reduce reduceRight find findIndex slice length forEach includes indexOf lastIndexOf join flat flatMap keys values entries sort concat".split(" ")
)
const stripProtoTail = (v: string): string => {
  const parts = normDep(v).split(".")
  while (parts.length > 1 && PROTO_METHOD_TAILS.has(parts[parts.length - 1]!)) parts.pop()
  return parts.join(".")
}
const depCovers = (depSet: ReadonlySet<string>, v: string): boolean => depSet.has(normDep(v)) || depSet.has(normDep(v).split(".")[0]!)

const pushMissingDeps = (
  findings: ReactFinding[],
  comp: LoweredReactComponent,
  hook: {
    readonly line: number
    readonly hasDeps: boolean
    readonly deps: readonly string[]
    readonly depsIntentIgnore: readonly string[]
    readonly capturedReactiveVars: readonly string[]
  },
  label: string,
  severity: "error" | "warning",
  ceFor: (v: string) => string
): void => {
  if (!hook.hasDeps || hook.capturedReactiveVars.length === 0) return
  const [depSet, ignoreSet, seen] = [new Set(hook.deps.map(normDep)), new Set(hook.depsIntentIgnore.map(normDep)), new Set<string>()]
  for (const raw of hook.capturedReactiveVars) {
    const v = stripProtoTail(raw)
    if (seen.has(v) || isRefAccess(v, comp.refVars) || depCovers(depSet, v) || depCovers(ignoreSet, v)) continue
    seen.add(v)
    findings.push({
      code: "missing-effect-dep",
      severity,
      component: comp.name,
      line: hook.line,
      level: "static-ir-proved",
      message: `${label} captures reactive binding "${v}" omitted from dependency array.`,
      counterexample: ceFor(v),
    })
  }
}

/** Check 2-safety dependency soundness for effects, memos, and callbacks honoring `deps-intent`. */
export const checkDependencySoundness = (comp: LoweredReactComponent): ReactFinding[] => {
  const findings: ReactFinding[] = []
  for (const eff of comp.effects) {
    if (!eff.depsIntentMountOnly)
      pushMissingDeps(findings, comp, eff, eff.hookName, "error", (v) => `run1(${v}=v0) vs run2(${v}=v1): stale closure skips re-run when deps=[${eff.deps.join(", ")}] unchanged`)
  }
  for (const m of comp.memoHooks) pushMissingDeps(findings, comp, m, m.name, "warning", (v) => `stale ${m.name} output when "${v}" changes`)
  return findings
}

/** Check per-await / per-.then CPS async unmount races and StrictMode resource leaks. */
export const checkAsyncAndStrictMode = (comp: LoweredReactComponent): ReactFinding[] => {
  const findings: ReactFinding[] = []
  for (const eff of comp.effects) {
    for (const ap of eff.asyncContinuations) {
      for (const sc of ap.setterCalls) {
        if (sc.guardedByCancel) continue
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
    for (const res of eff.resources) {
      if (res.hasMatchingCleanup) continue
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
  return findings
}

/** Find all non-trivial strongly connected components (size > 1 or self-loop) in the effect state graph. */
const findCyclicSccs = (edges: ReadonlyMap<string, readonly string[]>): string[][] => {
  const [index, lowlink, onStack, stack, sccs] = [new Map<string, number>(), new Map<string, number>(), new Set<string>(), [] as string[], [] as string[][]]
  let nextIdx = 0
  const strongConnect = (v: string): void => {
    index.set(v, nextIdx)
    lowlink.set(v, nextIdx++)
    stack.push(v)
    onStack.add(v)
    for (const w of edges.get(v) ?? []) {
      if (!index.has(w)) {
        strongConnect(w)
        const wLow = lowlink.get(w)
        if (wLow !== undefined) lowlink.set(v, Math.min(lowlink.get(v) ?? wLow, wLow))
      } else if (onStack.has(w)) lowlink.set(v, Math.min(lowlink.get(v)!, index.get(w)!))
    }
    if (lowlink.get(v) !== index.get(v)) return
    const comp: string[] = []
    while (stack.length > 0) {
      const w = stack.pop()!
      onStack.delete(w)
      comp.push(w)
      if (w === v) break
    }
    if (comp.length > 1 || (edges.get(v)?.includes(v) ?? false)) sccs.push(comp)
  }
  for (const v of edges.keys()) if (!index.has(v)) strongConnect(v)
  return sccs
}

export interface LoweredGuardSmt {
  readonly decls: string
  readonly smt: string
  readonly entailsPositive: boolean
}

const PRIMITIVE_CONST_RE = /^(?:true|false|null|undefined|-?\d+(?:\.\d+)?|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*')$/

type LoopCheckInfo = {
  readonly delta: number | undefined
  readonly hasGuard: boolean
  readonly missingDeps: boolean
  readonly readsStateDirectly: boolean
  readonly isFunctional: boolean
  readonly argText: string
}
const isGuardedDirectAssign = (l: LoopCheckInfo): boolean => l.hasGuard && !l.readsStateDirectly && !l.isFunctional
const isIdempotentConstAssign = (l: LoopCheckInfo): boolean => PRIMITIVE_CONST_RE.test(l.argText.trim())
const isConvergentFixedPoint = (l: LoopCheckInfo): boolean => l.delta === undefined && (isGuardedDirectAssign(l) || isIdempotentConstAssign(l))

/**
 * 4-way effect termination lattice:
 * 1. Acyclic => proved (`static-ir-proved`)
 * 2. Every cyclic SCC/self-loop proved with AST-lowered guard & ranking => proved (`static-ir-proved`)
 * 3. Unguarded loop or Z3 `sat` => fail (`effect-infinite-loop`)
 * 4. Unresolved cycle / mutual cycle / Z3 `unknown` or `unavailable` => inconclusive
 */
export const checkEffectTermination = async (
  comp: LoweredReactComponent,
  opts: {
    readonly z3Path?: string
    readonly timeoutMs?: number
    readonly maxBmcDepth?: number
    readonly cache?: VcCache
    readonly skipSmt?: boolean
    readonly resolveGuardSmt?: (guardCond: string, stateVar: string) => LoweredGuardSmt | undefined
  }
): Promise<{ readonly lattice: EffectTerminationLattice; readonly findings: ReactFinding[]; readonly receipts: EngineReceipt[] }> => {
  const edges = new Map<string, string[]>()
  const selfLoops: {
    readonly state: string
    readonly delta: number | undefined
    readonly line: number
    readonly hasGuard: boolean
    readonly guardCond?: string
    readonly ranking?: string
    readonly missingDeps: boolean
    readonly readsStateDirectly: boolean
    readonly isFunctional: boolean
    readonly argText: string
  }[] = []

  for (const eff of comp.effects) {
    const depStates = eff.hasDeps ? eff.deps.filter((d) => comp.stateVars.has(d)) : [...new Set(eff.writesState.map((w) => w.stateName))]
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
          missingDeps: !eff.hasDeps,
          readsStateDirectly: w.readsStateDirectly,
          isFunctional: w.isFunctional,
          argText: w.argText,
        })
      }
    }
  }

  const sccs = findCyclicSccs(edges)
  if (sccs.length === 0) {
    return { lattice: { status: "proved", reason: "acyclic", level: "static-ir-proved" }, findings: [], receipts: [] }
  }

  const maxK = Math.min(8, Math.max(2, opts.maxBmcDepth ?? 8))
  const findings: ReactFinding[] = []
  const receipts: EngineReceipt[] = []
  const witnesses: string[] = []
  const firstCycle = sccs[0]!
  let hasFail = false
  let hasUnresolved = false

  for (const scc of sccs) {
    if (scc.length > 1) {
      hasUnresolved = true
      findings.push({
        code: "effect-cycle-unresolved",
        severity: "inconclusive",
        component: comp.name,
        line: selfLoops[0]?.line ?? comp.effects[0]?.line ?? comp.line,
        level: "bounded-model-checked",
        message: `Mutual effect state cycle (${scc.join(" -> ")}) lacks a proved joint ranking function within k=${maxK}.`,
      })
    }
  }

  for (const loop of selfLoops) {
    if (isConvergentFixedPoint(loop)) {
      witnesses.push(loop.ranking ?? `${loop.state} converges at fixed point`)
      continue
    }
    if (!loop.hasGuard && (loop.delta === undefined || loop.delta !== 0)) {
      hasFail = true
      const counterexample =
        loop.delta !== undefined
          ? `k=${maxK}: ${Array.from({ length: maxK }, (_, i) => `${loop.state}=${i * loop.delta!}`).join(" -> ")}`
          : `k=${maxK}: unconditional update "${loop.state}" -> re-render -> update "${loop.state}"`
      findings.push({
        code: "effect-infinite-loop",
        severity: "error",
        component: comp.name,
        line: loop.line,
        level: "bounded-model-checked",
        message: loop.missingDeps
          ? `Effect without dependency array updates "${loop.state}" unconditionally, creating a non-terminating re-render loop.`
          : `Effect updates dependency "${loop.state}" unconditionally, creating a non-terminating re-render cycle (${loop.state} -> ${loop.state}).`,
        counterexample,
      })
      continue
    }
    const loweredGuard =
      loop.hasGuard && loop.delta !== undefined && loop.delta < 0 && loop.guardCond !== undefined ? opts.resolveGuardSmt?.(loop.guardCond, loop.state) : undefined
    if (loweredGuard !== undefined) {
      const ruleId = `screenproof/react/termination/${comp.name}/${loop.state}`
      if (opts.skipSmt === true) {
        if (loweredGuard.entailsPositive) witnesses.push(loop.ranking ?? `${loop.state} strictly decreases by ${loop.delta!} toward <= 0`)
        else {
          hasUnresolved = true
          findings.push({
            code: "effect-cycle-unresolved",
            severity: "inconclusive",
            component: comp.name,
            line: loop.line,
            level: "bounded-model-checked",
            message: `Guard "${loop.guardCond}" does not entail ${loop.state} > 0; cannot prove termination without SMT.`,
          })
        }
        continue
      }
      const smt = `(set-logic QF_LIA)\n(declare-const n Int)\n(declare-const n_next Int)\n${loweredGuard.decls}(assert ${loweredGuard.smt})\n(assert (= n_next (+ n ${loop.delta!})))\n(assert (not (and (>= (ite (> n_next 0) n_next 0) 0) (< (ite (> n_next 0) n_next 0) n))))\n(check-sat)\n`
      const res = await runZ3Smt2(smt, {
        logic: "QF_LIA",
        ruleId,
        ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
        ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
        ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      })
      if (res.status === "unsat") {
        witnesses.push(loop.ranking ?? `${loop.state} strictly decreases by ${loop.delta!}`)
        if (res.receipt !== undefined) receipts.push(res.receipt)
      } else if (res.status === "sat") {
        hasFail = true
        findings.push({
          code: "effect-infinite-loop",
          severity: "error",
          component: comp.name,
          line: loop.line,
          level: "bounded-model-checked",
          message: `Guard "${loop.guardCond}" for "${loop.state}" (delta=${loop.delta!}) does not prevent non-terminating updates; Z3 refuted the ranking check.`,
          ...(res.model !== undefined ? { counterexample: res.model.slice(0, 200) } : {}),
        })
      } else {
        hasUnresolved = true
        findings.push({
          code: "effect-cycle-unresolved",
          severity: "inconclusive",
          component: comp.name,
          line: loop.line,
          level: "bounded-model-checked",
          message: `Termination proof for "${loop.state}" was ${res.status}; cannot prove termination.`,
        })
      }
      continue
    }
    hasUnresolved = true
    findings.push({
      code: "effect-cycle-unresolved",
      severity: "inconclusive",
      component: comp.name,
      line: loop.line,
      level: "bounded-model-checked",
      message: `Effect state cycle on "${loop.state}" lacks a proved guard bounding "${loop.state}" and negative delta within k=${maxK}.`,
    })
  }

  if (hasFail)
    return {
      lattice: {
        status: "fail",
        reason: "bmc-counterexample",
        level: "bounded-model-checked",
        depth: maxK,
        cycle: firstCycle,
        counterexample: findings.find((f) => f.code === "effect-infinite-loop")?.counterexample ?? `k=${maxK}`,
      },
      findings,
      receipts,
    }
  if (hasUnresolved) return { lattice: { status: "inconclusive", reason: "unresolved-cycle", level: "bounded-model-checked", cycle: firstCycle }, findings, receipts }
  return { lattice: { status: "proved", reason: "ranking-function", level: "static-ir-proved", witness: witnesses.join("; ") }, findings: [], receipts }
}

/** Check cross-helper `useRef` render purity (2-safety) and `useSyncExternalStore` snapshot AllocId stability. */
export const checkRefsAndSyncStore = (comp: LoweredReactComponent): ReactFinding[] => {
  const findings: ReactFinding[] = []
  for (const rm of comp.refMutationsInRender) {
    const message =
      rm.viaHelper !== undefined
        ? `Ref "${rm.refName}.current" is mutated during render via helper "${rm.viaHelper}", breaking render purity (2-safety).`
        : `Ref "${rm.refName}.current" is mutated directly during render, breaking render purity (2-safety).`
    findings.push({
      code: "use-ref-render-mutation",
      severity: "error",
      component: comp.name,
      line: rm.line,
      level: "static-ir-proved",
      message,
      counterexample: `render1(${rm.refName}.current=a) mutates slot -> render2 sees stale/divergent value`,
    })
  }
  for (const store of comp.syncStores) {
    if (store.allocatesFresh)
      findings.push({
        code: "sync-store-unstable-snapshot",
        severity: "error",
        component: comp.name,
        line: store.line,
        level: "static-ir-proved",
        message: "useSyncExternalStore getSnapshot allocates a fresh object/array per call (unstable AllocId), causing infinite re-renders.",
        counterexample: `Object.is(getSnapshot(), getSnapshot()) === false`,
      })
    else if (store.usesOpaqueMemo)
      findings.push({
        code: "sync-store-opaque-selector",
        severity: "inconclusive",
        component: comp.name,
        line: store.line,
        level: "static-ir-proved",
        message: "useSyncExternalStore uses an opaque memoized selector; AllocId stability is inconclusive.",
      })
  }
  return findings
}
