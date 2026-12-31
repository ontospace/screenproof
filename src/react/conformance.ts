// lemmascript-exempt(io-adapter): TypeScript bounded contract verifiers for external stores, reducers, and React 19 transition schedules.
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem, type VerificationReceipt } from "../receipt"

/** Structural store contract matching React's `useSyncExternalStore` arguments. */
export interface ReactExternalStoreLike<Snapshot> {
  readonly subscribe: (listener: () => void) => () => void
  readonly getSnapshot: () => Snapshot
  readonly getServerSnapshot?: () => Snapshot
}

/** One named mutation action exercised against an external store contract. */
export interface ReactExternalStoreAction<Action = string> {
  readonly name: Action
  readonly run: () => void
  readonly expectChange?: boolean
}

/** Input specification for `verifyReactExternalStoreContract`. */
export interface ReactExternalStoreContractSpec<Snapshot, Action = string> {
  readonly name: string
  readonly createStore: () => { readonly store: ReactExternalStoreLike<Snapshot>; readonly actions?: readonly ReactExternalStoreAction<Action>[] }
  readonly depth?: number
  readonly requireServerSnapshot?: boolean
  readonly allowReplayWrite?: boolean
}

/** Input specification for `verifyReactReducerContract`. */
export interface ReactReducerContractSpec<State, Action> {
  readonly name: string
  readonly reducer: (state: State, action: Action) => State
  readonly initialState: () => State
  readonly actions: readonly Action[]
  readonly depth?: number
  readonly noOpActions?: readonly Action[]
  readonly labelAction?: (action: Action) => string
}

/** One lane-tagged action exercised by `verifyReactTransitionScheduleContract`. */
export interface ReactTransitionScheduleAction<State, Action = string> {
  readonly name: Action
  readonly lane: "urgent" | "deferred" | "optimistic"
  readonly apply: (state: State) => State
  readonly outcome?: "commit" | "rollback"
}

/** Input specification for `verifyReactTransitionScheduleContract`. */
export interface ReactTransitionScheduleContractSpec<State, Action = string> {
  readonly name: string
  readonly initialState: () => State
  readonly actions: readonly ReactTransitionScheduleAction<State, Action>[]
  readonly depth?: number
  readonly invariant?: (state: State, meta: { readonly pendingCount: number; readonly optimisticCount: number }) => boolean
  readonly statesEqual?: (a: State, b: State) => boolean
}

const TRUST: readonly TrustBoundaryItem[] = [
  {
    surface: "Bounded action exploration depth",
    reason: "Runtime contract checks explore finite action sequences up to the configured depth rather than unbounded traces.",
    mitigation: "Keep representative actions covering each state transition and run with depth >= 3 in CI.",
  },
]

const finding = (code: string, target: string, message: string, counterexample: string, severity: "error" | "warning" = "error"): ReceiptFinding => ({
  severity,
  code,
  location: target,
  message,
  counterexample,
  level: "bounded-model-checked",
})
const claim = (subject: string, property: string, detail: string): ReceiptClaim => ({ subject, property, level: "bounded-model-checked", detail })
const isObj = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null
const isPlainObject = (v: unknown): v is Record<string, unknown> => isObj(v) && !Array.isArray(v)
const stripDot = (s: string): string => s.replace(/\.+$/, "")
const bothArrays = (a: unknown, b: unknown): a is unknown[] => Array.isArray(a) && Array.isArray(b)
const bothPlain = (a: unknown, b: unknown): boolean => isPlainObject(a) && isPlainObject(b)

const cloneObject = <T>(value: T): T => {
  if (Array.isArray(value)) return value.map((item) => cloneValue(item)) as T
  if (value instanceof Date) return new Date(value.getTime()) as T
  const out: Record<string, unknown> = {}
  Object.entries(value as Record<string, unknown>).forEach(([k, v]) => {
    out[k] = cloneValue(v)
  })
  return out as T
}
const cloneValue = <T>(value: T): T => (isObj(value) ? cloneObject(value) : value)
const deepFreeze = <T>(value: T): T => {
  if (!isObj(value) || Object.isFrozen(value)) return value
  Object.freeze(value)
  Object.values(value).forEach((v) => deepFreeze(v))
  return value
}
const arraysEqual = (a: unknown[], b: unknown[]): boolean => a.length === b.length && a.every((v, i) => deepEqual(v, b[i]))
const recordsEqual = (a: Record<string, unknown>, b: Record<string, unknown>): boolean => {
  const keysA = Object.keys(a)
  return keysA.length === Object.keys(b).length && keysA.every((k) => Object.prototype.hasOwnProperty.call(b, k) && deepEqual(a[k], b[k]))
}
const deepEqualObjects = (a: unknown, b: unknown): boolean => {
  if (bothArrays(a, b) && Array.isArray(b)) return arraysEqual(a, b)
  return bothPlain(a, b) ? recordsEqual(a as Record<string, unknown>, b as Record<string, unknown>) : false
}
const deepEqual = (a: unknown, b: unknown): boolean => (Object.is(a, b) ? true : isObj(a) && isObj(b) ? deepEqualObjects(a, b) : false)
const actionTypeName = (action: unknown): string => (isPlainObject(action) && typeof action.type === "string" ? action.type : JSON.stringify(action))
const formatAction = <Action>(action: Action, label?: (a: Action) => string): string => {
  if (label !== undefined) return label(action)
  return ["string", "number"].includes(typeof action) ? String(action) : actionTypeName(action)
}

const checkSnapshotIdempotency = <Snapshot>(name: string, store: ReactExternalStoreLike<Snapshot>, findings: ReceiptFinding[]): void => {
  if (Object.is(store.getSnapshot(), store.getSnapshot())) return
  const msg = "getSnapshot returned two different values for consecutive reads without any store update."
  const ce = "Call getSnapshot() twice in a row with no action between them; Object.is(first, second) was false. Cache snapshots until state changes."
  findings.push(finding("store-snapshot-not-idempotent", name, msg, ce))
}

const checkServerSnapshotRead = <Snapshot>(name: string, fn: () => Snapshot, findings: ReceiptFinding[]): void => {
  if (Object.is(fn(), fn())) return
  const msg = "getServerSnapshot returned two different values for consecutive reads."
  const ce = "Call getServerSnapshot() twice in a row; Object.is(first, second) was false. Return a stable cached snapshot."
  findings.push(finding("store-server-snapshot-not-idempotent", name, msg, ce))
}

const checkServerSnapshot = <Snapshot>(name: string, store: ReactExternalStoreLike<Snapshot>, required: boolean, findings: ReceiptFinding[]): void => {
  if (typeof store.getServerSnapshot === "function") {
    checkServerSnapshotRead(name, () => store.getServerSnapshot!(), findings)
    return
  }
  if (!required) return
  const msg = "External store does not provide getServerSnapshot for SSR and hydration."
  const ce = "Add getServerSnapshot() returning a cached, deterministic server snapshot to avoid React hydration errors."
  findings.push(finding("store-missing-server-snapshot", name, msg, ce))
}

const checkStrictModeResubscribe = <Snapshot, Action>(spec: ReactExternalStoreContractSpec<Snapshot, Action>, findings: ReceiptFinding[]): void => {
  const { store, actions = [] } = spec.createStore()
  const firstAction = actions[0]
  if (firstAction === undefined) return
  let count = 0
  store.subscribe(() => {
    count += 1
  })()
  const unsub2 = store.subscribe(() => {
    count += 1
  })
  const before = store.getSnapshot()
  firstAction.run()
  unsub2()
  if (Object.is(before, store.getSnapshot()) || count === 1) return
  const ce = `After subscribe -> unsubscribe -> subscribe -> "${String(firstAction.name)}", the snapshot changed and the listener fired ${count} time(s) instead of 1.`
  findings.push(finding("store-strictmode-resubscribe", spec.name, "StrictMode resubscribe cycle notified the active listener an unexpected number of times.", ce))
}

const checkStrictModeTeardown = <Snapshot, Action>(spec: ReactExternalStoreContractSpec<Snapshot, Action>, findings: ReceiptFinding[]): void => {
  const { store, actions = [] } = spec.createStore()
  let countA = 0
  let countB = 0
  const unsubA = store.subscribe(() => {
    countA += 1
  })
  const unsubB = store.subscribe(() => {
    countB += 1
  })
  unsubA()
  unsubB()
  actions.forEach((act) => act.run())
  if (countA === 0 && countB === 0) {
    checkStrictModeResubscribe(spec, findings)
    return
  }
  const ce = `Subscribed A and B, unsubscribed both, then ran ${actions.length} action(s). Listener A fired ${countA} time(s); listener B fired ${countB} time(s).`
  findings.push(finding("store-leaked-listener", spec.name, "Unsubscribed listener still received store notifications after StrictMode double subscribe/unsubscribe.", ce))
}

const expandQueue = <T>(queue: T[][], cur: T[], items: readonly T[], depth: number): void => {
  if (cur.length < depth) items.forEach((item) => queue.push([...cur, item]))
}
const generateSequences = <T>(items: readonly T[], depth: number, limit: number): T[][] => {
  const out: T[][] = []
  const queue: T[][] = [[]]
  while (queue.length > 0 && out.length < limit) {
    const cur = queue.shift()!
    if (cur.length > 0) out.push(cur)
    expandQueue(queue, cur, items, depth)
  }
  return out
}

const recordReplayDrift = (name: string, trace: string, findings: ReceiptFinding[]): boolean => {
  const ce = `During "${trace}", reading getSnapshot() twice inside the subscriber callback returned different values.`
  findings.push(finding("store-snapshot-mutation-during-notify", name, "getSnapshot was unstable during subscriber notification.", ce))
  return true
}
const isMissedNotify = <Action>(changed: boolean, act: ReactExternalStoreAction<Action>, notified: number): boolean => (changed || act.expectChange === true) && notified === 0

const recordSequenceIssue = <Snapshot, Action>(
  spec: ReactExternalStoreContractSpec<Snapshot, Action>,
  seq: readonly ReactExternalStoreAction<Action>[],
  act: ReactExternalStoreAction<Action>,
  changed: boolean,
  notified: number,
  replayDrift: boolean,
  findings: ReceiptFinding[]
): boolean => {
  const trace = seq.map((s) => String(s.name)).join(" -> ")
  if (replayDrift && !spec.allowReplayWrite) return recordReplayDrift(spec.name, trace, findings)
  if (!isMissedNotify(changed, act, notified)) return false
  const ce = `Action sequence "${trace}" mutated the store at "${String(act.name)}" with 0 subscriber notifications.`
  findings.push(finding("store-missing-notify", spec.name, "External store changed snapshot without notifying subscribers.", ce))
  return true
}

const checkStoreSequence = <Snapshot, Action>(spec: ReactExternalStoreContractSpec<Snapshot, Action>, indices: readonly number[], findings: ReceiptFinding[]): boolean => {
  const { store, actions = [] } = spec.createStore()
  const seq = indices.map((idx) => actions[idx]).filter((a): a is ReactExternalStoreAction<Action> => a !== undefined)
  let notified = 0
  let replayDrift = false
  const unsub = store.subscribe(() => {
    notified += 1
    if (!Object.is(store.getSnapshot(), store.getSnapshot())) replayDrift = true
  })
  const bad = seq.some((act) => {
    notified = 0
    const before = store.getSnapshot()
    act.run()
    return recordSequenceIssue(spec, seq, act, !Object.is(before, store.getSnapshot()), notified, replayDrift, findings)
  })
  unsub()
  return bad
}

/** Verify an external store against React's `useSyncExternalStore` contract. */
export const verifyReactExternalStoreContract = <Snapshot, Action = string>(spec: ReactExternalStoreContractSpec<Snapshot, Action>): VerificationReceipt => {
  const findings: ReceiptFinding[] = []
  const { store, actions = [] } = spec.createStore()
  checkSnapshotIdempotency(spec.name, store, findings)
  checkServerSnapshot(spec.name, store, spec.requireServerSnapshot !== false, findings)
  checkStrictModeTeardown(spec, findings)
  const seqs = generateSequences(
    actions.map((_, idx) => idx),
    spec.depth ?? 3,
    128
  )
  seqs.some((seq) => checkStoreSequence(spec, seq, findings))
  const detail = `Verified snapshot idempotency, server snapshot, StrictMode teardown, and ${seqs.length} bounded action sequence(s).`
  const proved = findings.length === 0 ? [claim(spec.name, "useSyncExternalStore conformance", detail)] : []
  return createReceipt({ target: spec.name, engine: "native", proved, findings, trustBoundary: TRUST })
}

const checkBailout = <State, Action>(
  spec: ReactReducerContractSpec<State, Action>,
  frozenInput: State,
  out: State,
  trace: string,
  isNoOp: boolean,
  findings: ReceiptFinding[]
): { readonly next: State; readonly stop: boolean } => {
  if (!deepEqual(frozenInput, out) || Object.is(frozenInput, out)) return { next: out, stop: false }
  const msg = "Reducer returned a new object identical to the previous state, breaking Object.is bailout."
  const ce = `Trace "${trace}" produced a deeply equal state with a new reference. Return the original state reference when nothing changed.`
  findings.push(finding("reducer-bailout-broken", spec.name, msg, ce, isNoOp ? "error" : "warning"))
  return { next: out, stop: isNoOp }
}

const validateReducerOutput = <State, Action>(
  spec: ReactReducerContractSpec<State, Action>,
  frozenInput: State,
  inputState: State,
  out: State,
  action: Action,
  trace: string,
  isNoOp: boolean,
  findings: ReceiptFinding[]
): { readonly next?: State; readonly stop: boolean } => {
  const copyBefore = cloneValue(inputState)
  const copyAfter = cloneValue(inputState)
  const out2 = spec.reducer(copyAfter, action)
  if (!deepEqual(copyBefore, copyAfter)) {
    const msg = `Reducer mutated its input state in place for action "${formatAction(action, spec.labelAction)}".`
    findings.push(finding("reducer-in-place-mutation", spec.name, msg, `Trace "${trace}" altered the input state object directly instead of returning a fresh copy.`))
    return { stop: true }
  }
  if (!deepEqual(out, out2)) {
    const msg = `Reducer returned different results for the same state and action "${formatAction(action, spec.labelAction)}".`
    findings.push(finding("reducer-nondeterministic", spec.name, msg, `Trace "${trace}" produced non-deterministic output across two identical invocations.`))
    return { stop: true }
  }
  return checkBailout(spec, frozenInput, out, trace, isNoOp, findings)
}

const runReducerStep = <State, Action>(
  spec: ReactReducerContractSpec<State, Action>,
  inputState: State,
  action: Action,
  trace: string,
  isNoOp: boolean,
  findings: ReceiptFinding[]
): { readonly next?: State; readonly stop: boolean } => {
  const frozen = deepFreeze(cloneValue(inputState))
  try {
    return validateReducerOutput(spec, frozen, inputState, spec.reducer(frozen, action), action, trace, isNoOp, findings)
  } catch (err) {
    const msg = stripDot(err instanceof Error ? err.message : String(err))
    const ce = `Trace "${trace}" threw on frozen input state: ${msg}. Return a new object instead of mutating state.`
    findings.push(finding("reducer-in-place-mutation", spec.name, `Reducer mutated its input state in place for action "${formatAction(action, spec.labelAction)}".`, ce))
    return { stop: true }
  }
}

const checkReducerSequence = <State, Action>(spec: ReactReducerContractSpec<State, Action>, seq: readonly Action[], findings: ReceiptFinding[]): boolean => {
  let state = spec.initialState()
  const labels: string[] = []
  return seq.some((act) => {
    labels.push(formatAction(act, spec.labelAction))
    const step = runReducerStep(spec, state, act, labels.join(" -> "), false, findings)
    if (step.next !== undefined) state = step.next
    return step.stop || step.next === undefined
  })
}

/** Verify reducer purity, determinism, and `Object.is` bailout correctness across bounded action sequences. */
export const verifyReactReducerContract = <State, Action>(spec: ReactReducerContractSpec<State, Action>): VerificationReceipt => {
  const findings: ReceiptFinding[] = []
  const noOps = spec.noOpActions ?? []
  noOps.some((act) => runReducerStep(spec, spec.initialState(), act, formatAction(act, spec.labelAction), true, findings).stop)
  const seqs = generateSequences(spec.actions, spec.depth ?? 3, 200)
  seqs.some((seq) => checkReducerSequence(spec, seq, findings))
  const detail = `Checked ${seqs.length} bounded action sequence(s) and ${noOps.length} no-op action(s).`
  const proved = findings.some((f) => f.severity === "error") ? [] : [claim(spec.name, "Reducer purity, determinism, and bailout", detail)]
  return createReceipt({ target: spec.name, engine: "native", proved, findings, trustBoundary: TRUST })
}

interface ScheduleNode<State, Action> {
  readonly baseState: State
  readonly pendingDeferred: readonly ReactTransitionScheduleAction<State, Action>[]
  readonly pendingOptimistic: readonly ReactTransitionScheduleAction<State, Action>[]
  readonly trace: readonly string[]
  readonly depth: number
}
const foldVisible = <State, Action>(node: ScheduleNode<State, Action>): State => node.pendingOptimistic.reduce((s, opt) => opt.apply(s), node.baseState)

const checkScheduleNode = <State, Action>(spec: ReactTransitionScheduleContractSpec<State, Action>, node: ScheduleNode<State, Action>, findings: ReceiptFinding[]): boolean => {
  const beforeBase = cloneValue(node.baseState)
  const visible = foldVisible(node)
  if (!deepEqual(beforeBase, node.baseState)) {
    const ce = `Trace "${node.trace.join(" -> ")}" leaked optimistic state into baseState so rollback cannot restore the prior value.`
    findings.push(finding("transition-rollback-leak", spec.name, "Optimistic overlay mutated the committed base state in place.", ce))
    return true
  }
  if (spec.invariant === undefined || spec.invariant(visible, { pendingCount: node.pendingDeferred.length, optimisticCount: node.pendingOptimistic.length })) return false
  const ce = `Trace "${node.trace.join(" -> ")}" ended with ${node.pendingDeferred.length} pending deferred and ${node.pendingOptimistic.length} optimistic update(s).`
  findings.push(finding("transition-invariant-violation", spec.name, "Transition schedule reached a state that violates the declared invariant.", ce))
  return true
}

const applyLaneDispatch = <State, Action>(node: ScheduleNode<State, Action>, action: ReactTransitionScheduleAction<State, Action>): ScheduleNode<State, Action> => {
  const trace = [...node.trace, `${action.lane}:${String(action.name)}`]
  if (action.lane === "urgent") return { ...node, baseState: action.apply(cloneValue(node.baseState)), trace, depth: node.depth + 1 }
  if (action.lane === "deferred") return { ...node, pendingDeferred: [...node.pendingDeferred, action], trace, depth: node.depth + 1 }
  return { ...node, pendingOptimistic: [...node.pendingOptimistic, action], trace, depth: node.depth + 1 }
}

const commitFirstDeferred = <State, Action>(node: ScheduleNode<State, Action>): ScheduleNode<State, Action> => {
  const first = node.pendingDeferred[0]!
  return {
    baseState: first.apply(cloneValue(node.baseState)),
    pendingDeferred: node.pendingDeferred.slice(1),
    pendingOptimistic: node.pendingOptimistic,
    trace: [...node.trace, `commit-deferred:${String(first.name)}`],
    depth: node.depth,
  }
}

const pushOptimisticSettlements = <State, Action>(node: ScheduleNode<State, Action>, out: ScheduleNode<State, Action>[]): void => {
  const first = node.pendingOptimistic[0]!
  const rest = node.pendingOptimistic.slice(1)
  if (first.outcome !== "rollback")
    out.push({
      baseState: first.apply(cloneValue(node.baseState)),
      pendingDeferred: node.pendingDeferred,
      pendingOptimistic: rest,
      trace: [...node.trace, `commit-optimistic:${String(first.name)}`],
      depth: node.depth,
    })
  if (first.outcome !== "commit")
    out.push({
      baseState: node.baseState,
      pendingDeferred: node.pendingDeferred,
      pendingOptimistic: rest,
      trace: [...node.trace, `rollback-optimistic:${String(first.name)}`],
      depth: node.depth,
    })
}

const expandScheduleNode = <State, Action>(
  spec: ReactTransitionScheduleContractSpec<State, Action>,
  node: ScheduleNode<State, Action>,
  maxDepth: number
): ScheduleNode<State, Action>[] => {
  const next = node.depth < maxDepth ? spec.actions.map((act) => applyLaneDispatch(node, act)) : []
  if (node.pendingDeferred.length > 0) next.push(commitFirstDeferred(node))
  if (node.pendingOptimistic.length > 0) pushOptimisticSettlements(node, next)
  return next
}

const isOptimisticLeak = <State, Action>(spec: ReactTransitionScheduleContractSpec<State, Action>, act: ReactTransitionScheduleAction<State, Action>): boolean => {
  const base = spec.initialState()
  const snapshot = cloneValue(base)
  act.apply(base)
  return !(spec.statesEqual ?? deepEqual)(base, snapshot)
}

const checkRollbackConvergence = <State, Action>(spec: ReactTransitionScheduleContractSpec<State, Action>, findings: ReceiptFinding[]): void => {
  const leak = spec.actions.find((act) => act.lane === "optimistic" && isOptimisticLeak(spec, act))
  if (leak === undefined) return
  const ce = `Applying optimistic action "${String(leak.name)}" mutated the base state so rolling it back leaves stale changes behind.`
  findings.push(finding("transition-rollback-leak", spec.name, `Optimistic action "${String(leak.name)}" did not converge back to base state on rollback.`, ce))
}

const runScheduleBfs = <State, Action>(spec: ReactTransitionScheduleContractSpec<State, Action>, maxDepth: number, findings: ReceiptFinding[]): number => {
  const queue: ScheduleNode<State, Action>[] = [{ baseState: spec.initialState(), pendingDeferred: [], pendingOptimistic: [], trace: [], depth: 0 }]
  let explored = 0
  while (queue.length > 0 && explored < 256) {
    const node = queue.shift()!
    explored += 1
    if (checkScheduleNode(spec, node, findings)) break
    queue.push(...expandScheduleNode(spec, node, maxDepth))
  }
  return explored
}

/** Bounded model check over urgent, deferred, and optimistic React transition schedules. */
export const verifyReactTransitionScheduleContract = <State, Action = string>(spec: ReactTransitionScheduleContractSpec<State, Action>): VerificationReceipt => {
  const findings: ReceiptFinding[] = []
  checkRollbackConvergence(spec, findings)
  const maxDepth = spec.depth ?? 3
  const explored = findings.length === 0 ? runScheduleBfs(spec, maxDepth, findings) : 0
  const proved =
    findings.length === 0
      ? [claim(spec.name, "Transition schedule convergence", `Explored ${explored} interleaved urgent/deferred/optimistic schedule state(s) to depth ${maxDepth}.`)]
      : []
  return createReceipt({ target: spec.name, engine: "native", proved, findings, trustBoundary: TRUST })
}
