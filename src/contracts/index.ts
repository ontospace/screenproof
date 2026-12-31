// lemmascript-exempt(io-adapter): Browser-safe runtime conformance helpers for stores, reducers, and reactive signals.

export interface ContractCheckEntry {
  readonly name: string
  readonly ok: boolean
  readonly message?: string
}

export interface ContractCheckReport {
  readonly schemaVersion: 1
  readonly ok: boolean
  readonly checks: readonly ContractCheckEntry[]
  readonly failures: readonly string[]
}

export interface ExternalStoreLike<T> {
  readonly getSnapshot: () => T
  readonly subscribe: (listener: () => void) => () => void
  readonly getServerSnapshot?: () => T
}

export interface StoreContractOptions<T> {
  readonly triggerUpdate?: () => void
  readonly assert?: boolean
  readonly expectedServerSnapshot?: T
}

export interface StoreContractSpec<T> extends StoreContractOptions<T> {
  readonly store: ExternalStoreLike<T>
}

export interface ReducerContractOptions<M> {
  readonly noopMessages?: readonly M[]
  readonly assert?: boolean
  readonly checkNoopStability?: boolean
}

export interface ReducerContractSpec<S, M> extends ReducerContractOptions<M> {
  readonly reducer: (state: S, msg: M) => S
  readonly initial: S
  readonly messages: readonly M[]
  readonly invariant: (state: S) => boolean
}

export interface SignalDiamondGraph<T> {
  readonly setSource: (value: T) => void
  readonly subscribeDerived: (listener: (value: T) => void) => () => void
  readonly readDerived?: () => T
  readonly isConsistent?: (derived: T) => boolean
}

export interface SignalContractOptions<T> {
  readonly values: readonly T[]
  readonly postDisposeValue?: T
  readonly assert?: boolean
}

export interface SignalContractSpec<T> extends SignalContractOptions<T> {
  readonly createGraph: () => SignalDiamondGraph<T>
}

const passEntry = (name: string): ContractCheckEntry => ({ name, ok: true })
const failEntry = (name: string, message: string): ContractCheckEntry => ({ name, ok: false, message })
const entryFromList = (name: string, failures: readonly string[]): ContractCheckEntry => (failures.length === 0 ? passEntry(name) : failEntry(name, failures.join("; ")))

const buildReport = (subject: string, checks: readonly ContractCheckEntry[], shouldAssert: boolean): ContractCheckReport => {
  const failures = checks.filter((c) => !c.ok).map((c) => `${c.name}: ${c.message ?? "failed"}`)
  const report: ContractCheckReport = { schemaVersion: 1, ok: failures.length === 0, checks, failures }
  if (!report.ok && shouldAssert) throw new Error(`${subject} contract failed:\n- ${failures.join("\n- ")}`)
  return report
}

const isPlainObject = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v)
const bothArrays = (a: unknown, b: unknown): boolean => Array.isArray(a) && Array.isArray(b)
const bothObjects = (a: unknown, b: unknown): boolean => isPlainObject(a) && isPlainObject(b)

const sameKeys = (a: Record<string, unknown>, b: Record<string, unknown>): boolean => {
  const ka = Object.keys(a)
  return ka.length === Object.keys(b).length && ka.every((k) => k in b && deepEqual(a[k], b[k]))
}

const deepEqualArrays = (a: readonly unknown[], b: readonly unknown[]): boolean => a.length === b.length && a.every((v, i) => deepEqual(v, b[i]))

const deepEqual = (a: unknown, b: unknown): boolean => {
  if (Object.is(a, b)) return true
  if (bothArrays(a, b)) return deepEqualArrays(a as readonly unknown[], b as readonly unknown[])
  return bothObjects(a, b) ? sameKeys(a as Record<string, unknown>, b as Record<string, unknown>) : false
}

const cloneValue = (v: unknown): unknown => {
  if (Array.isArray(v)) return v.map(cloneValue)
  if (!isPlainObject(v)) return v
  const out: Record<string, unknown> = {}
  for (const [k, item] of Object.entries(v)) out[k] = cloneValue(item)
  return out
}

const checkSnapshotStability = <T>(store: ExternalStoreLike<T>): ContractCheckEntry =>
  Object.is(store.getSnapshot(), store.getSnapshot())
    ? passEntry("snapshot-stability")
    : failEntry("snapshot-stability", "getSnapshot() returned distinct references without an update")

const matchesExpectedServer = <T>(first: T, opts: StoreContractOptions<T>): boolean => !("expectedServerSnapshot" in opts) || Object.is(first, opts.expectedServerSnapshot)

const checkServerSnapshot = <T>(store: ExternalStoreLike<T>, opts: StoreContractOptions<T>): ContractCheckEntry | undefined => {
  if (store.getServerSnapshot === undefined) return undefined
  const first = store.getServerSnapshot()
  if (!Object.is(first, store.getServerSnapshot())) return failEntry("server-snapshot-stability", "getServerSnapshot() returned distinct references")
  return matchesExpectedServer(first, opts)
    ? passEntry("server-snapshot-stability")
    : failEntry("server-snapshot-stability", "getServerSnapshot() did not match expectedServerSnapshot")
}

const errorText = (err: unknown): string => (err instanceof Error ? err.message : String(err))

const tryDoubleUnsubscribe = (unsub: () => void): ContractCheckEntry => {
  try {
    unsub()
    unsub()
    return passEntry("unsubscribe-idempotency")
  } catch (err) {
    return failEntry("unsubscribe-idempotency", `calling unsubscribe twice threw: ${errorText(err)}`)
  }
}

const checkUnsubscribeDelivery = <T>(store: ExternalStoreLike<T>, trigger: (() => void) | undefined): ContractCheckEntry => {
  if (trigger === undefined) return passEntry("unsubscribe-silence")
  let calls = 0
  const unsub = store.subscribe(() => {
    calls += 1
  })
  unsub()
  unsub()
  trigger()
  return calls === 0 ? passEntry("unsubscribe-silence") : failEntry("unsubscribe-silence", `unsubscribed listener was invoked ${calls} time(s)`)
}

const isMismatchWithFinal = <T>(observed: readonly T[], finalSnap: T): boolean => observed.length > 0 && !Object.is(observed[observed.length - 1], finalSnap)

const checkTearFreedom = <T>(store: ExternalStoreLike<T>, trigger: (() => void) | undefined): ContractCheckEntry => {
  if (trigger === undefined) return passEntry("tear-freedom")
  const observed: T[] = []
  let torn = false
  const unsub = store.subscribe(() => {
    const a = store.getSnapshot()
    if (!Object.is(a, store.getSnapshot())) torn = true
    observed.push(a)
  })
  trigger()
  unsub()
  const bad = torn || isMismatchWithFinal(observed, store.getSnapshot())
  return bad ? failEntry("tear-freedom", "subscriber observed a torn snapshot inconsistent with final getSnapshot()") : passEntry("tear-freedom")
}

/** Verify external store snapshot stability, tear freedom, and subscribe/unsubscribe idempotency. */
export const verifyStoreContract = <T>(spec: StoreContractSpec<T>): ContractCheckReport => {
  const { store } = spec
  const checks: ContractCheckEntry[] = [checkSnapshotStability(store)]
  const serverCheck = checkServerSnapshot(store, spec)
  if (serverCheck !== undefined) checks.push(serverCheck)
  checks.push(tryDoubleUnsubscribe(store.subscribe(() => {})))
  checks.push(checkTearFreedom(store, spec.triggerUpdate))
  checks.push(checkUnsubscribeDelivery(store, spec.triggerUpdate))
  return buildReport("Store", checks, spec.assert === true)
}

interface TransitionResult<S> {
  readonly next: S
  readonly purityFailure?: string
  readonly noopFailure?: string
}

const checkClonedNoop = <S>(first: S, state: S, index: number, checkNoop: boolean): string | undefined =>
  checkNoop && deepEqual(first, state) && !Object.is(first, state) ? `step ${index}: no-op transition returned a cloned state reference` : undefined

const checkReducerTransition = <S, M>(reducer: (state: S, msg: M) => S, state: S, msg: M, index: number, checkNoop: boolean): TransitionResult<S> => {
  const before = cloneValue(state)
  const first = reducer(state, msg)
  const second = reducer(state, msg)
  if (!deepEqual(before, state)) return { next: first, purityFailure: `step ${index}: reducer mutated input state in place` }
  if (!deepEqual(first, second)) return { next: first, purityFailure: `step ${index}: reducer returned non-deterministic output` }
  const noopFailure = checkClonedNoop(first, state, index, checkNoop)
  return noopFailure !== undefined ? { next: first, noopFailure } : { next: first }
}

const checkExplicitNoops = <S, M>(reducer: (state: S, msg: M) => S, state: S, noopMessages: readonly M[]): ContractCheckEntry => {
  for (const msg of noopMessages) {
    if (!Object.is(reducer(state, msg), state)) {
      return failEntry("noop-reference-stability", "no-op message returned a new reference instead of the input state")
    }
  }
  return passEntry("noop-reference-stability")
}

const collectStepFailures = <S>(step: TransitionResult<S>, purity: string[], noop: string[]): void => {
  if (step.purityFailure !== undefined) purity.push(step.purityFailure)
  if (step.noopFailure !== undefined) noop.push(step.noopFailure)
}

const runReducerSequence = <S, M>(
  reducer: (state: S, msg: M) => S,
  initial: S,
  messages: readonly M[],
  invariant: (state: S) => boolean,
  checkNoop: boolean
): { readonly finalState: S; readonly purity: readonly string[]; readonly inv: readonly string[]; readonly noop: readonly string[] } => {
  const inv: string[] = invariant(initial) ? [] : ["initial state violated invariant"]
  const purity: string[] = []
  const noop: string[] = []
  let state = initial
  messages.forEach((msg, idx) => {
    const step = checkReducerTransition(reducer, state, msg, idx, checkNoop)
    collectStepFailures(step, purity, noop)
    state = step.next
    if (!invariant(state)) inv.push(`step ${idx}: invariant violated after transition`)
  })
  return { finalState: state, purity, inv, noop }
}

/** Verify reducer purity/determinism, invariant preservation, and clone-free no-op stability. */
export const verifyReducerContract = <S, M>(spec: ReducerContractSpec<S, M>): ContractCheckReport => {
  const run = runReducerSequence(spec.reducer, spec.initial, spec.messages, spec.invariant, spec.checkNoopStability !== false)
  const checks: ContractCheckEntry[] = [
    entryFromList("purity-determinism", run.purity),
    entryFromList("invariant-preservation", run.inv),
    entryFromList("noop-stability", run.noop),
  ]
  if (spec.noopMessages !== undefined) checks.push(checkExplicitNoops(spec.reducer, run.finalState, spec.noopMessages))
  return buildReport("Reducer", checks, spec.assert === true)
}

const hasInconsistentEmission = <T>(emitted: readonly T[], pred: ((derived: T) => boolean) | undefined): boolean => pred !== undefined && emitted.some((v) => !pred(v))

const checkSignalValueStep = <T>(graph: SignalDiamondGraph<T>, value: T, seen: T[], failures: string[]): void => {
  const before = seen.length
  graph.setSource(value)
  const emitted = seen.slice(before)
  if (emitted.length > 1) failures.push(`diamond glitch: observer invoked ${emitted.length} times for a single source update`)
  if (hasInconsistentEmission(emitted, graph.isConsistent)) failures.push("diamond glitch: observer saw an inconsistent intermediate state")
}

const checkFinalDerivedRead = <T>(graph: SignalDiamondGraph<T>, seen: readonly T[]): string | undefined => {
  if (graph.readDerived === undefined || seen.length === 0) return undefined
  return Object.is(seen[seen.length - 1], graph.readDerived()) ? undefined : "last observed derived value did not match readDerived()"
}

const tryDoubleDispose = (dispose: () => void): string | undefined => {
  try {
    dispose()
    dispose()
    return undefined
  } catch (err) {
    return `calling dispose twice threw: ${errorText(err)}`
  }
}

const checkDisposalCompleteness = <T>(graph: SignalDiamondGraph<T>, dispose: () => void, seen: T[], nextValue: T | undefined): ContractCheckEntry => {
  const countBefore = seen.length
  const err = tryDoubleDispose(dispose)
  if (err !== undefined) return failEntry("disposal-completeness", err)
  if (nextValue !== undefined) graph.setSource(nextValue)
  return seen.length === countBefore ? passEntry("disposal-completeness") : failEntry("disposal-completeness", `disposed observer was invoked ${seen.length - countBefore} time(s)`)
}

/** Verify glitch-free diamond propagation and disposal completeness for reactive signal graphs. */
export const verifySignalContract = <T>(spec: SignalContractSpec<T>): ContractCheckReport => {
  const graph = spec.createGraph()
  const seen: T[] = []
  const dispose = graph.subscribeDerived((v) => {
    seen.push(v)
  })
  const glitchFailures: string[] = []
  for (const value of spec.values) checkSignalValueStep(graph, value, seen, glitchFailures)
  const readMismatch = checkFinalDerivedRead(graph, seen)
  if (readMismatch !== undefined) glitchFailures.push(readMismatch)
  const disposalCheck = checkDisposalCompleteness(graph, dispose, seen, spec.postDisposeValue ?? spec.values[0])
  return buildReport("Signal", [entryFromList("glitch-free-diamond", glitchFailures), disposalCheck], spec.assert === true)
}
