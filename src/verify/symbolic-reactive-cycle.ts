import { mapAsync } from "../lang/ts/async"
import type { SingleCallbackFixedPoint } from "./symbolic-reactive-fixed-point"
import type { ProofLevel } from "../receipt"
import type { ReactiveCallback, ReactiveProgram, ReactiveValue } from "./symbolic-reactive-program"
import { reactiveFootprint, type ReactiveFootprint } from "./symbolic-reactive-effects"
import {
  evaluate,
  executeReactiveFunction,
  isReactiveObject,
  isReactiveThrow,
  OpaqueReactiveExecution,
  reactiveRuntime,
  type ReactiveEvent,
  type ReactiveRuntime,
} from "./symbolic-reactive-runtime"

export interface CycleDecision {
  readonly status: "proved" | "refuted" | "unknown"
  readonly level: ProofLevel
  readonly detail: string
  readonly counterexample?: string
}

export interface ReactiveCycleSite {
  readonly callback: ReactiveCallback
  readonly subject: string
  readonly componentSize: number
  readonly decision: CycleDecision
  readonly fixedPoint?: SingleCallbackFixedPoint
}

// Per-watcher job limit used by the Vue development scheduler. The first
// execution is counted separately from the recursion check.
const VUE_MAX_CALLBACKS = 101
const SVELTE_MAX_ROOT_RUNS = 1002
const SEARCH_STEPS = 1150
const SEARCH_STATES = 20_000

interface Node {
  readonly site: ReactiveCallback
  readonly access: ReactiveFootprint
  readonly sourceAccess: ReactiveFootprint | undefined
}

interface SearchState {
  readonly values: ReadonlyMap<string, ReactiveValue>
  readonly reads: readonly ReadonlySet<string>[]
  readonly observations: readonly ReactiveValue[]
  readonly pending: readonly number[]
  readonly force: ReadonlySet<number>
  readonly nextIdentity: number
  readonly trace: readonly string[]
  readonly counts: readonly number[]
}

const result = (status: CycleDecision["status"], level: ProofLevel, detail: string, counterexample?: string): CycleDecision => ({
  status,
  level,
  detail,
  ...(counterexample !== undefined ? { counterexample } : {}),
})
const intersection = (a: ReadonlySet<string>, b: ReadonlySet<string>): boolean => [...a].some((id) => b.has(id))

const accessFor = (program: ReactiveProgram, site: ReactiveCallback): Node => ({
  site,
  access: reactiveFootprint(program, site.fn, new Set(), true, program.bindings.framework === "vue" ? site.fn.params[site.kind === "watch" ? 2 : 0] : undefined),
  sourceAccess: site.source !== undefined ? reactiveFootprint(program, site.source) : undefined,
})
const tracked = (n: Node): ReadonlySet<string> => n.sourceAccess?.reads ?? n.access.reads
const influences = (nodes: readonly Node[]): readonly (readonly number[])[] =>
  nodes.map((n, i) => nodes.flatMap((r, j) => ((i !== j || n.site.selfTriggers) && intersection(n.access.writes, tracked(r)) ? [j] : [])))

const ancestorsOf = (edges: readonly (readonly number[])[], start: number): Set<number> => {
  const nodes = new Set([start])
  const pending = [start]
  for (let next = pending.pop(); next !== undefined; next = pending.pop()) {
    edges.forEach((to, from) => {
      if (to.includes(next!) && !nodes.has(from)) {
        nodes.add(from)
        pending.push(from)
      }
    })
  }
  return nodes
}
const reaches = (graph: readonly (readonly number[])[], from: number, target: number): boolean => {
  const seen = new Set<number>()
  const pending = [...(graph[from] ?? [])]
  for (let n = pending.pop(); n !== undefined; n = pending.pop()) {
    if (n === target) return true
    if (seen.has(n)) continue
    seen.add(n)
    pending.push(...(graph[n] ?? []))
  }
  return false
}

const display = (v: ReactiveValue): string => {
  if (isReactiveObject(v)) return `reference #${v.identity}`
  if (typeof v === "string") return JSON.stringify(v)
  if (Object.is(v, -0)) return "-0"
  return String(v)
}

const readEvents = (events: readonly ReactiveEvent[]): ReadonlySet<string> => new Set(events.flatMap((e) => (e.kind === "read" && e.tracked ? [e.id] : [])))
const resetRun = (ctx: ReactiveRuntime, tracking: boolean): void => {
  ctx.events.length = 0
  ctx.tracking = tracking
  ctx.fuel = 25_000
}

const sameObservation = (before: ReactiveValue, after: ReactiveValue, arraySource: boolean): boolean => {
  if (!arraySource) return Object.is(before, after)
  if (!isReactiveObject(before) || !isReactiveObject(after) || before.fields.size !== after.fields.size) return false
  return [...before.fields].every(([k, val]) => Object.is(val, after.fields.get(k)))
}

const initialState = async (program: ReactiveProgram, nodes: readonly Node[], externals: ReadonlyMap<string, ReactiveValue>, forced: number | undefined): Promise<SearchState> => {
  const ctx = reactiveRuntime(program, externals)
  const relevant = new Set(nodes.flatMap((n) => [...tracked(n), ...n.access.writes]))
  // Initialize declared cells in source order. Unused opaque initializers cannot
  // make the independent component inconclusive.
  for (const [id, c] of program.cells) {
    try {
      ctx.values.set(id, await evaluate(c.initial, ctx))
    } catch (e) {
      if (relevant.has(id)) throw e
    }
  }
  const reads: ReadonlySet<string>[] = []
  const observations: ReactiveValue[] = []
  const pending: number[] = []
  for (const [i, n] of nodes.entries()) {
    if (n.site.source !== undefined) {
      resetRun(ctx, true)
      const val = await executeReactiveFunction(ctx, n.site.source, [])
      if (ctx.events.some((event) => event.kind !== "read")) throw new OpaqueReactiveExecution("A Vue watch source performs a side effect")
      reads.push(readEvents(ctx.events))
      observations.push(n.site.immediate ? undefined : val)
      if (n.site.immediate || forced === i) pending.push(i)
    } else {
      reads.push(new Set())
      observations.push(undefined)
      pending.push(i)
    }
  }
  return {
    values: ctx.values,
    reads,
    observations,
    pending,
    force: forced === undefined ? new Set() : new Set([forced]),
    nextIdentity: ctx.nextIdentity,
    trace: [],
    counts: nodes.map(() => 0),
  }
}

const switchOld = (value: ReactiveValue): ReactiveValue =>
  typeof value === "number" ? (value === 0 ? 1 : 0) : typeof value === "string" ? (value === "" ? "x" : "") : typeof value === "boolean" ? !value : undefined

const step = async (program: ReactiveProgram, nodes: readonly Node[], state: SearchState, at: number, externals: ReadonlyMap<string, ReactiveValue>): Promise<SearchState> => {
  const n = nodes[at]!
  const ctx = reactiveRuntime(program, externals)
  for (const [id, v] of state.values) ctx.values.set(id, v)
  ctx.nextIdentity = state.nextIdentity
  const reads = [...state.reads]
  const observations = [...state.observations]
  const queue = new Set(state.pending.filter((i) => i !== at))
  const force = new Set(state.force)
  const isForced = force.delete(at)
  const counts = [...state.counts]
  counts[at] = (counts[at] ?? 0) + 1
  if (n.site.source !== undefined) {
    const newVal = await executeReactiveFunction(ctx, n.site.source, [])
    if (ctx.events.some((event) => event.kind !== "read")) throw new OpaqueReactiveExecution("A Vue watch source performs a side effect")
    reads[at] = readEvents(ctx.events)
    const oldVal = isForced ? switchOld(newVal) : observations[at]
    observations[at] = newVal
    const notify = isForced || !sameObservation(oldVal, newVal, n.site.arraySource === true)
    resetRun(ctx, false)
    if (notify) {
      try {
        await executeReactiveFunction(ctx, n.site.fn, [newVal, oldVal])
      } catch (err) {
        if (!isReactiveThrow(err)) throw err
      }
    }
  } else {
    try {
      await executeReactiveFunction(ctx, n.site.fn, [])
    } catch (err) {
      if (!isReactiveThrow(err)) throw err
    }
    reads[at] = readEvents(ctx.events)
  }
  let suspended = false
  const writes: string[] = []
  for (const event of ctx.events) {
    if (event.kind === "await") suspended = true
    if (event.kind !== "write" || !event.changed) continue
    if (suspended && nodes.some((target) => tracked(target).has(event.id))) {
      throw new OpaqueReactiveExecution("A post-await write can restart the reactive flush on another turn")
    }
    for (const [i, deps] of reads.entries()) if (deps.has(event.id) && (i !== at || n.site.selfTriggers)) queue.add(i)
    const subject = program.cells.get(event.id)?.subject ?? "cell"
    writes.push(`${subject} ${display(event.previous)} → ${display(event.value)}`)
  }
  const line = program.bindings.sf.getLineAndCharacterOfPosition(n.site.node.getStart()).line + 1
  const last = `line ${line}${writes.length > 0 ? ` (${writes.join(", ")})` : ""}`
  return { values: ctx.values, reads, observations, pending: [...queue], force, nextIdentity: ctx.nextIdentity, trace: [...state.trace, last], counts }
}

const stateKey = (state: SearchState, ordered: boolean): string => {
  const objects = new Map<ReactiveValue, number>()
  const valueKey = (v: ReactiveValue): unknown => {
    if (!isReactiveObject(v)) return [typeof v, display(v)]
    const known = objects.get(v)
    if (known !== undefined) return ["alias", known]
    const id = objects.size
    objects.set(v, id)
    return ["reference", id, v.array, [...v.fields].map(([s, val]) => [s, valueKey(val)])]
  }
  return JSON.stringify([
    [...state.values.entries()].map(([id, v]) => [id, valueKey(v)]),
    state.reads.map((keys) => [...keys].sort()),
    state.observations.map(valueKey),
    ordered ? state.pending : [...state.pending].sort((a, b) => a - b),
    [...state.force],
  ])
}
const traceText = (state: SearchState, start: string): string => {
  const trace = state.trace.length > 8 ? [...state.trace.slice(0, 5), "…", ...state.trace.slice(-3)] : state.trace
  return `${start}. ${state.trace.length} runs: ${trace.join(" → ")}.`
}

const search = async (
  program: ReactiveProgram,
  nodes: readonly Node[],
  external: ReadonlyMap<string, ReactiveValue>,
  forced: number | undefined,
  ordered: boolean
): Promise<CycleDecision> => {
  const start = forced === undefined ? "After registration" : `After an external notification of watcher ${forced + 1} at its declared value`
  const active = new Set<string>()
  const done = new Map<string, number>()
  let explored = 0
  const visit = async (state: SearchState): Promise<CycleDecision | undefined> => {
    if (state.pending.length === 0) return undefined
    const key = stateKey(state, ordered)
    if (active.has(key)) return result("refuted", "model-checked", "A reachable reactive state repeats with pending work.", traceText(state, start))
    if (ordered && program.bindings.framework === "vue" && state.pending.some((i) => (state.counts[i] ?? 0) >= VUE_MAX_CALLBACKS)) {
      return result("refuted", "bounded-model-checked", "A Vue 3 watcher remains queued after exceeding the development scheduler recursion limit.", traceText(state, start))
    }
    if (ordered && program.bindings.framework === "svelte" && nodes.length === 1 && state.trace.length >= SVELTE_MAX_ROOT_RUNS) {
      return result("refuted", "bounded-model-checked", "A Svelte effect remains queued past the client scheduler flush limit.", traceText(state, start))
    }
    if (++explored > SEARCH_STATES || state.trace.length >= SEARCH_STEPS) {
      return result("unknown", "unverified", `The graph has not settled within ${SEARCH_STEPS} runs or ${SEARCH_STATES} states.`, traceText(state, start))
    }
    const depth = state.trace.length
    if ((done.get(key) ?? -1) >= depth) return undefined
    active.add(key)
    let unknown: CycleDecision | undefined
    for (const next of ordered ? state.pending.slice(0, 1) : state.pending) {
      let outcome: CycleDecision | undefined
      try {
        outcome = await visit(await step(program, nodes, state, next, external))
      } catch (e) {
        if (!(e instanceof OpaqueReactiveExecution)) throw e
        outcome = result("unknown", "unverified", e.message)
      }
      if (outcome?.status === "refuted") return outcome
      unknown ??= outcome
    }
    active.delete(key)
    if (unknown === undefined) done.set(key, depth)
    return unknown
  }
  try {
    return (
      (await visit(await initialState(program, nodes, external, forced))) ??
      result("proved", "model-checked", `All ${explored} reachable callback states settle after the modeled trigger.`)
    )
  } catch (e) {
    if (!(e instanceof OpaqueReactiveExecution)) throw e
    return result("unknown", "unverified", e.message)
  }
}

const analyzeComponent = async (program: ReactiveProgram, nodes: readonly Node[]): Promise<CycleDecision> => {
  const inputs = [...program.external].filter(([id]) => !id.startsWith("comparator:"))
  const finite = inputs.filter(([, t]) => t === "boolean")
  const unboundedInputs = inputs.filter(([, t]) => t !== "boolean")
  if (finite.length > 8) return result("unknown", "unverified", "More than eight independent Boolean inputs in the reactive flush")
  const forced = [undefined, ...nodes.flatMap((n, i) => (n.site.kind === "watch" && !n.site.immediate ? [i] : []))]
  const needExternal = nodes.some((n) => [...tracked(n)].some((id) => program.outsideWrites.has(id)))
  let pending: CycleDecision | undefined
  let latest: CycleDecision | undefined
  for (let bits = 0; bits < 2 ** finite.length; bits++) {
    const values = new Map<string, ReactiveValue>(finite.map(([id], i) => [id, (bits & (1 << i)) !== 0]))
    for (const trigger of forced) {
      const first = await search(program, nodes, values, trigger, true)
      if (first.status === "refuted") return first
      const all = await search(program, nodes, values, trigger, false)
      if (all.status === "refuted") {
        pending ??= result("unknown", "unverified", "A callback order beyond the verified runtime scheduler can keep pending work.", all.counterexample)
      } else if (all.status === "unknown") pending ??= all
      else latest = all
    }
  }
  if (pending !== undefined) return pending
  if (unboundedInputs.length > 0 && latest === undefined) return result("unknown", "unverified", "The flush has an unbounded symbolic input.")
  if (needExternal) return result("unknown", "unverified", "A mutable reactive input can be written outside the modeled flush.")
  return latest ?? result("unknown", "unverified", "No reactive transition was established.")
}

export const analyzeReactiveCycles = async (program: ReactiveProgram): Promise<readonly ReactiveCycleSite[]> => {
  const nodes = program.callbacks.filter((site) => site.kind !== "derived").map((site) => accessFor(program, site))
  const edges = influences(nodes)
  const outcomeByComponent = new Map<string, CycleDecision>()
  return await mapAsync(nodes, async (node, i) => {
    const ancestors = ancestorsOf(edges, i)
    const component = [...ancestors].filter((id) => id === i || reaches(edges, i, id)).sort((a, b) => a - b)
    const participates = reaches(edges, i, i)
    const unresolved = [...ancestors].flatMap((index) => [...nodes[index]!.access.incomplete, ...(nodes[index]!.sourceAccess?.incomplete ?? [])])
    let decision: CycleDecision
    if (!participates && unresolved.length === 0)
      decision = result("proved", "model-checked", "The lowered callback dependency graph is acyclic at this callback for all modeled values.")
    else {
      const involved = participates ? [...ancestors].sort((a, b) => a - b) : [i]
      const key = involved.join(",")
      const prior = outcomeByComponent.get(key)
      decision =
        prior ??
        (await analyzeComponent(
          program,
          involved.map((index) => nodes[index]!)
        ))
      if (prior === undefined) outcomeByComponent.set(key, decision)
      // Running only the setup value cannot justify paths from later inputs.
      if (decision.status === "proved" && unresolved.length && node.site.kind === "watch")
        decision = result("unknown", "unverified", "A later watcher input can reach unmodeled behavior: " + unresolved[0])
    }
    const subjectId = [...node.access.writes].find((id) => tracked(node).has(id)) ?? [...node.access.writes][0] ?? [...tracked(node)][0]
    const subject = subjectId !== undefined ? (program.cells.get(subjectId)?.subject ?? node.site.nodeName) : node.site.nodeName
    const fixedPoint: SingleCallbackFixedPoint | undefined =
      decision.status === "unknown" &&
      node.site.kind === "effect" &&
      participates &&
      ancestors.size === 1 &&
      node.site.fn.params.length === 0 &&
      !node.access.hasAwait &&
      !node.access.heapMutation &&
      nodes.every((other) => other === node || !intersection(other.access.writes, node.access.reads))
        ? { callback: node.site, program, observable: tracked(node) }
        : undefined
    return { callback: node.site, subject, componentSize: component.length, decision, ...(fixedPoint !== undefined ? { fixedPoint } : {}) }
  })
}

const decisions = new WeakMap<object, CycleDecision>()
const fixedPoints = new WeakMap<object, SingleCallbackFixedPoint>()
export const setReactiveCycleDecision = (obligation: object, decision: CycleDecision, fixedPoint?: SingleCallbackFixedPoint): void => {
  decisions.set(obligation, decision)
  if (fixedPoint !== undefined) fixedPoints.set(obligation, fixedPoint)
}
export const getReactiveCycleDecision = (obligation: object): CycleDecision | undefined => decisions.get(obligation)

export const getReactiveFixedPoint = (obligation: object): SingleCallbackFixedPoint | undefined => fixedPoints.get(obligation)
