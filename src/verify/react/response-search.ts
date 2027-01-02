// Candidate generation only. A service bound to the real source cannot be
// replaced. Observe actual calls on a mounted path, then start from scratch
// with a finite response table and replay both continuations.
import { forEachChildAsync } from "../../lang/ts/async"
import type { Node } from "../../lang/ts"
import { ReactProvider, type ReactInput, type ReactDelivery } from "./effect-environment"
import { externalInputs, type Shape, type RequestSpace } from "./effect-inputs"
import { type Value, type RunState, type Runtime, ReactExplorationLimit } from "./model"
import { runResponseScenario, type ReactResponseScenario } from "./response-scenario"
import { concrete } from "./values"

type Key = string | number | boolean
type Responses = NonNullable<ReactDelivery["responses"]>
type EventInput = RequestSpace["events"][number]
interface Capture {
  readonly result: Shape
  readonly calls: Map<string, { argument: number; path: string[]; values: Set<Key> }>
}

// These bounds constrain seed generation only. Exhaustion never certifies safety.
const MAX_SEEDS = 12
const MAX_FIELDS = 128
const MAX_DEPTH = 5

const observe = (capture: Capture, s: RunState, args: readonly Value[]) => {
  const children = new Map<string, [string, Value][]>()
  for (const [encoded, item] of s.heap) {
    const [object, k] = JSON.parse(encoded) as [string, string]
    const list = children.get(object) ?? []
    list.push([k, item])
    children.set(object, list)
  }
  let fields = 0
  const visit = (arg: Value, argument: number, path: string[]) => {
    if (++fields > MAX_FIELDS || path.length > MAX_DEPTH) return
    const value = concrete(arg)
    if (value.kind === "heap") {
      for (const [k, item] of children.get(value.id) ?? []) visit(item, argument, [...path, k])
      return
    }
    if (value.kind !== "literal") return
    const key = value.value
    if (typeof key !== "string" && typeof key !== "boolean" && !(typeof key === "number" && Number.isFinite(key))) return
    const location = JSON.stringify([argument, path])
    const call = capture.calls.get(location) ?? { argument, path, values: new Set<Key>() }
    call.values.add(key)
    capture.calls.set(location, call)
  }
  args.forEach((value, index) => visit(value, index, []))
}

const plain = (s: Shape, index: number, output: boolean): ReactInput => {
  if (s.domain?.size) return [...s.domain][index % s.domain.size]
  if (s.prefix) return s.prefix + (index ? "second" : "first")
  if (s.choices.size && s.type !== "boolean" && s.type !== "number") return [...s.choices][index] ?? (index ? "second" : "first")
  if (s.type === "number") return index + 1
  if (s.type === "boolean") return output ? index === 0 : index !== 0
  if (s.type === "function") return new ReactProvider()
  return index ? "second" : "first"
}

const materialize = (space: RequestSpace, component: string, event: EventInput | undefined, change: Shape | undefined, tables = new Map<Shape, Responses>()) => {
  const observed = new Map<ReactProvider, Capture>()
  const cache = new Map<Shape, ReactInput>()
  const building = new Set<Shape>()
  const value = (s: Shape, index = 0, output = false): ReactInput => {
    if (building.has(s)) return undefined
    const stable = !output && (!index || !s.prop || (s !== change && !s.fields.size))
    if (stable && cache.has(s)) return cache.get(s)
    building.add(s)
    const result = build(s, index, output)
    building.delete(s)
    if (stable) cache.set(s, result)
    return result
  }
  const build = (s: Shape, index: number, output: boolean): ReactInput => {
    const child = (v: Shape) => value(v, index, output)
    if (s.result) {
      if (s.result.request) {
        const responses = tables.get(s.result)
        // During replay a second unresolved service must not silently
        // turn into a synchronous value. A missing case stops this path.
        const provider = new ReactProvider(undefined, { responses: responses ?? { argument: 0, cases: [] } })
        observed.set(provider, { result: s.result, calls: new Map() })
        return provider
      }
      if (s.instantiate) {
        const body = child(s.result)
        if (body === null || typeof body !== "object") throw new ReactExplorationLimit("No service instance shape was available.")
        return new ReactProvider(body, { construct: true })
      }
      if (s.projected && !s.result.fields.size && !s.result.tuple && !s.result.list) return new ReactProvider(undefined, { returnArgument: 0 })
      return new ReactProvider(child(s.result))
    }
    if (s.prefix) return plain(s, index, output)
    if (s.tuple || s.list) {
      const indices = [...s.fields.keys()].map(Number).filter((k) => Number.isSafeInteger(k) && k >= 0 && k < 32)
      if (s.item && !indices.length && s.fields.has("map")) return [child(s.item)]
      return Array.from({ length: Math.max(-1, ...indices) + 1 }, (_, i) => {
        const member = s.fields.get(String(i))
        return member ? child(member) : undefined
      })
    }
    const properties = [...s.fields].filter(([k]) => !(s.request && ["then", "catch", "finally"].includes(k)))
    if (properties.length || s === space.props || s.spread || (s.type === "object" && !s.request)) return Object.fromEntries(properties.map(([k, v]) => [k, child(v)]))
    if (output && space.tests.has(s) && s.type !== "string" && s.type !== "number" && !s.choices.size && !s.domain && !s.request) return index === 0
    if (!output && !s.prop && !s.request && (space.tests.has(s) || s.type === "boolean")) return s.active === true
    return plain(s, index, output)
  }
  const props = value(space.props)
  const imports = [...space.imports.values()].map(({ from, name, cell }) => ({ from, name, value: value(cell) }))
  const base = { component, props, imports, name: "independent external requests, with the newer response first" }
  const scenario: ReactResponseScenario = event
    ? { ...base, event: { element: event.element, prop: event.prop, ...(event.input ? { args: [value(event.input, 1)] } : {}) } }
    : { ...base, nextProps: value(space.props, 1) }
  return { scenario, observed, answer: (result: Shape, i: number) => value(result, i, true) }
}

const changes = function* (space: RequestSpace): Generator<{ event?: EventInput; change?: Shape }> {
  for (const event of space.events) if (event.input) yield { event }
  const queue = [space.props]
  const visited = new Set<Shape>()
  while (queue.length) {
    const s = queue.shift()!
    if (visited.has(s) || s.result || s.type === "function") continue
    visited.add(s)
    if (s !== space.props && (!s.fields.size || s.prefix)) yield { change: s }
    else queue.push(...s.fields.values())
  }
  for (const event of space.events) if (!event.input) yield { event }
}

const candidate = async (rt: Runtime) => {
  const { ts } = rt.program
  let hasRequest = false
  const visit = async (n: Node): Promise<void> => {
    if (hasRequest || ts.isTypeNode(n)) return
    if (ts.isAwaitExpression(n) || (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "then")) hasRequest = true
    else await forEachChildAsync(n, visit)
  }
  if (rt.component.fn.body) await visit(rt.component.fn.body)
  return hasRequest
}

export const searchResponseWitness = async (rt: Runtime) => {
  if (rt.options.enabledRuleIds && !rt.options.enabledRuleIds.has("react/async-unmount-race")) return
  if (rt.options.hookSummaries || rt.options.signal?.aborted || !(await candidate(rt))) return
  const work = rt.work ?? { remaining: rt.options.maxStateCells ?? 1_000_000, signal: rt.options.signal }
  if (work.remaining <= 0) return
  const executor = { ...rt, work }
  const space = await externalInputs(rt, true)
  let seeds = 0
  for (const seed of changes(space)) {
    if (work.signal?.aborted || work.remaining <= 0 || ++seeds > MAX_SEEDS) return
    try {
      const make = (tables?: Map<Shape, Responses>) => materialize(space, rt.component.name, seed.event, seed.change, tables)
      const probe = make()
      if (!probe.observed.size) return
      await runResponseScenario(executor, probe.scenario, (provider, state, args) => {
        const capture = probe.observed.get(provider)
        if (!capture) return false
        observe(capture, state, args)
        return true
      })
      const tables = new Map<Shape, Responses>()
      for (const { result, calls } of probe.observed.values()) {
        const selected = [...calls.values()].find((c) => c.values.size === 2)
        if (!selected) continue
        const { argument, path, values } = selected
        tables.set(result, { argument, path, cases: [...values].map((key, i) => ({ key, value: probe.answer(result, i) })) })
      }
      if (!tables.size) continue
      const { scenario } = make(tables)
      const report = await runResponseScenario(executor, scenario)
      if (report.status === "violation") return { scenario, report }
    } catch (error) {
      if (!(error instanceof ReactExplorationLimit)) throw error
    }
  }
}
