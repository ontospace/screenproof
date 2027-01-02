import { forEachChildAsync } from "../../lang/ts/async"
import type { Node } from "../../lang/ts"
import { ReactProvider, type ReactEffectScenario, type ReactInput } from "./effect-environment"
import { externalInputs, type Shape, type RequestSpace, type Registration } from "./effect-inputs"
import { runEffectScenario, type EffectScenarioResult } from "./effect-scenario"
import type { DecisionOptions } from "./fp"
import type { Runtime } from "./model"
import { importInfo, REACT_FAMILY } from "./bindings"

// This selects work only. An alias, registration or conditional write can
// never itself conclude that a component schedules a follow-up render.
export const needsSamples = async (rt: Runtime): Promise<boolean> => {
  const { ts, checker } = rt.program
  const body = rt.component.fn.body
  if (!body || !ts.isBlock(body)) return false
  const pairs = new Map<unknown, unknown>()
  const effects: import("../../lang/ts").CallExpression[] = []
  for (const statement of body.statements) {
    const declarations = ts.isVariableStatement(statement) ? statement.declarationList.declarations : []
    for (const declaration of declarations) {
      if (!declaration.initializer || !ts.isCallExpression(declaration.initializer) || !ts.isArrayBindingPattern(declaration.name)) continue
      const [slot, dispatch] = declaration.name.elements
      if (!slot || !dispatch || !ts.isBindingElement(slot) || !ts.isBindingElement(dispatch)) continue
      const state = await checker.getSymbolAtLocation(slot.name!)
      const setter = await checker.getSymbolAtLocation(dispatch.name!)
      if (state && setter) pairs.set(setter, state)
    }
    if (ts.isExpressionStatement(statement) && ts.isCallExpression(statement.expression)) effects.push(statement.expression)
  }
  if (!pairs.size) return false
  const symbols = async (node: Node) => {
    const out = new Set<unknown>()
    const visit = async (n: Node): Promise<void> => {
      if (ts.isIdentifier(n)) out.add(await checker.getSymbolAtLocation(n))
      await forEachChildAsync(n, visit)
    }
    await visit(node)
    return out
  }
  for (const effect of effects) {
    const expression = effect.expression
    const callee = ts.isPropertyAccessExpression(expression) ? expression.expression : expression
    const declaration = (await checker.getSymbolAtLocation(callee))?.declarations?.[0]
    const imported = declaration && importInfo(rt, declaration)
    if (!imported || !REACT_FAMILY.has(imported.from)) continue
    const name = ts.isPropertyAccessExpression(expression) ? expression.name.text : imported.name
    if (!["useEffect", "useLayoutEffect", "useInsertionEffect"].includes(name)) continue
    const [action, deps] = effect.arguments
    if (!action) continue
    const captures = await symbols(action)
    const watched = deps && (await symbols(deps))
    for (const [setter, slot] of pairs) if (captures.has(setter) && (!watched || watched.has(slot))) return true
  }
  return false
}

interface Seed {
  readonly label?: string
  readonly flip?: Shape
  readonly registration?: Registration
  readonly event?: ReactEffectScenario["event"]
}
const materialize = (space: RequestSpace, component: string, seed: Seed): ReactEffectScenario => {
  const cache = new Map<Shape, ReactInput>()
  const seen = new Set<Shape>()
  const { registration } = seed
  const build = (s: Shape): ReactInput => {
    if (cache.has(s)) return cache.get(s)
    if (seen.has(s)) return undefined
    seen.add(s)
    const out = make(s)
    cache.set(s, out)
    return out
  }
  const make = (s: Shape): ReactInput => {
    if (s.result) {
      const value = build(s.result)
      if (registration?.capture === s) return new ReactProvider(value, { capture: { channel: "request", argument: 0, property: registration.property } })
      if (registration?.receiver.fields.get("mutate") === s) return new ReactProvider(value, { deliver: { channel: "request", args: [build(registration.argument)] } })
      if (s.helper && (space.tests.has(s.result) || s.result.fields.size || s.result.choices.size || s.result.tuple)) return new ReactProvider(value, { constantArguments: true })
      return new ReactProvider(value)
    }
    if (s.tuple) {
      const indices = [...s.fields.keys()].map(Number).filter((k) => Number.isSafeInteger(k) && k >= 0 && k < 32)
      return Array.from({ length: 1 + Math.max(0, ...indices) }, (_, i) => {
        const member = s.fields.get(String(i))
        return member ? build(member) : undefined
      })
    }
    if (s.fields.size || s.type === "object" || s.spread || s === space.props) return Object.fromEntries([...s.fields].map(([k, v]) => [k, build(v)]))
    if (s.domain) return seed.label !== undefined && s.domain.has(seed.label) ? seed.label : s.domain.values().next().value
    if (seed.label !== undefined && s.choices.has(seed.label) && (!s.type || s.type === "string" || s.type === "unknown")) return seed.label
    if (s.type === "string") return "a"
    if (s.type === "number") return 1
    if (s.type === "function") return new ReactProvider()
    if (space.tests.has(s) || s.type === "boolean") {
      const on = (s.active === true) !== (seed.flip === s)
      return on || s.type === "boolean" ? on : undefined
    }
    return undefined
  }
  const props = build(space.props)
  const imports = [...space.imports.values()].map(({ from, name, cell }) => ({ from, name, value: build(cell) }))
  const event = seed.event
  const conditions = [
    "stable external inputs",
    ...(seed.label === undefined ? [] : ["selected value " + JSON.stringify(seed.label)]),
    ...(seed.flip ? [seed.flip.label + "=" + String(build(seed.flip))] : []),
    ...(event ? [event.element + "." + event.prop + " followed by " + registration?.property] : []),
  ]
  return { name: conditions.join(", "), component, props, imports, ...(event ? { event } : {}) }
}

const seeds = function* (space: RequestSpace): Generator<Seed> {
  const seen = new Set<Shape>()
  const labels = new Set<string>()
  const visit = (s: Shape): void => {
    if (seen.has(s)) return
    seen.add(s)
    for (const value of s.choices) if (!s.domain || s.domain.has(value)) labels.add(value)
    if (s.result) visit(s.result)
    for (const child of s.fields.values()) visit(child)
  }
  visit(space.props)
  for (const entry of space.imports.values()) visit(entry.cell)
  for (const reg of space.registrations) visit(reg.argument)
  const toggles = [...space.tests].filter((s) => seen.has(s) && !s.fields.size && !s.result && !s.choices.size)
  yield {}
  for (const label of labels) yield { label }
  for (const registration of space.registrations)
    for (const event of space.events) {
      for (const label of labels) yield { registration, event, label }
      yield { registration, event }
    }
  for (const flip of toggles) {
    for (const registration of space.registrations)
      for (const event of space.events) {
        for (const label of labels) yield { registration, event, label, flip }
        yield { registration, event, flip }
      }
    for (const label of labels) yield { flip, label }
    yield { flip }
  }
}

/** A bounded search for witnesses only. No unobserved path or input is certified. */
export const searchEffectWitness = async (rt: Runtime, options: DecisionOptions): Promise<{ scenario: ReactEffectScenario; report: EffectScenarioResult } | undefined> => {
  if (rt.options.enabledRuleIds && !rt.options.enabledRuleIds.has("react/effect-termination")) return
  if (rt.options.hookSummaries || rt.options.signal?.aborted || !(await needsSamples(rt))) return
  const space = await externalInputs(rt)
  if (!space.imports.size) return
  const work = rt.work ?? { remaining: rt.options.maxStateCells ?? 1_000_000, signal: rt.options.signal }
  const executor = { ...rt, work }
  let remaining = 48
  for (const seed of seeds(space)) {
    if (work.signal?.aborted || work.remaining <= 0 || remaining-- <= 0) return
    const scenario = materialize(space, rt.component.name, seed)
    const report = await runEffectScenario(executor, scenario, options)
    if (report.termination.status === "fail") return { scenario, report }
  }
}

/** Include the actual external choices in text, JSON and SARIF output.
 * Generated providers return the same identity on every invocation. */
export const describeScenario = (scenario: ReactEffectScenario): string =>
  "Stable provider assumptions " +
  JSON.stringify(scenario, (_key, value: unknown) => {
    if (value instanceof ReactProvider) return { $returns: value.result, ...value.actions }
    if (value === undefined) return { $undefined: true }
    return value
  })
