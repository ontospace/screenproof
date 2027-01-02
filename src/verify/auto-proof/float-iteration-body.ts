// A synchronous, lexically nested array lambda can be lowered as the body
// of the iterator itself. Only the built-in transfer can request this after
// checking the live receiver, current slot, callback value and projection.
import type { CallExpression } from "../../lang/ts"
import { someAsync } from "../../lang/ts/async"
import { unwrapExpr } from "../ast-utils"
import { classInputNeedsHistory } from "./float-class-entries"
import { activationCells } from "./float-exports"
import { runFunctionBody } from "./float-function-body"
import type { Callable } from "./float-functions"
import { joinPaths } from "./float-join"
import { cloneFlow, lengthsOf, THIS_CELL, UNDEF, type ExprFlow, type Flow, type FlowState, type Fn, type Frame, type Value } from "./float-model"
import type { StatementHost } from "./float-stmt"
import { compress } from "./float-summary"

// Do not reuse the last visit's cells for closures that outlive an
// iteration. Checking only the return misses writes through a shared alias.
const escaped = (host: StatementHost, outer: Fn, before: FlowState, exit: Flow): boolean => {
  const { model: m } = host
  if (!m.callbacks.has(outer)) return false
  const nested = (fn: Fn) => {
    for (let parent = m.enclosing.get(fn); parent; parent = m.enclosing.get(parent)) if (parent === outer) return true
    return false
  }
  const stores = (item: Value | undefined) => item?.kind === "fn" && nested(item.fn)
  const { state: s } = exit
  if (stores(exit.value) || [...s.escapedFns].some(nested)) return true
  const cells = s.cells.changesFrom(before.cells)
  if (cells ? [...cells].some((key) => stores(s.cells.get(key))) : [...s.cells].some(([, v]) => stores(v))) return true
  const changed = s.heap.changesFrom(before.heap)
  for (const id of changed ?? [...s.heap].map(([id]) => id)) {
    const o = s.heap.get(id)
    if (!o) continue
    for (const item of o.fields.values()) if (stores(item)) return true
    for (const item of o.entries.values()) if (stores(item.key) || stores(item.value)) return true
    if (o.indexes.some((item) => stores(item.datum)) || o.computed?.some((item) => stores(item.key) || stores(item.item))) return true
    if (o.getters && [...o.getters.values()].some(nested)) return true
  }
  return false
}
const localCells = new WeakMap<StatementHost, WeakMap<Fn, ReadonlySet<string>>>()

export const lowerIterationBody = async (
  host: StatementHost,
  callback: Callable,
  site: CallExpression,
  args: readonly Value[],
  state: FlowState,
  parent: Frame,
  enter: () => void
): Promise<ExprFlow[] | undefined> => {
  const { model: m } = host
  const { ts } = m
  const { fn, binding } = callback
  const first = site.arguments[0]
  if (
    !m.replayingInput ||
    !m.replayStarted ||
    !ts.isArrowFunction(fn) ||
    !first ||
    unwrapExpr(ts, first) !== fn ||
    !binding ||
    binding.head.length ||
    m.enclosing.get(fn) !== parent.fn ||
    parent.stack.includes(fn) ||
    ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async
  )
    return
  if (!m.canStep(state)) return [{ state, value: m.unknown("iteration body unavailable") }]
  enter()
  m.reachedCalls.add(site)
  const cache = localCells.get(host) ?? new WeakMap<Fn, ReadonlySet<string>>()
  const locals = cache.get(fn) ?? (await activationCells(m, fn))
  cache.set(fn, locals)
  localCells.set(host, cache)
  const input = cloneFlow(state)
  for (const key of locals) input.cells.delete(key)
  if (await someAsync(args, async (item) => await classInputNeedsHistory(m, input, item))) input.concrete = false
  input.cells.set(THIS_CELL, binding.receiver)
  // Parameter cells and return scope are local. The body is part of its
  // owner for interprocedural calls. Keep the full recursion stack.
  const frame: Frame = {
    entry: state,
    fn,
    params: args,
    lengths: args.map((a) => lengthsOf(a, input)),
    stack: [...parent.stack, fn],
    depth: parent.depth,
    secondary: true,
    captured: input.cells.fork(),
    receiver: binding.receiver,
    scope: callback.scope,
    ...(m.compareInput ? { invocation: site } : {}),
  }
  const exits = compress(m, joinPaths(await runFunctionBody(host, input, frame, false)))
  return exits.map((exit) => {
    for (const key of [THIS_CELL, ...locals]) {
      const prior = state.cells.get(key)
      if (prior) exit.state.cells.set(key, prior)
      else exit.state.cells.delete(key)
    }
    if (escaped(host, fn, state, exit)) {
      exit.state.gaps.add("closure escapes its array iteration activation")
      exit.state.concrete = false
    }
    return { state: exit.state, value: exit.value ?? UNDEF, ...(exit.completion === "throw" ? { thrown: true as const } : {}) }
  })
}
