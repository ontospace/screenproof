import { everyAsync, forEachChildAsync } from "../../lang/ts/async"
import type { TsNode } from "../ast-utils"
import type { RecGroup } from "./float-program"
import { cloneFlow, type FloatModel, type Flow, type FlowState, type Fn, type RecursiveEdge, type Value } from "./float-model"
import { all, constOf } from "./float-terms"
import type { ClassScope } from "./float-class-scope"

type Invoke = (fn: Fn, args: readonly Value[], s: FlowState, parent?: undefined, secondary?: boolean, receiver?: Value, packed?: boolean, scope?: ClassScope) => Promise<Flow[]>

/** Exhaustion of calls only establishes termination for a closed, local
 * function. A reference used as a value may be invoked by another caller. */
const closedCalls = async (m: FloatModel, fn: Fn): Promise<boolean> => {
  const { ts } = m
  const id = ts.isArrowFunction(fn) || ts.isFunctionExpression(fn) ? (ts.isVariableDeclaration(fn.parent) ? fn.parent.name : undefined) : fn.name
  if (!id || !ts.isIdentifier(id)) return false
  const symbol = await m.prog.symbolOf(id)
  if (!symbol) return false
  let owner: TsNode | undefined = fn.parent
  while (owner && !ts.isFunctionLike(owner)) owner = owner.parent
  if (!owner) return false
  let closed = true
  const visit = async (n: TsNode): Promise<void> => {
    if (!closed) return
    if (n !== id && ts.isIdentifier(n) && (await m.prog.symbolOf(n)) === symbol && (!ts.isCallExpression(n.parent) || n.parent.expression !== n || !m.reachedCalls.has(n.parent)))
      closed = false
    await forEachChildAsync(n, visit)
  }
  await visit(owner)
  return closed
}

export type RecursiveContext = { state: FlowState; receiver?: Value; scope?: ClassScope }
export const unfoldCalls = async (
  m: FloatModel,
  groups: readonly RecGroup[],
  contexts: Map<Fn, RecursiveContext[]>,
  invoke: Invoke,
  roots: (m: FloatModel, fn: Fn, s: FlowState) => { state: FlowState; args: Value[] }[] | Promise<{ state: FlowState; args: Value[] }[]>
): Promise<void> => {
  const seeds = m.recursion.slice()
  for (const group of groups) {
    if (m.opts.signal?.aborted) return
    const entries = seeds.filter((e) => group.functions.includes(e.from) && group.functions.includes(e.to))
    if (!entries.length) continue
    m.steps = m.loopCount = 0
    let exhaustive = await everyAsync(group.functions, async (f) => !m.roots.has(f) && (await closedCalls(m, f)))
    const work = entries.map((edge) => ({ edge, depth: 0 }))
    const expanded = new Set<RecursiveEdge>()
    for (let i = 0; i < work.length; i++) {
      const { edge, depth } = work[i]!
      const state = edge.state
      if (m.inlinedEdges.has(edge)) {
        expanded.add(edge)
        continue
      }
      if (constOf(all(state.facts)) === false) {
        expanded.add(edge)
        continue
      }
      const hasObject = edge.args.some((a) => a.kind === "ref")
      const constant = edge.args.every(
        (a) => a.kind === "nil" || ((a.kind === "number" || a.kind === "bool") && constOf(a.scalar) !== undefined) || (a.kind === "string" && a.text !== undefined)
      )
      // A prefix opens additional concrete witnesses. The induction check
      // below remains mandatory unless the entire local call tree ends.
      const limit = constant ? 24 : hasObject ? 2 : exhaustive ? 3 : 0
      if (depth >= limit || i >= 64 || state.gaps.size > 0 || !state.concrete || edge.changedCapture || state.effects !== edge.entry.effects || m.opts.signal?.aborted) {
        exhaustive = false
        continue
      }
      const n = m.recursion.length
      const next = cloneFlow(state)
      // Restore lexical cells. A parameter or local from this invocation
      // cannot become a capture of the next invocation.
      next.cells.clear()
      for (const [key, v] of edge.captured) next.cells.set(key, v)
      const endings = await invoke(edge.to, edge.args, next, undefined, true, edge.receiver, false, edge.scope)
      if (!endings.length || endings.some((f) => f.state.gaps.size > 0)) exhaustive = false
      for (const child of m.recursion.slice(n)) {
        if (!group.functions.includes(child.from)) continue
        child.previous = edge
        work.push({ edge: child, depth: depth + 1 })
      }
      expanded.add(edge)
    }
    if (exhaustive && entries.every((e) => expanded.has(e))) {
      for (const fn of group.functions) m.closedRecursion.add(fn)
      continue
    }
    // A decreasing first call says nothing about the rest of a recursion.
    // Instantiate a fresh induction head for each lexical environment.
    for (const fn of group.functions) {
      if (m.roots.has(fn)) continue
      const inputs = contexts.get(fn)
      if (!inputs?.length) continue
      let complete = true
      for (const { state, receiver, scope } of inputs) {
        const start = cloneFlow(state)
        start.concrete = false
        for (const root of await roots(m, fn, start)) {
          const endings = await invoke(fn, root.args, root.state, undefined, true, receiver, false, scope)
          if (!endings.length || endings.some((f) => f.state.gaps.size > 0)) complete = false
        }
      }
      if (complete) m.roots.add(fn)
    }
  }
}
