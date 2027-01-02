import { forEachChildAsync } from "../../lang/ts/async"
import { parameters } from "./float-functions"
// Solve a cycle over call-frame inputs. Each segment is a path in the
// lowered function. The successor's parameters must equal the evaluated
// arguments (including null tags, NaN and signed zero) at its predecessor.
import type { TsNode } from "../ast-utils"
import { sameRecordStore } from "./float-heap"
import { factsOf } from "./float-loop"
import { equalValues, nullish, type FloatModel, type Fn, type RecursiveEdge, type Value } from "./float-model"
import { decideFloat, witnessText, type FpDecision } from "./float-solver"
import { all, constOf, not, term, type Term } from "./float-terms"
import { sameStore } from "./float-join"

export interface CallCycle {
  readonly members: ReadonlySet<Fn>
  readonly decision: FpDecision
  readonly trace: string
}

const name = (fn: Fn) => fn.name?.getText() ?? ("name" in fn.parent ? (fn.parent.name as import("../../lang/ts").Node | undefined)?.getText() : undefined) ?? "callback"

const agree = (source: Value, target: Value, from: RecursiveEdge, sharedHeap: boolean, stableFrame: boolean): Term | undefined => {
  if (source.kind === "ref" || target.kind === "ref") {
    // Reference equality is meaningful only within one execution. The
    // entire traversed heap stays intact across this recursive edge.
    if (!sharedHeap || source.kind !== "ref" || target.kind !== "ref" || source.id !== target.id) return
    const obj = from.state.heap.get(source.id)
    if (!obj || obj.epoch !== 0 || (!obj.input && !(stableFrame && obj.kind === "record" && !obj.external && !obj.getters && !obj.classObject))) return
    return all([not(nullish(source)), not(nullish(target))])
  }
  if (source.kind === "opaque" || target.kind === "opaque" || source.kind === "fn" || target.kind === "fn") return
  return equalValues(source, target, "same")
}

const lengthOnly = async (m: FloatModel, fn: Fn, i: number): Promise<boolean> => {
  const { ts } = m
  const p = parameters(ts, fn)[i]
  if (p === undefined || !ts.isIdentifier(p.name)) return false
  const id = await m.prog.symbolId(p.name)
  let only = true
  const scan = async (n: TsNode): Promise<void> => {
    if (!only || ts.isFunctionLike(n)) return
    if (ts.isIdentifier(n) && (await m.prog.symbolId(n)) === id) {
      const expr = n.parent
      if (
        !ts.isPropertyAccessExpression(expr) ||
        expr.expression !== n ||
        (expr.name.text !== "length" && (expr.name.text !== "slice" || !ts.isCallExpression(expr.parent) || expr.parent.expression !== expr))
      )
        only = false
    }
    await forEachChildAsync(n, scan)
  }
  if (fn.body === undefined) return false
  await scan(fn.body)
  return only
}

// A recursive invocation cannot observe a previous activation's private
// allocation when all roots and all pre-existing stores are unchanged
// and only primitive arguments cross the edge. Keep tracked writes to
// every pre-existing object and decline any escape or receiver transfer.
const privateFrameWrites = (model: FloatModel, edges: readonly RecursiveEdge[], stableRecords = false): boolean => {
  const first = edges[0]
  if (edges.length !== 1 || !first || first.to !== first.from || first.receiver || first.sourceReceiver || first.scope || first.sourceScope) return false
  const { entry, state } = first
  if (
    entry.jobs !== state.jobs ||
    entry.escapedFns !== state.escapedFns ||
    entry.escapedRefs !== state.escapedRefs ||
    first.args.some((a) => a.kind !== "number" && a.kind !== "bool" && a.kind !== "string" && a.kind !== "nil" && !(stableRecords && a.kind === "ref" && entry.heap.has(a.id)))
  )
    return false
  for (const [id, before] of entry.cells) {
    const after = state.cells.get(id)
    if (before === after) continue
    // Function entry installs a fresh Value wrapper around the same
    // declaration. A closure allocation, receiver or capture must match.
    if (
      before.kind !== "fn" ||
      after?.kind !== "fn" ||
      (before.fn !== first.from && !(model.ts.isFunctionDeclaration(before.fn) && model.ts.isSourceFile(before.fn.parent))) ||
      after.fn !== before.fn ||
      before.binding !== after.binding ||
      before.scope !== after.scope ||
      before.allocation !== after.allocation ||
      before.nil !== after.nil ||
      before.undef !== after.undef
    )
      return false
  }
  for (const [id, o] of entry.heap) {
    const after = state.heap.get(id)
    if (!after || !sameStore(o, after)) return false
  }
  for (const { id } of state.edits.slice(entry.edits.length)) {
    const record = state.heap.get(id)
    if (entry.heap.has(id) || state.escapedRefs.has(id) || !record || record.kind !== "record" || record.external || record.classObject) return false
  }
  return true
}

// Match evalTerm after non-input symbols have been removed. A possible
// witness has to make each guard true with those symbols absent. A
// decisive short circuit can recover a definite value from one side.
const replayCandidate = (terms: readonly Term[]) => {
  const memo = [new Map<Term, boolean>(), new Map<Term, boolean>()] as const
  const possible = (t: Term, want: boolean): boolean => {
    if (t.kind === "literal") return typeof t.value === "number" || t.value === want
    if (t.kind === "symbol") return t.input
    const cache = memo[want ? 1 : 0],
      prior = cache.get(t)
    if (prior !== undefined) return prior
    const [a, b, c] = t.args
    let result: boolean
    if (t.op === "not") result = possible(a!, !want)
    else if (t.op === "or" || t.op === "and") {
      const strict = (t.op === "and") === want
      result = strict ? t.args.every((x) => possible(x, want)) : t.args.some((x) => possible(x, want))
    } else if (t.op === "chooseBool" || t.op === "chooseNum") result = (possible(a!, true) && possible(b!, want)) || (possible(a!, false) && possible(c!, want))
    else result = t.args.every((x) => possible(x, true) || possible(x, false))
    cache.set(t, result)
    return result
  }
  return terms.every((t) => possible(t, true))
}

const solveCycle = async (model: FloatModel, edges: readonly RecursiveEdge[]): Promise<CallCycle | undefined> => {
  const joins: Term[] = []
  const sharedHeap = edges.every((e, i) => i === 0 || e.previous === edges[i - 1])
  if (edges.some((e) => e.entry.edits.length !== e.state.edits.length) && !privateFrameWrites(model, edges)) {
    if (!sharedHeap) return
    const same = sameRecordStore(edges[0]!.entry, edges.at(-1)!.state)
    if (same === undefined) return
    joins.push(same)
  }
  // A caller can pass a record containing the active function itself.
  // A module-level declaration has a single closure identity. Require
  // the exact same typed arguments, lexical cells and heap at re-entry.
  const first = edges[0]
  const stableFrame =
    first !== undefined &&
    model.ts.isFunctionDeclaration(first.from) &&
    model.ts.isSourceFile(first.from.parent) &&
    first.args.some((a) => a.kind === "ref") &&
    privateFrameWrites(model, edges, true)
  const captures = new Map<string, Value>()
  for (const edge of edges) {
    for (const [symbol, v] of edge.captured) {
      const first = captures.get(symbol)
      if (first === undefined) captures.set(symbol, v)
      else if (first !== v) {
        if (v.kind === "ref" || first.kind === "ref" || v.kind === "opaque" || first.kind === "opaque") return
        const consistent = equalValues(first, v, "same")
        if (!consistent) return
        joins.push(consistent)
      }
    }
  }
  for (const [i, edge] of edges.entries()) {
    const next = edges[(i + 1) % edges.length]!
    if (edge.to !== next.from || edge.args.length !== next.before.length || edge.to.parameters.length !== edge.args.length) return
    if (edge.scope || next.sourceScope) {
      if (edge.scope !== next.sourceScope) return
      if (edge.receiver || next.sourceReceiver) {
        if (!edge.receiver || !next.sourceReceiver) return
        const receiver = equalValues(edge.receiver, next.sourceReceiver, "same")
        if (!receiver) return
        joins.push(receiver)
      }
    }
    for (const [j, arg] of edge.args.entries()) {
      const outLength = edge.afterLengths[j],
        inLength = next.beforeLengths[j]
      const before = next.before[j]!
      if (outLength !== undefined && inLength !== undefined && (await lengthOnly(model, next.from, j))) {
        joins.push(not(nullish(arg)), not(nullish(before)), term("same", outLength, inLength))
        continue
      }
      const match = agree(arg, before, edge, sharedHeap, stableFrame)
      if (!match) return
      joins.push(match)
    }
  }
  const goal = all(joins)
  const facts = edges.flatMap((e) => factsOf(e.state, undefined, [goal]))
  if (!replayCandidate([...facts, goal])) return
  const decision = await decideFloat(model.opts, "ts/non-termination", facts, goal)
  if (decision.status !== "sat") return
  const path = [...edges.map((e) => name(e.from)), name(edges[0]!.from)].join(" -> ")
  const literals = edges.flatMap((e) =>
    e.before.flatMap((v, i) => {
      const x = v.kind === "number" || v.kind === "bool" ? constOf(v.scalar) : undefined
      return x === undefined ? [] : [`${name(e.from)}.${e.from.parameters[i]?.name.getText() ?? i} = ${Object.is(x, -0) ? "-0" : String(x)}`]
    })
  )
  const bindings = [...new Set([witnessText(decision.witness), ...literals, ...edges.flatMap((e) => e.state.notes)].filter(Boolean))]
  return { members: new Set(edges.map((e) => e.from)), decision, trace: [path, ...bindings].join(", ") }
}

export const replayableEdge = (e: RecursiveEdge): boolean => {
  if (e.changedCapture || !e.state.concrete || e.state.effects !== e.entry.effects || e.state.gaps.size !== 0) return false
  if (e.sourceScope || e.scope) {
    // Receiver fields and collections can control the next invocation even
    // when its arguments are constant. Require a preserved class heap.
    for (const [id, before] of e.entry.heap) {
      if (before.archived) continue
      const after = e.state.heap.get(id)
      if (!after || !sameStore(before, after)) return false
    }
  }
  for (const o of e.state.heap.values()) if (o.input && o.written && o.kind !== "record") return false
  return true
}

/** Absence of a short cycle cannot prove termination. The caller still
 * has to prove a ranking across every feasible recursive edge. */
export const recurrentCalls = async (model: FloatModel, candidates: readonly RecursiveEdge[]): Promise<CallCycle[]> => {
  const bySource = Map.groupBy(
    candidates.filter((e) => !e.previous),
    (e) => e.from
  )
  const cycles: CallCycle[] = []
  const covered = new Set<Fn>()
  let remaining = 64
  for (const [start, first] of bySource) {
    if (covered.has(start)) continue
    const queue = first.map((e) => [e])
    for (let i = 0; i < queue.length && remaining > 0 && !model.opts.signal?.aborted; i++) {
      const path = queue[i]!
      const end = path[path.length - 1]!.to
      if (end === start) {
        remaining--
        const result = await solveCycle(model, path)
        if (!result) continue
        cycles.push(result)
        for (const fn of result.members) covered.add(fn)
        break
      }
      if (path.some((e) => e.from === end)) continue
      for (const next of bySource.get(end) ?? []) {
        if (queue.length >= 1024) break
        queue.push([...path, next])
      }
    }
  }
  // Paths reached by unfolding already share symbols and a single heap.
  // This also permits reference cycles longer than one call frame.
  const usable = new Set(candidates)
  for (const last of candidates) {
    if (!last.previous || covered.has(last.to) || !last.args.some((a) => a.kind === "ref")) continue
    let first = last.previous
    const path = [last]
    while (usable.has(first)) {
      path.unshift(first)
      if (first.from === last.to) {
        const cycle = await solveCycle(model, path)
        if (cycle) {
          cycles.push(cycle)
          for (const fn of cycle.members) covered.add(fn)
          break
        }
      }
      if (!first.previous) break
      first = first.previous
    }
  }
  for (const edge of candidates) {
    if (!edge.previous || edge.from !== edge.to || covered.has(edge.from)) continue
    const cycle = await solveCycle(model, [edge])
    if (cycle) {
      cycles.push(cycle)
      covered.add(edge.from)
    }
  }
  return cycles
}
