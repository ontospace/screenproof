// Entries a caller can reach through a factory result retain the precise
// lexical store of that return path. A second invocation sees the writes
// of the first. Check subsequent invocations from a widened capture store.
import { symbolCell, cloneFlow, num, bool, nullish, value, type FloatModel, type FlowState, type Flow, type Fn, type Value } from "./float-model"
import { constOf } from "./float-terms"
import { readCells } from "./float-loop-state"
import { classAt } from "./float-classes"
import { reachableFields } from "./float-class-exports"
import type { ClassScope } from "./float-class-scope"
type Entry = (fn: Fn, state: FlowState, receiver?: Value, head?: readonly Value[], scope?: ClassScope) => Flow[]
type VisitClass = (value: Value, state: FlowState, stack: readonly Fn[]) => void
type Output = { fn: Fn; receiver?: Value; head?: readonly Value[]; scope?: ClassScope }

const outputs = (m: FloatModel, path: Flow, expose: (v: Value) => void): Output[] => {
  const out: Output[] = []
  const seen = new Set<number>()
  const visit = (v: Value, receiver?: Value) => {
    if (constOf(nullish(v)) === true) return
    if (v.kind === "fn") out.push({ fn: v.fn, scope: v.scope, ...(v.binding ? { receiver: v.binding.receiver, head: v.binding.head } : receiver ? { receiver } : {}) })
    if (v.kind !== "ref" || seen.has(v.id)) return
    seen.add(v.id)
    const object = path.state.heap.get(v.id)
    if (!object || object.external) return
    if (classAt(path.state, v)) {
      expose(v)
      return
    }
    if (m.hasClasses) {
      for (const field of reachableFields(m, path.state, v)) visit(field.value, field.receiver)
    } else for (const item of object.fields.values()) visit(item, v)
  }
  if (path.completion === "return" && path.value) visit(path.value)
  return out
}

const widen = (m: FloatModel, first: FlowState, after: readonly Flow[], fn: Fn): FlowState | undefined => {
  if (!fn.body) return
  const s = cloneFlow(first)
  const changed = new Set<string>()
  const refs = new Set<number>()
  for (const key of readCells(m, fn.body)) {
    const v = first.cells.get(key)
    if (!v) continue
    if (v.kind === "ref") {
      const before = first.heap.get(v.id)
      if (
        after.some((e) => {
          const obj = e.state.heap.get(v.id)
          return obj?.epoch !== before?.epoch || obj?.written || e.state.edits.some((edit) => edit.id === v.id)
        })
      )
        refs.add(v.id)
    }
    if (after.some((e) => e.state.cells.get(key) !== v)) changed.add(key)
  }
  if (!changed.size && !refs.size) return
  for (const key of changed) {
    const v = first.cells.get(key)!
    const symbol = "captured " + key.split(":").at(-1) + " on a later call"
    const numeric = v.kind === "number" && after.every((e) => e.state.cells.get(key)?.kind === "number")
    const flag = v.kind === "bool" && after.every((e) => e.state.cells.get(key)?.kind === "bool")
    const fresh = numeric ? num(m.fresh(symbol, "Float64", false)) : flag ? bool(m.fresh(symbol, "Bool", false)) : m.unknown(symbol)
    s.cells.set(
      key,
      constOf(nullish(v)) === false && after.every((e) => constOf(nullish(e.state.cells.get(key) ?? v)) === false)
        ? fresh
        : value(fresh, m.fresh(symbol + " is null", "Bool", false), m.fresh(symbol + " is undefined", "Bool", false))
    )
  }
  if (refs.size)
    m.opaqueEffects(
      s,
      "a previous closure invocation",
      [...refs].map((id) => value({ kind: "ref", id })),
      false
    )
  s.concrete = false
  return s
}

export const visitReturns = (m: FloatModel, results: readonly Flow[], enter: Entry, stack: readonly Fn[], visitClass?: VisitClass): void => {
  for (const path of results) {
    for (const { fn, receiver, head, scope } of outputs(m, path, (v) => visitClass?.(v, path.state, stack))) {
      if (stack.includes(fn) || m.opts.signal?.aborted) continue
      if (!m.canStep(path.state) || stack.length >= 12) {
        path.state.gaps.add("returned callable depth exhausted")
        return
      }
      const entry = cloneFlow(path.state)
      const first = enter(fn, cloneFlow(entry), receiver, head, scope)
      visitReturns(m, first, enter, [...stack, fn], visitClass)
      const more = widen(m, entry, first, fn)
      if (!more) continue
      for (const next of first) {
        if (!m.canStep(next.state)) break
        if (next.completion === "next" || next.completion === "return") enter(fn, cloneFlow(next.state), receiver, head, scope)
      }
      enter(fn, more, receiver, head, scope)
    }
  }
}

export const constantCall = (fn: Fn, args: readonly Value[], concreteStore?: FlowState) => {
  if (args.some((v) => constOf(nullish(v)) === undefined)) return
  const values: string[] = []
  for (const v of args) {
    if (constOf(v.nil) === true) values.push("null")
    else if (constOf(v.undef) === true) values.push("undefined")
    // An identity can select a finite prefix to inline during replay.
    // Never use that identity as a claim that its heap stayed the same.
    else if (v.kind === "ref" && concreteStore?.concrete && concreteStore.heap.has(v.id) && !concreteStore.heap.get(v.id)?.external) values.push("ref#" + v.id)
    else if (v.kind === "string" && v.text !== undefined) values.push(JSON.stringify(v.text))
    else if ((v.kind === "number" || v.kind === "bool") && v.scalar.kind === "literal") values.push(Object.is(v.scalar.value, -0) ? "-0" : String(v.scalar.value))
    else return
  }
  return JSON.stringify([fn.getSourceFile().fileName, fn.pos, values])
}

export const activationCells = (m: FloatModel, fn: Fn) => {
  const ts = m.ts
  const cells = new Set<string>()
  const name = (binding: import("typescript").BindingName) => {
    if (ts.isIdentifier(binding)) {
      const key = symbolCell(m, binding)
      if (key) cells.add(key)
    } else for (const item of binding.elements) if (ts.isBindingElement(item)) name(item.name)
  }
  const visit = (n: import("../ast-utils").TsNode) => {
    if (ts.isFunctionDeclaration(n) && n.name) name(n.name)
    if (ts.isFunctionLike(n)) return
    if (ts.isVariableDeclaration(n)) name(n.name)
    ts.forEachChild(n, visit)
  }
  for (const p of fn.parameters) name(p.name)
  if (fn.body) visit(fn.body)
  return cells
}
