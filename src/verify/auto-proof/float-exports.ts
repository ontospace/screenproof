// Entries a caller can reach through a factory result retain the precise
// lexical store of that return path. A second invocation sees the writes
// of the first. Check subsequent invocations from a widened capture store.
import { forEachChildAsync } from "../../lang/ts/async"
import { symbolCell, cloneFlow, num, bool, nullish, value, type FloatModel, type FlowState, type Flow, type Fn, type Value } from "./float-model"
import { constOf } from "./float-terms"
import { readCells } from "./float-loop-bindings"
import { classAt } from "./float-classes"
import { reachableFields } from "./float-class-exports"
import type { ClassScope } from "./float-class-scope"
type Entry = (fn: Fn, state: FlowState, receiver?: Value, head?: readonly Value[], scope?: ClassScope) => Promise<Flow[]>
type VisitClass = (value: Value, state: FlowState, stack: readonly Fn[]) => Promise<unknown>
type Output = { fn: Fn; receiver?: Value; head?: readonly Value[]; scope?: ClassScope }

const outputs = async (m: FloatModel, path: Flow, expose: (v: Value) => Promise<unknown>): Promise<Output[]> => {
  const out: Output[] = []
  const seen = new Set<number>()
  const visit = async (v: Value, receiver?: Value) => {
    if (constOf(nullish(v)) === true) return
    if (v.kind === "fn") out.push({ fn: v.fn, scope: v.scope, ...(v.binding ? { receiver: v.binding.receiver, head: v.binding.head } : receiver ? { receiver } : {}) })
    if (v.kind !== "ref" || seen.has(v.id)) return
    seen.add(v.id)
    const object = path.state.heap.get(v.id)
    if (!object || object.external) return
    if (classAt(path.state, v)) {
      await expose(v)
      return
    }
    if (m.hasClasses) {
      for (const field of await reachableFields(m, path.state, v)) await visit(field.value, field.receiver)
    } else for (const item of object.fields.values()) await visit(item, v)
  }
  if (path.completion === "return" && path.value) await visit(path.value)
  return out
}

const widen = async (m: FloatModel, first: FlowState, after: readonly Flow[], fn: Fn): Promise<FlowState | undefined> => {
  if (!fn.body) return
  const s = cloneFlow(first)
  const changed = new Set<string>()
  const refs = new Set<number>()
  for (const key of await readCells(m, fn.body)) {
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
    await m.opaqueEffects(
      s,
      "a previous closure invocation",
      [...refs].map((id) => value({ kind: "ref", id })),
      false
    )
  s.concrete = false
  return s
}

export const visitReturns = async (m: FloatModel, results: readonly Flow[], enter: Entry, stack: readonly Fn[], visitClass?: VisitClass): Promise<void> => {
  for (const path of results) {
    for (const { fn, receiver, head, scope } of await outputs(m, path, async (v) => await visitClass?.(v, path.state, stack))) {
      if (stack.includes(fn) || m.opts.signal?.aborted) continue
      if (!m.canStep(path.state) || stack.length >= 12) {
        path.state.gaps.add("returned callable depth exhausted")
        return
      }
      const entry = cloneFlow(path.state)
      const first = await enter(fn, cloneFlow(entry), receiver, head, scope)
      await visitReturns(m, first, enter, [...stack, fn], visitClass)
      const more = await widen(m, entry, first, fn)
      if (!more) continue
      for (const next of first) {
        if (!m.canStep(next.state)) break
        if (next.completion === "next" || next.completion === "return") await enter(fn, cloneFlow(next.state), receiver, head, scope)
      }
      await enter(fn, more, receiver, head, scope)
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

export const activationCells = async (m: FloatModel, fn: Fn) => {
  const ts = m.ts
  const cells = new Set<string>()
  const name = async (binding: import("../../lang/ts").BindingName) => {
    if (ts.isIdentifier(binding)) {
      const key = await symbolCell(m, binding)
      if (key) cells.add(key)
    } else for (const item of binding.elements) if (ts.isBindingElement(item)) await name(item.name!)
  }
  const visit = async (n: import("../ast-utils").TsNode) => {
    if (ts.isFunctionDeclaration(n) && n.name) await name(n.name)
    if (ts.isFunctionLike(n)) return
    if (ts.isVariableDeclaration(n) || ts.isEnumDeclaration(n)) await name(n.name)
    await forEachChildAsync(n, visit)
  }
  for (const p of fn.parameters) await name(p.name)
  if (fn.body) await visit(fn.body)
  return cells
}
