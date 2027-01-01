import { forEachChildAsync } from "../../lang/ts/async"
import type { TsNode } from "../ast-utils"
import { value, type FloatModel, type FlowState, type Fn, type Value } from "./float-model"

// Free captures are bindings from outside an activation, including bindings
// used in defaults and shorthand properties. Locals and parameter slots are
// allocated anew by the called function. A same-name caller is not a capture.
const freeReads = new WeakMap<Fn, ReadonlySet<string>>()
export const capturedCells = async (m: FloatModel, fn: Fn): Promise<ReadonlySet<string>> => {
  const existing = freeReads.get(fn)
  if (existing) return existing
  const { ts, prog } = m
  const found = new Set<string>()
  const walk = async (n: TsNode): Promise<void> => {
    if (ts.isTypeNode(n)) return
    if (ts.isIdentifier(n)) {
      if (ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) return
      let read: TsNode = n
      if (ts.isShorthandPropertyAssignment(n.parent)) {
        const d = (await prog.checker.getShorthandAssignmentValueSymbol(n.parent))?.valueDeclaration
        if (d && (ts.isVariableDeclaration(d) || ts.isParameter(d) || ts.isBindingElement(d) || ts.isFunctionDeclaration(d)) && d.name) read = d.name
      }
      const symbol = await prog.symbolOf(read)
      const decl = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
      if (decl && decl.getSourceFile() === fn.getSourceFile() && decl.pos >= fn.pos && decl.end <= fn.end && decl !== fn) return
      const key = await prog.symbolId(read)
      if (key !== undefined) found.add(key)
      return
    }
    await forEachChildAsync(n, walk)
  }
  for (const arg of fn.parameters) {
    if (arg.initializer) await walk(arg.initializer)
    if (!ts.isIdentifier(arg.name)) await walk(arg.name)
  }
  if (fn.body) await walk(fn.body)
  freeReads.set(fn, found)
  return found
}

export const classCallableCaptures = async (m: FloatModel, s: FlowState, fn: Fn): Promise<Value[]> => {
  const result: Value[] = []
  for (const name of await capturedCells(m, fn)) {
    const v = s.cells.get(name)
    if (v && (v.kind === "fn" || v.kind === "ref")) result.push(v)
  }
  return result
}

/** Trace identities that a captured value or aliased container can reach.
 * An array view owns a snapshot whose elements can still alias live objects. */
export const classRefGraph = async (s: FlowState, roots: Iterable<Value>, captures?: (fn: Fn) => Iterable<Value> | Promise<Iterable<Value>>): Promise<Set<number>> => {
  const found = new Set<number>()
  const functions = new Set<Value>()
  const queue = [...roots]
  for (let i = 0; i < queue.length; i++) {
    const v = queue[i]!
    if (v.kind === "fn") {
      if (functions.has(v)) continue
      functions.add(v)
      if (v.binding) queue.push(v.binding.receiver, ...v.binding.head)
      for (const cap of v.scope?.bindings.values() ?? []) if (cap !== null) queue.push(cap)
      if (captures) for (const cap of await captures(v.fn)) queue.push(cap)
    }
    if (v.kind !== "ref" || found.has(v.id)) continue
    found.add(v.id)
    const store = s.heap.get(v.id)
    if (!store) continue
    for (const item of store.fields.values()) queue.push(item)
    for (const item of store.classUnknownFields ?? []) queue.push(item)
    for (const entry of store.entries.values()) queue.push(entry.value, entry.key)
    for (const edit of store.indexes) queue.push(edit.datum)
    for (const entry of store.computed ?? []) queue.push(entry.key, entry.item)
    if (store.sample) queue.push(store.sample)
    if (store.enumeration?.source) queue.push(store.enumeration.source)
    const view = store.view
    if (view) {
      queue.push(view.source)
      if (view.kind === "insert") queue.push(view.sequence)
      if (view.kind === "concat") queue.push(view.right)
      if (view.kind === "edit") queue.push(...view.items)
      if (view.kind === "write" || view.kind === "fill") queue.push(view.item)
    }
    if (store.classObject) {
      const cls = store.classObject.definition
      queue.push(value({ kind: "ref", id: cls.id }), value({ kind: "ref", id: cls.prototype }))
      for (const cap of cls.scope.bindings.values()) if (cap !== null) queue.push(cap)
    }
  }
  return found
}
