// Materialize may-alias edges when a field is first read. A recursive
// TypeScript annotation does not restrict its values to finite trees.
import { symbolCell, THIS_CELL, cloneFlow, value, type ExprFlow, type FloatModel, type FlowState } from "./float-model"
import type { JsPropertyKey } from "./float-symbols"
import { propertyKey } from "./float-classes"
import type { ClassScope } from "./float-class-scope"

export const readObjectField = async (m: FloatModel, s: FlowState, receiver: number, key: JsPropertyKey): Promise<ExprFlow[]> => {
  const object = s.heap.get(receiver)!
  const unseen = object.input && !object.fields.has(key)
  const item = await m.getField(s, receiver, key)
  const paths = [{ state: s, value: item }]
  if (!unseen || item.kind !== "ref") return paths
  const field = s.heap.get(item.id)
  if (!field?.type) return paths
  const { checker } = m.prog
  for (const [id, candidate] of s.heap) {
    if (candidate.archived || id === item.id || !candidate.input || !candidate.type) continue
    if (candidate.kind !== field.kind && field.kind !== "record") continue
    if (candidate.typedArrayKind !== field.typedArrayKind && field.kind === "array") continue
    if (candidate.type !== field.type && !(await checker.isTypeAssignableTo(candidate.type, field.type))) {
      if (await checker.isTypeAssignableTo(field.type, candidate.type)) s.gaps.add("aliased property requires a narrower store type")
      continue
    }
    if (paths.length >= 16 || s.notes.length >= 16) {
      for (const p of paths) p.state.gaps.add("field alias partition budget exhausted")
      break
    }
    const state = cloneFlow(s)
    // The unaliased path includes null and undefined. This partition
    // describes a present value whose entire store is shared with id.
    const ref = value({ kind: "ref", id })
    state.heap.delete(item.id)
    state.heap.edit(receiver).fields.set(key, ref)
    state.notes.push(`${object.label}.${String(key)} === ${candidate.label}`)
    paths.push({ state, value: ref })
  }
  return paths
}

/** Materialize paths that the loop's mutation analysis needs before
 * widening. Reference equality must be partitioned the same way here
 * as during an actual read. Do not commit to distinct nested objects. */
export const loopStores = async (m: FloatModel, node: import("../ast-utils").TsNode, initial: FlowState, scope?: ClassScope): Promise<FlowState[]> => {
  const { ts } = m
  const accesses: import("../../lang/ts").PropertyAccessExpression[] = []
  const scan = (n: import("../ast-utils").TsNode): void => {
    if (ts.isFunctionLike(n)) return
    ts.forEachChild(n, scan)
    if (ts.isPropertyAccessExpression(n)) accesses.push(n)
  }
  scan(node)
  let cases = [initial]
  for (const access of accesses) {
    const path = [await propertyKey(m, access.name, scope)]
    let recv = access.expression
    while (ts.isPropertyAccessExpression(recv)) {
      path.unshift(await propertyKey(m, recv.name, scope))
      recv = recv.expression
    }
    const id = ts.isIdentifier(recv) ? await symbolCell(m, recv) : recv.kind === ts.SyntaxKind.ThisKeyword ? THIS_CELL : undefined
    if (id === undefined) continue
    const key = path.pop()!
    const next: FlowState[] = []
    for (const s of cases) {
      let v = s.cells.get(id)
      for (const name of path) v = v?.kind === "ref" ? s.heap.get(v.id)?.fields.get(name) : undefined
      const object = v?.kind === "ref" ? s.heap.get(v.id) : undefined
      if (!v || v.kind !== "ref" || object?.kind !== "record" || object.classObject) next.push(s)
      else for (const record of await readObjectField(m, s, v.id, key)) next.push(record.state)
    }
    cases = next
    if (cases.length > 32) {
      const gap = cloneFlow(initial)
      gap.gaps.add("loop receiver alias partition budget exhausted")
      return [gap]
    }
  }
  return cases
}
