// Infer the frame for prior visits of an array callback. Computed calls,
// rebound receivers and escaping state fall back to arbitrary effects.
// This only limits which stores are widened. Each actual access still has
// to discharge its own safety condition against the widened state.
import { forEachChildAsync } from "../../lang/ts/async"
import type { TsNode } from "../ast-utils"
import { lengthDomain, symbolCell, value, type FloatModel, type FlowState, type Fn, type Value } from "./float-model"
import { FALSE } from "./float-terms"

export const widenPriorVisits = async (m: FloatModel, s: FlowState, fn: Fn, source: Value, method: string): Promise<void> => {
  const { ts } = m
  const arrays = new Set<number>()
  const bindings = new Set<string>()
  let unknown = false
  const visit = async (n: TsNode) => {
    if (unknown || ts.isFunctionLike(n)) return
    if (ts.isCallExpression(n)) {
      const e = n.expression
      if (!ts.isPropertyAccessExpression(e) || !ts.isIdentifier(e.expression)) {
        unknown = true
        return
      }
      const key = await symbolCell(m, e.expression)
      const v = key ? s.cells.get(key) : undefined
      if (!key || v?.kind !== "ref") {
        unknown = true
        return
      }
      const o = s.heap.get(v.id)
      if (o?.kind === "map") {
        if (!["has", "get"].includes(e.name.text)) unknown = true
      } else if (o?.kind === "array") {
        if (["push", "pop", "shift", "unshift", "splice", "fill", "reverse"].includes(e.name.text)) arrays.add(v.id)
        else if (!["at", "slice", "indexOf", "lastIndexOf", "includes"].includes(e.name.text)) unknown = true
      } else unknown = true
      bindings.add(key)
    }
    if (
      ts.isNewExpression(n) ||
      ts.isAwaitExpression(n) ||
      ts.isYieldExpression(n) ||
      ts.isDeleteExpression(n) ||
      ts.isTaggedTemplateExpression(n) ||
      (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) ||
      ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken))
    )
      unknown = true
    await forEachChildAsync(n, visit)
  }
  for (const p of fn.parameters) await visit(p)
  if (fn.body) await visit(fn.body)
  if (unknown || [...bindings].some((key) => m.writes.get(fn)?.has(key))) {
    await m.opaqueEffects(s, method + " callback", [source, value({ kind: "fn", fn })], false)
    return
  }
  for (const id of arrays) {
    if (s.heap.get(id)?.frozen) continue
    const o = s.heap.edit(id)
    o.fields.clear()
    delete o.computed
    delete o.getters
    o.indexes.length = 0
    delete o.view
    o.epoch++
    o.written = true
    o.dense = FALSE
    o.length = m.fresh(o.label + " length after earlier callbacks", "Float64", false)
    s.domains.push(lengthDomain(o.length, o.typedArrayLimit))
  }
}
