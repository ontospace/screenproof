import type { Identifier, VariableDeclaration } from "../../lang/ts"
import { choosePath, one } from "./float-expr"
import { OBJECT, UNDEF, type ExprFlow, type FlowState, type FloatModel, type Value } from "./float-model"

// A declaration contributes a type but emits no initialization. A build tool
// may supply the binding, or the host can omit it altogether. The same Boolean
// guards all reads of the same declaration, including across function calls.
export const uninitialized = async (m: FloatModel, s: FlowState, n: VariableDeclaration): Promise<Value> => {
  const { ts } = m
  if (!(ts.getCombinedModifierFlags(n) & ts.ModifierFlags.Ambient)) return UNDEF
  const label = n.name.getText()
  const declared = await m.fromAnnotation(s, await m.prog.checker.getTypeAtLocation(n.name), n.type, label, true)
  // Keep a unique cell even when the declared value is a shared constant.
  const cell = { ...declared }
  if (m.runtimeInputs.has(declared)) m.runtimeInputs.add(cell)
  m.ambient.set(cell, m.fresh(label + " is bound", "Bool", true))
  return cell
}

export const readBinding = async (m: FloatModel, s: FlowState, id: Identifier, item: Value): Promise<ExprFlow[]> => {
  const bound = m.ambient.get(item)
  if (!bound) return await one(s, item)
  const { ts } = m
  let parent = id.parent
  while (
    ts.isParenthesizedExpression(parent) ||
    ts.isAsExpression(parent) ||
    ts.isTypeAssertionExpression(parent) ||
    ts.isNonNullExpression(parent) ||
    ts.isSatisfiesExpression(parent)
  )
    parent = parent.parent
  return await choosePath(
    s,
    bound,
    async (st) => await one(st, item),
    async (st) => (ts.isTypeOfExpression(parent) ? await one(st, UNDEF) : [{ state: st, value: OBJECT, thrown: true }])
  )
}
