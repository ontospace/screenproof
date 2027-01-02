// Sites whose receiver has no model. The rule still applies to them, so each
// one gets an open obligation with its reason.
import { someAsync } from "../../lang/ts/async"
import type { CallExpression, ElementAccessExpression, Type } from "../../lang/ts"
import type { TsExpression } from "../ast-utils"
import type { FloatModel, FlowState, Frame, Value } from "./float-model"
import { collectionTypes, typedWidths } from "./float-types"

export const OPEN_LENGTH = "receiver length is unmodelled"

/** True when the checker admits an array, a typed array or a string here. An `any` type admits all of them. */
const maySequence = async (m: FloatModel, expr: TsExpression): Promise<boolean> => {
  const { ts } = m
  const { checker } = m.prog
  const admits = async (t: Type): Promise<boolean> => {
    if (t.isUnionOrIntersection()) return await someAsync(t.types, admits)
    if (t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.TypeParameter | ts.TypeFlags.StringLike)) return true
    const name = t.getSymbol()?.getName() ?? ""
    return (await checker.isArrayType(t)) || (await checker.isTupleType(t)) || collectionTypes.has(name) || Object.hasOwn(typedWidths, name)
  }
  return await admits(await checker.getTypeAtLocation(expr))
}

/** True when `node` can read a position of a sequence. A string key is a property lookup. */
export const mayReadPosition = async (m: FloatModel, node: ElementAccessExpression, index: Value): Promise<boolean> => {
  const { ts } = m
  if (index.kind === "string" || index.kind === "symbol") return index.kind === "string" && index.text !== undefined && String(Number(index.text)) === index.text
  const key = await m.prog.checker.getTypeAtLocation(node.argumentExpression)
  const parts = key.isUnion() ? key.types : [key]
  if (parts.every((t) => (t.flags & (ts.TypeFlags.StringLike | ts.TypeFlags.ESSymbolLike)) !== 0)) return false
  return await maySequence(m, node.expression)
}

/** Record a two-ended slice that the model cannot check. */
export const openSlice = async (
  m: FloatModel,
  s: FlowState,
  node: CallExpression,
  recv: Value,
  method: string,
  args: readonly Value[],
  why: string,
  frame?: Frame
): Promise<void> => {
  if (method !== "slice" || args.length < 2) return
  const callee = node.expression
  if (recv.kind === "opaque" && !((m.ts.isPropertyAccessExpression(callee) || m.ts.isElementAccessExpression(callee)) && (await maySequence(m, callee.expression)))) return
  m.offer(
    s,
    {
      node,
      code: "ts/bounds-out-of-range",
      why,
      property: "slice endpoints are ordered",
      message: `Slice \`${node.getText()}\` can have its end before its start.`,
      remediation: "Check the order of the start and end coordinates.",
    },
    frame
  )
}
