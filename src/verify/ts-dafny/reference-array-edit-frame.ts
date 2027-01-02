import type { ExprLowerCtx } from "./lower-expr"
import type { Call, Evaluation } from "./reference-call-expressions"
import { binary, call, choose, index, integer, length, seq } from "./reference-shapes"
import type { IrExpr, IrStmt, IrType } from "./types"

interface ArrayFrame {
  readonly ctx: ExprLowerCtx
  readonly read: (expr: IrExpr, expected?: IrType) => Promise<Evaluation>
  readonly typeOf: (expr: IrExpr) => IrType
  readonly resolve: (type: IrType) => IrType
  readonly capture: (value: IrExpr, type: IrType, steps: IrStmt[]) => Promise<IrExpr>
  readonly coerce: (value: IrExpr, type: IrType) => Promise<IrExpr>
  readonly fail: (reason: string) => void
}

export const lowerArrayEditFrame = async (expr: Call, frame: ArrayFrame): Promise<Evaluation> => {
  const edit = expr.arrayEdit!
  const [target, ...args] = expr.args
  const targetType = target ? frame.resolve(frame.typeOf(target)) : undefined
  if (!target || targetType?.kind !== "seq" || !expr.returnType) {
    frame.fail("Cannot establish the receiver and result types of an array edit.")
    return { steps: [], value: expr }
  }
  const resolved = await frame.read(target, targetType)
  const steps = [...resolved.steps]
  const receiver = await frame.capture(resolved.value, targetType, steps)
  if (receiver.kind !== "var") return { steps, value: expr }
  const grows = edit.operation === "push" || edit.operation === "unshift"
  const items: IrExpr[] = []
  for (const [i, arg] of args.entries()) {
    const spread = edit.spread.includes(i)
    const expected = spread ? targetType : grows ? targetType.elem : undefined
    const evaluated = await frame.read(arg, expected)
    steps.push(...evaluated.steps)
    if (!grows && (evaluated.value.kind === "var" || evaluated.value.kind === "null")) continue
    const value = await frame.capture(evaluated.value, expected ?? frame.typeOf(arg), steps)
    if (grows) items.push(spread ? value : seq([value]))
  }

  const size = length(receiver)
  let result: IrExpr = receiver
  let updated: IrExpr
  const invoke = (helper: string, ...args: IrExpr[]) => {
    frame.ctx.usePrelude(helper)
    return call(helper, ...args)
  }
  if (grows) {
    const added = items.reduce((left, right) => binary("+", left, right), seq([]))
    // JavaScript evaluates every argument before invoking the array edit.
    // The resulting size cannot exceed the maximum length of an ordinary array.
    steps.push({ kind: "assert", expr: binary("<=", binary("+", size, length(added)), integer(0xffffffff)) })
    updated = edit.operation === "push" ? invoke("SeqAppendJs", receiver, added) : invoke("SeqAppendJs", added, receiver)
  } else if (edit.operation === "reverse") {
    updated = invoke("SeqReverse", receiver)
  } else {
    const last = binary("-", size, integer(1))
    const position = edit.operation === "pop" ? last : integer(0)
    const selected = await frame.coerce(index(receiver, position), expr.returnType)
    const removed = choose(binary("<", integer(0), size), selected, { kind: "null" })
    result = await frame.capture(removed, expr.returnType, steps)
    updated = edit.operation === "pop" ? invoke("SeqTake", receiver, last) : invoke("SeqDrop", receiver, integer(1))
  }
  steps.push({ kind: "assign", target: receiver.name, referenceTarget: receiver, mutatesReference: "array-edit", value: updated })
  if (grows) result = await frame.capture(size, { kind: "prim", name: "int", mathematical: true }, steps)
  return { steps, value: result }
}
