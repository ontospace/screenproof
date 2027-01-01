import { PRIM_BIGINT, PRIM_INT } from "./lower-types"
import { cannotEncode, term, type Term } from "./number-order"
import type { IrExpr, IrFunction, IrType } from "./types"

export const safeIntegerInput = (fn: IrFunction, name: string): boolean => {
  const test = (e: IrExpr): boolean =>
    e.kind === "binop" && e.op === "&&" ? test(e.left) || test(e.right) : e.kind === "call" && e.name === "IsSafeInt" && e.args[0]?.kind === "var" && e.args[0].name === name
  return fn.requires.some(test)
}

// The order encoding reserves slots between integer values for all fractions.
// The solver must prove a zero remainder and the safe range at each conversion.
export const scalarConversion = (e: Extract<IrExpr, { kind: "call" }>, operand: Term, type: IrType | undefined, fp: boolean): Term => {
  if (e.name === "SpNumberOfBigInt") {
    if (operand.form !== "bigint") return cannotEncode()
    return term({ ...e, args: [operand.expr] }, "integer", PRIM_INT)
  }
  if (operand.form === "bigint") return operand
  if (operand.form === "rank" && !fp) return term({ ...e, name: "SpBigIntOfRank", args: [operand.expr] }, "bigint", PRIM_BIGINT)
  const input: IrExpr =
    type?.kind === "named" && type.name === "SpUtf16Number"
      ? { kind: "call", name: "SpUtf16Exact", args: [operand.expr] }
      : operand.form === "integer"
        ? operand.expr
        : cannotEncode()
  return term({ ...e, args: [input] }, "bigint", PRIM_BIGINT)
}
