import { PRIM_STRING } from "./lower-types"
import { cannotEncode, orderOperators, term, type Term } from "./number-order"
import { numericRank } from "./order-signed"
import type { IrExpr, IrParam } from "./types"

export const numberText = (operand: Term, input: IrParam | undefined, fp: boolean, signedZero: boolean): Term => {
  if (!input || fp) return cannotEncode()
  const key: IrExpr =
    operand.type?.kind === "named" && operand.type.name === "SpUtf16Number"
      ? { kind: "call", name: "SpUtf16NumberRank", args: [operand.expr] }
      : orderOperators.rank(signedZero ? numericRank(operand) : operand)
  return term({ kind: "call", name: "SpNumberText", args: [key, { kind: "var", name: input.name }], returnType: PRIM_STRING }, "other", PRIM_STRING)
}
