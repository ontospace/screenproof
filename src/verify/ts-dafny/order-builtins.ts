import { JS_VALUE_PRELUDE } from "./js-value-model"
import { PRIM_BOOL, PRIM_INT, PRIM_STRING } from "./lower-types"
import { cannotEncode, term, type Term } from "./number-order"
import type { IrExpr } from "./types"
import { UTF16_RETURN_TYPES } from "./utf16-model"

const num = (expr: IrExpr): Term => term(expr, "integer", PRIM_INT)
const bool = (expr: IrExpr): Term => term(expr, "other", PRIM_BOOL)

/** The distance from a non-integral a/b to any integer is at least
 * 1/b. Binary64 division incurs an error of at most |a/b| * 2^-53,
 * strictly less than 1/b for a safe integer a. An integral quotient
 * is exact. The helper proves both bounds on the executed path. */
export const floorQuotient = async (arg: IrExpr, value: (e: IrExpr) => Promise<Term>): Promise<Term | undefined> => {
  if (arg.kind !== "binop" || arg.op !== "/" || arg.division === "bigint") return
  const divisor = arg.right
  if (divisor.kind !== "int" || divisor.raw !== undefined || !Number.isSafeInteger(divisor.value) || divisor.value <= 0) return
  const a = await value(arg.left)
  if (a.form !== "integer") return
  return num({ kind: "call", name: "SpFloorQuotient", args: [a.expr, divisor] })
}
export const builtinResult = (call: Extract<IrExpr, { kind: "call" }>, args: readonly Term[]): Term => {
  if (Object.hasOwn(JS_VALUE_PRELUDE, call.name)) return bool(call)
  const utf16Type = UTF16_RETURN_TYPES[call.name]
  if (utf16Type !== undefined) return utf16Type.kind === "prim" && utf16Type.name === "int" ? num(call) : term(call, "other", utf16Type)
  if (["OptionIsSome", "IsSafeInt", "IsFinite", "IsInteger", "IsNaN", "StrIncludes", "StrStartsWith", "StrEndsWith", "SpUtf16StringEq", "SpUtf16MaybeStringEq"].includes(call.name))
    return bool(call)
  if (["MathMin", "MathMax", "MathAbs", "MathSign", "MathClamp"].includes(call.name) && args.every((x) => x.form === "integer")) return num(call)
  if (call.name === "StrSplit") return term(call, "other", { kind: "seq", elem: PRIM_STRING })
  if (
    [
      "StrTrim",
      "StrTrimLeft",
      "StrTrimRight",
      "StrToLower",
      "StrToUpper",
      "StrJoin",
      "StrCharAt",
      "StrSlice",
      "StrSubstring",
      "StrRepeat",
      "StrPadStart",
      "StrPadEnd",
      "BoolToString",
      "IntToString",
    ].includes(call.name)
  )
    return term(call, "other", PRIM_STRING)
  if (["SeqSlice", "SeqCopy", "SeqTake", "SeqDrop", "SeqReverse", "SeqAppendJs", "SeqConcat", "MapCopy", "SetCopy"].includes(call.name)) return term(call, "other", args[0]?.type)
  if (["StrIndexOf", "StrIndexOfClamp", "StrLastIndexOf", "StrLastIndexOfClamp"].includes(call.name)) return num(call)
  return cannotEncode()
}
