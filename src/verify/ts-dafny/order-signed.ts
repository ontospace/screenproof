import { PRIM_INT } from "./lower-types"
import { FP_TYPE, fpBinary, fpConstant, fpExtremum, fpSameValue, fpUnary, fpValue } from "./native-float"
import { bin, cannotEncode, orderOperators, type Term, type Form, term } from "./number-order"
import { callDefinedness } from "./reference-definedness"
import type { IrBinOp, IrCallFrame, IrExpr, IrFunction, IrType } from "./types"

// The ordinary order codes of the two least subnormals are -2 and 2.
// The vacant rank -1 distinguishes -0 from +0 for Object.is, Math.min and
// Math.max. Code 1 remains NaN. Only JS relational, strict-equality and
// SameValueZero operations coalesce the two zero ranks.
const negative: IrExpr = { kind: "int", value: -1 }
const zero: IrExpr = { kind: "int", value: 0 }
const choose = (cond: IrExpr, thenExpr: IrExpr, elseExpr: IrExpr): IrExpr => ({ kind: "ternary", cond, thenExpr, elseExpr })
export const coalesceZero = (value: IrExpr): IrExpr => ({ kind: "call", name: "SpZeroRank", args: [value] })
export const numericRank = (input: Term): Term => (input.form === "rank" ? { ...input, expr: coalesceZero(input.expr) } : input)
export const signedIndex = (value: Term): IrExpr => ({ kind: "call", name: "SpBigIntOfRank", args: [coalesceZero(value.expr)] })
export const numericForm = (type: IrType | undefined, fp: boolean): Form => {
  // An inferred optional payload can already carry the compiler's native
  // Float64 type. Only recognize the generated type, never a user's name.
  if (fp && type === FP_TYPE) return "rank"
  if (type?.kind === "literal" && typeof type.value === "number") return "rank"
  if (type?.kind !== "prim") return "other"
  if (type.runtime === "bigint") return "bigint"
  if (type.name === "nat" || type.mathematical) return "integer"
  if (type.name === "int") return "rank"
  if (type.name === "real") return fp ? "rank" : cannotEncode()
  return "other"
}
const encode = (value: number): Term => (Object.is(value, -0) ? term(negative, "rank", PRIM_INT) : orderOperators.literal(value))

// A checked integer expression can be kept unscaled inside the inlined
// body. Its verified callee contract uses number ranks at the boundary.
export const frameRanks = (frame: IrCallFrame, vars: ReadonlyMap<string, { readonly form: Form }>, available: ReadonlyMap<string, IrFunction>, physical: (t?: IrType) => Form) => {
  const fn = available.get(frame.callee)
  const rankArguments = frame.args.flatMap((arg, k) => (vars.get(arg)?.form === "integer" && physical(fn?.params[k]?.type) === "rank" ? [k] : []))
  return rankArguments.length ? { frame: { ...frame, rankArguments } } : {}
}

const checked = (op: IrBinOp, left: Term, right: Term): Term => {
  const l = numericRank(left)
  const r = numericRank(right)
  // A nonzero integral offset cannot produce negative zero. The conversion
  // and the exact result range are proof obligations on the active path.
  if (op === "+" || op === "-") {
    const offset = (v: Term) => (v.form === "integer" && v.expr.kind === "int" && Number.isSafeInteger(v.expr.value) ? v.expr.value : 0)
    const a = offset(left)
    const b = offset(right)
    if (!a && !b) return cannotEncode()
    const result = orderOperators.checked(op, l, r)
    if (b) return { ...result, displacement: { base: l, increasing: op === "+" ? b > 0 : b < 0 } }
    return op === "+" ? { ...result, displacement: { base: r, increasing: a > 0 } } : result
  }
  const exact = orderOperators.compare(op, l, r)
  const shifted = l.displacement ?? r.displacement
  if (!shifted || (op !== "<" && op !== "<=" && op !== ">" && op !== ">=")) return exact
  // Rounded addition is monotone. For d > 0, y <= x implies y <= x+d,
  // and y > x+d implies y > x. Both comparisons are false for NaN.
  // Test the unshifted operands first, and prove the conversion and exact
  // range only when the comparison can depend on the sum.
  const unshifted = l.displacement ? orderOperators.compare(op, shifted.base, r) : orderOperators.compare(op, l, shifted.base)
  const greater = op === ">" || op === ">="
  const sufficient = shifted.increasing === (l.displacement ? greater : !greater)
  return term(bin(sufficient ? "||" : "&&", unshifted.expr, exact.expr))
}
const unary = (name: string, t: Term): Term => {
  if (name === "MathTrunc") return cannotEncode()
  if (name === "-" || name === "MathSign" || name === "MathSignReal") {
    const rank = orderOperators.rank(t)
    const other = orderOperators.unary(name, t)
    const n = choose(bin("==", rank, negative), name === "-" ? zero : negative, other.expr)
    return term(name === "-" ? choose(bin("==", rank, zero), negative, n) : n, "rank", PRIM_INT)
  }
  return orderOperators.unary(name, numericRank(t))
}
const same = (x: Term, y: Term): Term => term(bin("==", orderOperators.rank(x), orderOperators.rank(y)))

// The body may establish that a successful branch has an integral cursor,
// even when fractional arguments are allowed on entry. Prove those facts
// as earlier postconditions under the actual short-circuit path.
export const signedPostconditions = (clauses: readonly IrExpr[]): IrExpr[] =>
  clauses.flatMap((clause) => {
    const checks = callDefinedness(clause, ({ name, args }) => {
      const n = args[0]
      if (!n) return []
      if (name === "SpBigIntOfRank") return [orderOperators.unary("IsSafeInt", term(n, "rank")).expr]
      if (name !== "SpExactNumber") return []
      const bound = 2 ** 53
      return [bin("&&", bin("<=", { kind: "int", value: -bound }, n), bin("<=", n, { kind: "int", value: bound }))]
    })
    return [...checks, clause]
  })
export const numericMode = (fp: boolean, checkedArithmetic: boolean, signedZero: boolean) => {
  if (fp) return { rank: fpValue, literal: fpConstant, compare: fpBinary, unary: fpUnary, extremum: fpExtremum, same: fpSameValue }
  if (signedZero) return { ...orderOperators, compare: checked, literal: encode, unary, same }
  return { ...orderOperators, compare: checkedArithmetic ? orderOperators.checked : orderOperators.compare, same: undefined }
}
