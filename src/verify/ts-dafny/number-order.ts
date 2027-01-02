import type { IrBinOp, IrExpr, IrType } from "./types"
import { utf16OperatedPositions } from "./utf16-operands"

/** An order embedding for JavaScript comparisons. Each integral unit has
 * 2^64 slots. A positive fraction occupies floor(x)'s interval in increasing
 * IEEE bit order. Negative values reflect that order. ±0 share a code because
 * this fragment excludes sensitive uses (division and Object.is).
 *
 * Code 1 is unused: the least positive subnormal has bits 1 and receives
 * code 2. It denotes every NaN, and is explicitly unordered. All JS values
 * have a representation, but there are extra integer codes. A failed VC
 * requires independent replay to exclude those spurious assignments. */
export const NUMBER_ORDER_UNIT = 1n << 64n
export const NUMBER_ORDER_INFINITY = 1n << 1088n
export const NUMBER_ORDER_NAN = 1n
const UNIT = NUMBER_ORDER_UNIT
const INFINITY = NUMBER_ORDER_INFINITY
const NAN = NUMBER_ORDER_NAN
export const numberOrderCode = (value: number): bigint => {
  if (Number.isNaN(value)) return NAN
  if (value < 0) return -numberOrderCode(-value)
  if (!Number.isFinite(value)) return INFINITY
  const whole = BigInt(Math.floor(value)) * UNIT
  if (Number.isInteger(value)) return whole
  const data = new DataView(new ArrayBuffer(8))
  data.setFloat64(0, value)
  return whole + data.getBigUint64(0) + 1n
}
export type Form = "rank" | "integer" | "bigint" | "other"
export interface Term {
  readonly expr: IrExpr
  readonly form: Form
  readonly type?: IrType
  /** IEEE addition of a finite constant cannot cross the unshifted operand in the opposite direction. */
  readonly displacement?: { readonly base: Term; readonly increasing: boolean }
}
export const term = (expr: IrExpr, form: Form = "other", type?: IrType): Term => ({ expr, form, ...(type ? { type } : {}) })
export const cannotEncode = (): never => {
  throw new RangeError("Operation outside the number order fragment")
}
const constant = (rank: bigint): IrExpr => ({ kind: "int", value: Number(rank), raw: rank.toString() })
export const bin = (op: IrBinOp, left: IrExpr, right: IrExpr): IrExpr => ({ kind: "binop", op, left, right })
const not = (expr: IrExpr): IrExpr => ({ kind: "unop", op: "!", expr })
const ternary = (cond: IrExpr, thenExpr: IrExpr, elseExpr: IrExpr): IrExpr => ({ kind: "ternary", cond, thenExpr, elseExpr })
const nan = constant(NAN)
const zero = constant(0n)

export const encodeNumber = (n: number): Term => term(constant(numberOrderCode(n)), "rank")
export const rank = (x: Term): IrExpr => {
  if (x.form === "rank") return x.expr
  if (x.form !== "integer") return cannotEncode()
  if (x.expr.kind === "int") return constant(numberOrderCode(x.expr.value))
  return bin("*", x.expr, constant(UNIT))
}

const ordered = (x: Term): IrExpr => (x.form === "rank" ? bin("!=", x.expr, nan) : { kind: "bool", value: true })
const defined = (x: Term, y: Term): IrExpr => (x.form !== "rank" ? ordered(y) : y.form !== "rank" ? ordered(x) : bin("&&", ordered(x), ordered(y)))
export const orderedComparison = (op: IrBinOp, x: Term, y: Term): Term => {
  if (!["==", "!=", "<", "<=", ">", ">="].includes(op)) return cannotEncode()
  const positive = bin("&&", defined(x, y), bin(op === "!=" ? "==" : op, rank(x), rank(y)))
  return term(op === "!=" ? not(positive) : positive)
}

// This partial translation is usable only when the backend also proves the
// conversions and the exactness of the operation at every reachable use.
const checkedComparison = (op: IrBinOp, x: Term, y: Term): Term => {
  if (op !== "+" && op !== "-" && op !== "*") return orderedComparison(op, x, y)
  const asInt = (v: Term): IrExpr => {
    if (v.form === "integer") return v.expr
    if (v.form === "rank") return { kind: "call", name: "SpBigIntOfRank", args: [v.expr] }
    return cannotEncode()
  }
  return term({ kind: "call", name: "SpExactNumber", args: [bin(op, asInt(x), asInt(y))] }, "integer", { kind: "prim", name: "int" })
}

export const orderedUnary = (op: string, x: Term): Term => {
  const a = rank(x)
  const present = ordered(x)
  if (op === "MathTrunc") {
    // The backend checks that special values cannot enter this conversion.
    // Infinity and NaN remain numbers on the unrestricted FP path.
    return term({ kind: "call", name: "SpTruncFiniteOrder", args: [a] }, "integer", { kind: "prim", name: "int" })
  }
  if (op === "IsNaN") return term(not(present))
  if (op === "IsFinite" || op === "IsInteger" || op === "IsSafeInt") {
    const high = op === "IsSafeInt" ? numberOrderCode(Number.MAX_SAFE_INTEGER) : INFINITY - 1n
    const finite = bin("&&", present, bin("&&", bin("<=", constant(-high), a), bin("<=", a, constant(high))))
    return term(op === "IsFinite" ? finite : bin("&&", finite, bin("==", bin("%", a, constant(UNIT)), zero)))
  }
  const neg: IrExpr = { kind: "unop", op: "-", expr: a }
  if (op === "-") return term(ternary(present, neg, nan), "rank")
  if (op === "MathAbs") return term(ternary(bin("<", a, zero), neg, a), "rank")
  if (op === "MathSign" || op === "MathSignReal") {
    const sign = ternary(bin("<", a, zero), constant(-UNIT), ternary(bin("==", a, zero), zero, constant(UNIT)))
    return term(ternary(present, sign, nan), "rank")
  }
  return cannotEncode()
}
export const orderedExtremum = (max: boolean, x: Term, y: Term): Term => {
  const l = rank(x),
    r = rank(y)
  return term(ternary(defined(x, y), ternary(bin(max ? ">" : "<", l, r), l, r), nan), "rank")
}

/** Convert only arguments whose TypeScript operation consumes a numeric
 * position. Other ranked operands still require an explicit lowering. */
export const orderedUtf16Arguments = (name: string, args: readonly Term[]): readonly IrExpr[] | undefined => {
  const selected = utf16OperatedPositions(name)
  if (selected === undefined || !args.some((arg) => arg.form === "rank")) return undefined
  if (args.some((arg, i) => arg.form === "rank" && !selected.indices.includes(i))) return undefined
  return args.map((arg) => {
    if (arg.form !== "rank") return arg.expr
    if (selected.kind === "key") return { kind: "call", name: "SpUtf16OrderKey", args: [arg.expr] }
    if (selected.kind === "code") return { kind: "call", name: "SpUtf16OrderCharCode", args: [arg.expr] }
    const end: IrExpr = selected.clampInfinity ? { kind: "int", value: Number.MAX_SAFE_INTEGER } : { kind: "len", target: args[0]!.expr }
    return {
      kind: "call",
      name: "SpUtf16OrderPosition",
      args: [arg.expr, end, { kind: "bool", value: selected.kind === "direct" }, { kind: "bool", value: selected.kind === "last" }],
    }
  })
}

export const orderOperators = { rank, literal: encodeNumber, compare: orderedComparison, checked: checkedComparison, unary: orderedUnary, extremum: orderedExtremum }
