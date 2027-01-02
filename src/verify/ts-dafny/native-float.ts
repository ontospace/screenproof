import { bin, cannotEncode, term, type Form, type Term } from "./number-order"
import type { IrBinOp, IrExpr, IrType, IrTypeDecl } from "./types"

export const FP_TYPE: IrType = { kind: "named", name: "fp64" }
const int: IrType = { kind: "prim", name: "int", mathematical: true }
const literal = (value: number): IrExpr => ({ kind: "real", value, binary64: true })
const call = (name: string, ...args: IrExpr[]): IrExpr => ({ kind: "call", name, args })
const float = (e: IrExpr): Term => term(e, "rank", FP_TYPE)
const boolean = (e: IrExpr): Term => term(e, "other", { kind: "prim", name: "bool" })
const negate = (e: IrExpr): IrExpr => ({ kind: "unop", op: "!", expr: e })

// Expand a binary64 fraction p/2^k as p*5^k / 10^k. Dafny checks
// that the literal is exact. Do not round a decimal a second time.
const exactDecimal = (v: number): string => {
  if (Number.isInteger(v)) return BigInt(v).toString() + ".0"
  const view = new DataView(new ArrayBuffer(8))
  view.setFloat64(0, v)
  const bits = view.getBigUint64(0)
  const exponent = Number(bits >> 52n)
  const unit = 1n << 52n
  let numerator = exponent === 0 ? bits : unit | (bits & (unit - 1n))
  let places = 1075 - Math.max(1, exponent)
  while (places > 0 && numerator % 2n === 0n) {
    numerator /= 2n
    places--
  }
  const digits = (numerator * 5n ** BigInt(places)).toString().padStart(places + 1, "0")
  return digits.slice(0, -places) + "." + digits.slice(-places)
}
export const renderBinary64 = (n: number): string => {
  if (Number.isNaN(n)) return "fp64.NaN"
  if (!Number.isFinite(n)) return n < 0 ? "fp64.NegativeInfinity" : "fp64.PositiveInfinity"
  // Supply the exact decimal in a typed context, even inside an inferred
  // tuple or local. The resolver can then emit the binary64 constant directly.
  // Computed integer conversions still require their representability proof.
  const value = "(var spLiteral: fp64 := " + exactDecimal(Math.abs(n)) + "; spLiteral)"
  return n < 0 || Object.is(n, -0) ? "fp64.Neg(" + value + ")" : value
}
export const nativeFloatType = (t: IrType): IrType => {
  switch (t.kind) {
    case "prim":
      return !t.mathematical && !t.runtime && (t.name === "int" || t.name === "real") ? FP_TYPE : t
    case "option":
      return { ...t, inner: nativeFloatType(t.inner) }
    case "result":
      return { ...t, ok: nativeFloatType(t.ok), err: nativeFloatType(t.err) }
    case "seq":
    case "set":
      return { ...t, elem: nativeFloatType(t.elem) }
    case "map":
      return { ...t, key: nativeFloatType(t.key), value: nativeFloatType(t.value) }
    case "tuple":
      return { ...t, elems: t.elems.map(nativeFloatType) }
    case "named":
      return t.typeArgs ? { ...t, typeArgs: t.typeArgs.map(nativeFloatType) } : t
    case "literal":
      return typeof t.value === "number" ? FP_TYPE : t
    case "unknown":
      return t
  }
}

export const nativeFloatDecl = (d: IrTypeDecl): IrTypeDecl => {
  const field = <T extends { readonly type: IrType }>(f: T) => ({ ...f, type: nativeFloatType(f.type) })
  switch (d.kind) {
    case "record":
      return { ...d, fields: d.fields.map(field) }
    case "datatype":
      return { ...d, variants: d.variants.map((v) => ({ ...v, fields: v.fields.map(field) })) }
    case "alias":
      return { ...d, target: nativeFloatType(d.target) }
    case "opaque":
      return d
  }
}
export const nativeValueType = (t: IrType, form: Form): IrType => (form === "integer" ? int : form === "rank" ? FP_TYPE : nativeFloatType(t))
export const fpConstant = (n: number) => float(literal(n))
export const fpValue = (t: Term): IrExpr => {
  if (t.form === "rank") return t.expr
  if (t.form !== "integer") return cannotEncode()
  if (t.expr.kind === "int") return literal(t.expr.value)
  // Dafny inserts its exact-representability VC for this cast. Failure
  // to establish that fact invalidates the caller's proof.
  return { kind: "call", name: "SpFpFromInteger", integerToBinary64: true, args: [t.expr] }
}
const arithmetic = { "+": "Add", "-": "Sub", "*": "Mul", "/": "Div" } as const
const relation = { "==": "Equal", "!=": "Equal", "<": "Less", ">": "Greater", "<=": "LessOrEqual", ">=": "GreaterOrEqual" } as const
export const fpBinary = (op: IrBinOp, x: Term, y: Term): Term => {
  const l = fpValue(x),
    r = fpValue(y)
  if (Object.hasOwn(arithmetic, op)) return float(call("SpFp" + arithmetic[op as keyof typeof arithmetic], l, r))
  if (Object.hasOwn(relation, op)) {
    const cmp = call("fp64." + relation[op as keyof typeof relation], l, r)
    return boolean(op === "!=" ? negate(cmp) : cmp)
  }
  return cannotEncode()
}
const unary = {
  "-": "fp64.Neg",
  MathAbs: "SpFpAbs",
  MathCeil: "SpFpCeiling",
  MathFloor: "SpFpFloor",
  MathTrunc: "SpFpTruncate",
  MathSqrt: "SpFpSqrt",
  MathRound: "SpFpRound",
  MathSign: "SpFpSign",
  MathSignReal: "SpFpSign",
}
const predicates = { IsNaN: "SpFpIsNaN", IsFinite: "SpFpIsFinite", IsInteger: "SpFpInteger", IsSafeInt: "SpFpSafe" }
export const fpUnary = (name: string, x: Term): Term => {
  if (Object.hasOwn(unary, name)) return float(call(unary[name as keyof typeof unary], fpValue(x)))
  if (Object.hasOwn(predicates, name)) return boolean(call(predicates[name as keyof typeof predicates], fpValue(x)))
  return cannotEncode()
}
export const fpExtremum = (max: boolean, x: Term, y: Term): Term => float(call(max ? "SpFpMaximum" : "SpFpMinimum", fpValue(x), fpValue(y)))
// Dafny's value equality on fp64 is SameValue. It identifies NaNs and
// distinguishes the two zeros. Ordinary JS equality still uses fp64.Equal.
export const fpSameValue = (x: Term, y: Term): Term => boolean(bin("==", fpValue(x), fpValue(y)))

const helper = (code: string, ...deps: string[]) => ({ code, deps })
const propagated = (op: string) => helper(`function SpFp${op}(x:fp64,y:fp64): fp64 { if x.IsNaN || y.IsNaN then fp64.NaN else fp64.${op}(x,y) }`)
const rounded = (op: string) => helper(`function SpFp${op}(x:fp64): fp64 { if x.IsNaN then x else fp64.${op}(x) }`)
export const NATIVE_FLOAT_PRELUDE = {
  SpFpAdd: propagated("Add"),
  SpFpSub: propagated("Sub"),
  SpFpMul: propagated("Mul"),
  SpFpDiv: propagated("Div"),
  SpFpFloor: rounded("Floor"),
  SpFpCeiling: rounded("Ceiling"),
  SpFpTruncate: rounded("Truncate"),
  SpFpAbs: rounded("Abs"),
  SpFpSqrt: helper("function SpFpSqrt(x:fp64):fp64 { if x.IsNaN || x.IsZero then x else if x.IsNegative then fp64.NaN else fp64.Sqrt(x) }"),
  SpFpKey: helper("function SpFpKey(x:fp64): fp64 { if x.IsNaN then fp64.NaN else if fp64.Equal(x,0.0) then 0.0 else x }"),
  SpFpIndex: helper("function SpFpIndex(x:fp64): int requires x.IsFinite && fp64.Equal(x,fp64.Truncate(x)) { fp64.ToInt(x) }"),
  SpFpIsNaN: helper("function SpFpIsNaN(x:fp64): bool { x.IsNaN }"),
  SpFpIsFinite: helper("function SpFpIsFinite(x:fp64): bool { x.IsFinite }"),
  SpFpInteger: helper("function SpFpInteger(x:fp64): bool { x.IsFinite && fp64.Equal(x,fp64.Truncate(x)) }"),
  SpFpSafe: helper("function SpFpSafe(x:fp64): bool { SpFpInteger(x) && fp64.LessOrEqual(fp64.Abs(x),9007199254740991.0) }", "SpFpInteger"),
  SpFpMinimum: helper(`function SpFpMinimum(x:fp64, y:fp64):fp64
    ensures !x.IsNaN && !y.IsNaN ==> fp64.LessOrEqual(SpFpMinimum(x,y),x) && fp64.LessOrEqual(SpFpMinimum(x,y),y)
  {
    if x.IsNaN || fp64.Less(x,y) || (fp64.Equal(x,y) && x.IsNegative) then x else y }`),
  SpFpMaximum: helper(`function SpFpMaximum(x:fp64, y:fp64):fp64
    ensures !x.IsNaN && !y.IsNaN ==> fp64.GreaterOrEqual(SpFpMaximum(x,y),x) && fp64.GreaterOrEqual(SpFpMaximum(x,y),y)
  {
    if x.IsNaN || fp64.Greater(x,y) || (fp64.Equal(x,y) && !x.IsNegative) then x else y }`),
  SpFpSign: helper(`function SpFpSign(x:fp64): fp64 { if x.IsNaN || x.IsZero then x else if x.IsNegative then -1.0 else 1.0 }`),
  SpFpRound: helper(`function SpFpRound(x:fp64):fp64 {
    if !x.IsFinite then x else
    var lo := fp64.Floor(x);
    if fp64.Equal(x,lo) then x
    else if x.IsNegative && fp64.GreaterOrEqual(x,-0.5) then -0.0
    else if fp64.Less(fp64.Sub(x,lo),0.5) then lo else fp64.Ceiling(x) }`),
}
