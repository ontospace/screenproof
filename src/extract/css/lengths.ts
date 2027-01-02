import type { CalcFor_DimensionPercentageFor_LengthValue, CalcFor_Length, DimensionPercentageFor_LengthValue } from "lightningcss"
import { typedValue } from "../../lang/css/declaration"
import { authoredNumbers, typedNumbers, type AuthoredNumbers } from "../../lang/css/math"
import { lAdd, lConst, linearConstraint, lScale, lSub, lVar, normalizeExactExpr, type LinearConstraint, type LinearExpr } from "../../check/layout/constraints"
import { cssExactNumber } from "./scalar"
import { cssWide, invalid, unknown, unset, valueOf, type Reading } from "./cascade"
import { cssText, isIdent, type CssToken } from "./syntax"

export interface LengthPiece {
  readonly expression: LinearExpr
  readonly constraints: readonly LinearConstraint[]
}

export type CssLength = readonly LengthPiece[]
type Measure = CssLength | "auto"

export interface LengthReferences {
  readonly percent?: LinearExpr
  readonly vw?: LinearExpr
  readonly vh?: LinearExpr
  readonly em?: LinearExpr
  readonly rem?: LinearExpr
  readonly ch?: LinearExpr
}

export const px = (n: number): CssLength => [{ expression: lConst(n), constraints: [] }]
export const geometryCap = 32
const lengthNumber = (raw: string, shift: number): number | undefined => cssExactNumber(raw, shift, 1e9)

const paired = (first: CssLength, second: CssLength, combine: (a: LengthPiece, b: LengthPiece) => readonly LengthPiece[]): CssLength | undefined => {
  if (first.length * second.length > geometryCap) return undefined
  const result = first.flatMap((a) => second.flatMap((b) => combine(a, b)))
  return result.length <= geometryCap ? result : undefined
}

export const addLengths = (a: CssLength, b: CssLength): CssLength | undefined =>
  paired(a, b, (left, right) => [{ expression: lAdd(left.expression, right.expression), constraints: [...left.constraints, ...right.constraints] }])

export const boundLength = (first: CssLength, second: CssLength, mode: "min" | "max"): CssLength | undefined =>
  paired(first, second, (a, b) => {
    const { expression: aa } = a
    const { expression: bb } = b
    const prior = [...a.constraints, ...b.constraints]
    const difference = normalizeExactExpr(lSub(aa, bb))
    if (difference.coeffs.size === 0) {
      const firstWins = mode === "min" ? difference.constant[0] <= 0n : difference.constant[0] >= 0n
      return [{ expression: firstWins ? aa : bb, constraints: prior }]
    }
    return [
      { expression: aa, constraints: [...prior, linearConstraint("select_first", aa, mode === "min" ? "<=" : ">=", bb)] },
      { expression: bb, constraints: [...prior, linearConstraint("select_second", aa, mode === "min" ? ">" : "<", bb)] },
    ]
  })

const scaledUnit = (lexeme: string, unit: string, axis: "vw" | "vh", allowPercent: boolean, refs: LengthReferences): CssLength | undefined => {
  if (unit === "px") {
    const magnitude = lengthNumber(lexeme, 0)
    return magnitude === undefined ? undefined : px(magnitude)
  }
  const relative = unit === "em" || unit === "rem" || unit === "ch"
  const basis = relative ? refs[unit] : unit === "vw" || unit === "vh" ? (refs[unit] ?? lVar(unit)) : unit === "%" && allowPercent ? (refs.percent ?? lVar(axis)) : undefined
  const factor = lengthNumber(lexeme, relative ? 0 : -2)
  return basis === undefined || factor === undefined ? undefined : [{ expression: lScale(factor, basis), constraints: [] }]
}

/** One number token and its unit already carry the exact authored decimal. */
const readDimension = (tokens: readonly CssToken[], axis: "vw" | "vh", allowPercent: boolean, refs: LengthReferences): CssLength | undefined => {
  const [first, second] = tokens
  if (first?.kind !== "number") return undefined
  if (tokens.length === 1 && Number(first.value) === 0) return px(0)
  return tokens.length !== 2 || second?.gap === true || second === undefined ? undefined : scaledUnit(first.value, second.value.toLowerCase(), axis, allowPercent, refs)
}

type TypedLength = DimensionPercentageFor_LengthValue
type TypedMath = CalcFor_DimensionPercentageFor_LengthValue | CalcFor_Length

export interface LengthContext {
  readonly axis: "vw" | "vh"
  readonly allowPercent: boolean
  readonly refs: LengthReferences
  readonly numbers: AuthoredNumbers
}

const typedDimension = (value: number, unit: string, { axis, allowPercent, refs, numbers }: LengthContext): CssLength | undefined => {
  const lexeme = numbers.decimal(value, unit)
  return lexeme === undefined ? undefined : scaledUnit(lexeme, unit, axis, allowPercent, refs)
}

const typedMath = (math: TypedMath, context: LengthContext): CssLength | undefined => {
  const fold = (items: readonly TypedMath[], combine: (a: CssLength, b: CssLength) => CssLength | undefined): CssLength | undefined => {
    const [first, ...rest] = items.map((item) => typedMath(item, context))
    return rest.reduce((sum, item) => (sum === undefined || item === undefined ? undefined : combine(sum, item)), first)
  }
  switch (math.type) {
    case "value":
      return "type" in math.value ? typedLength(math.value as TypedLength, context) : undefined
    case "sum":
      return fold(math.value, addLengths)
    case "product": {
      const lexeme = context.numbers.decimal(math.value[0], "")
      const factor = lexeme === undefined ? undefined : lengthNumber(lexeme, 0)
      const operand = typedMath(math.value[1], context)
      return factor === undefined ? undefined : operand?.map((piece) => ({ ...piece, expression: lScale(factor, piece.expression) }))
    }
    case "function": {
      const call = math.value
      if (call.type === "calc") return typedMath(call.value, context)
      if (call.type === "min" || call.type === "max") return fold(call.value, (a, b) => boundLength(a, b, call.type as "min" | "max"))
      if (call.type !== "clamp") return undefined
      const [low, center, high] = call.value.map((item) => typedMath(item, context))
      const capped = center === undefined || high === undefined ? undefined : boundLength(center, high, "min")
      return low === undefined || capped === undefined ? undefined : boundLength(low, capped, "max")
    }
    default:
      return undefined
  }
}

/** Lower a typed length or percentage with the exact numbers of its component values. */
export const typedLength = (length: TypedLength, context: LengthContext): CssLength | undefined => {
  if (length.type === "dimension") return length.value.value === 0 ? px(0) : typedDimension(length.value.value, length.value.unit, context)
  return length.type === "percentage" ? typedDimension(length.value, "%", context) : typedMath(length.value, context)
}

const readLength = (tokens: readonly CssToken[], axis: "vw" | "vh", allowPercent: boolean, refs: LengthReferences): CssLength | undefined => {
  const dimension = readDimension(tokens, axis, allowPercent, refs)
  if (dimension !== undefined || tokens.length > 1024 || tokens[0]?.kind !== "ident") return dimension
  const typed = typedValue("margin-left", cssText(tokens))
  return typed?.type === "length-percentage" ? typedLength(typed.value, { axis, allowPercent, refs, numbers: authoredNumbers(tokens, typedNumbers(typed.value)) }) : undefined
}

export const cssLength = (tokens: readonly CssToken[], axis: "vw" | "vh", allowPercent: boolean, nonnegative = false, refs: LengthReferences = {}): Reading<Measure> => {
  const wide = cssWide(tokens)
  if (wide === "initial" || wide === "unset") return unset
  if (wide !== undefined) return unknown(`length '${wide}' needs the effective parent or origin value`)
  if (tokens.length === 1 && isIdent(tokens[0], "auto")) return valueOf("auto")
  const length = readLength(tokens, axis, allowPercent, refs)
  if (length !== undefined) {
    if (!nonnegative) return valueOf(length)
    if (tokens[0]?.kind === "number" && Number(tokens[0].value) < 0) return invalid
    const clamped = boundLength(length, px(0), "max")
    return clamped === undefined ? unknown("clamping the used length exceeds the geometry case limit") : valueOf(clamped)
  }
  if (tokens.length === 1 && tokens[0]?.kind === "number") return invalid
  return unknown(`length '${cssText(tokens)}' is outside the supported CSS geometry model`)
}
