import { lAdd, lConst, linearConstraint, lScale, lSub, lVar, normalizeExactExpr, type LinearConstraint, type LinearExpr } from "../../check/layout/constraints"
import { cssExactNumber } from "./scalar"
import { cssWide, invalid, unknown, unset, valueOf, type Reading } from "./cascade"
import { cssText, isIdent, isSymbol, matchingEnd, splitCss, trimCss, type CssToken } from "./syntax"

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

const subtractLengths = (a: CssLength, b: CssLength): CssLength | undefined =>
  paired(a, b, (left, right) => [{ expression: lSub(left.expression, right.expression), constraints: [...left.constraints, ...right.constraints] }])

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

const readDimension = (tokens: readonly CssToken[], axis: "vw" | "vh", allowPercent: boolean, refs: LengthReferences): CssLength | undefined => {
  const first = tokens[0]
  const second = tokens[1]
  if (first?.kind !== "number") return undefined
  if (tokens.length === 1 && Number(first.value) === 0) return px(0)
  if (tokens.length !== 2 || second?.gap === true) return undefined
  if (isIdent(second, "px")) {
    const magnitude = lengthNumber(first.value, 0)
    return magnitude === undefined ? undefined : px(magnitude)
  }
  const unit = second?.kind === "ident" ? second.value.toLowerCase() : undefined
  if (unit === "em" || unit === "rem" || unit === "ch") {
    const basis = refs[unit]
    const factor = lengthNumber(first.value, 0)
    return basis === undefined || factor === undefined ? undefined : [{ expression: lScale(factor, basis), constraints: [] }]
  }
  const reference = unit === "vw" || unit === "vh" ? (refs[unit] ?? lVar(unit)) : isSymbol(second, "%") && allowPercent ? (refs.percent ?? lVar(axis)) : undefined
  const factor = lengthNumber(first.value, -2)
  return reference === undefined || factor === undefined ? undefined : [{ expression: lScale(factor, reference), constraints: [] }]
}

const parseCalc = (raw: readonly CssToken[], axis: "vw" | "vh", allowPercent: boolean, depth: number, refs: LengthReferences): CssLength | undefined => {
  const tokens = trimCss(raw)
  if (depth > 18 || tokens.length === 0 || tokens.length > 1024) return undefined
  let start = 0
  let last: CssLength | undefined
  let operator: string | undefined
  for (let i = 0; i <= tokens.length; i += 1) {
    if (isSymbol(tokens[i], "(")) {
      const end = matchingEnd(tokens, i)
      if (end < 0) return undefined
      i = end
      continue
    }
    if (i !== tokens.length && !(tokens[i - 1]?.kind === "space" && tokens[i + 1]?.kind === "space" && (isSymbol(tokens[i], "+") || isSymbol(tokens[i], "-")))) continue
    const piece = readLength(trimCss(tokens.slice(start, i)), axis, allowPercent, depth + 1, refs)
    if (piece === undefined) return undefined
    last = last === undefined ? piece : operator === "+" ? addLengths(last, piece) : subtractLengths(last, piece)
    if (last === undefined) return undefined
    operator = tokens[i]?.value
    start = i + 1
  }
  return last
}

const readLength = (tokens: readonly CssToken[], axis: "vw" | "vh", allowPercent: boolean, depth: number, refs: LengthReferences): CssLength | undefined => {
  const dimension = readDimension(tokens, axis, allowPercent, refs)
  if (dimension !== undefined) return dimension
  if (depth > 18 || tokens.length > 1024) return undefined
  if (isSymbol(tokens[0], "(") && matchingEnd(tokens, 0) === tokens.length - 1) return parseCalc(tokens.slice(1, -1), axis, allowPercent, depth + 1, refs)
  const first = tokens[0]
  if (first?.kind !== "ident" || !isSymbol(tokens[1], "(") || matchingEnd(tokens, 1) !== tokens.length - 1) return undefined
  const name = first.value.toLowerCase()
  const inside = tokens.slice(2, -1)
  if (name === "calc") return parseCalc(inside, axis, allowPercent, depth + 1, refs)
  if (name !== "min" && name !== "max" && name !== "clamp") return undefined
  const args = splitCss(inside, (token) => isSymbol(token, ",")).map((entry) => parseCalc(entry, axis, allowPercent, depth + 1, refs))
  const firstArg = args[0]
  if (args.some((item) => item === undefined) || firstArg === undefined) return undefined
  if (name === "clamp") {
    if (args.length !== 3) return undefined
    const maxOperand = boundLength(args[1]!, args[2]!, "min")
    return maxOperand === undefined ? undefined : boundLength(firstArg, maxOperand, "max")
  }
  return args.slice(1).reduce<CssLength | undefined>((acc, next) => (acc === undefined ? undefined : boundLength(acc, next!, name)), firstArg)
}

export const cssLength = (tokens: readonly CssToken[], axis: "vw" | "vh", allowPercent: boolean, nonnegative = false, refs: LengthReferences = {}): Reading<Measure> => {
  const wide = cssWide(tokens)
  if (wide === "initial" || wide === "unset") return unset
  if (wide !== undefined) return unknown(`length '${wide}' needs the effective parent or origin value`)
  if (tokens.length === 1 && isIdent(tokens[0], "auto")) return valueOf("auto")
  const length = readLength(tokens, axis, allowPercent, 0, refs)
  if (length !== undefined) {
    if (!nonnegative) return valueOf(length)
    if (tokens[0]?.kind === "number" && Number(tokens[0].value) < 0) return invalid
    const clamped = boundLength(length, px(0), "max")
    return clamped === undefined ? unknown("clamping the used length exceeds the geometry case limit") : valueOf(clamped)
  }
  if (tokens.length === 1 && tokens[0]?.kind === "number") return invalid
  return unknown(`length '${cssText(tokens)}' is outside the supported CSS geometry model`)
}
