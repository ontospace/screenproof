import { childrenOf as kidsOf } from "./ir-children"
// Route fraction, NaN, remainder, rounding and range-sensitive operations through Float64 lowering.
import type { IrExpr } from "./types"

type IntRange = readonly [bigint, bigint]
const INT_ROUND_HELPERS = new Set(["MathFloor", "MathCeil", "MathTrunc", "MathRound"])

const keyOf = (e: IrExpr): string | undefined => {
  if (e.kind === "int") return `n:${e.value}`
  if (e.kind === "real") return `r:${e.raw ?? e.value}`
  if (e.kind === "var") return `v:${e.name}`
  if (e.kind === "result") return "result"
  if (e.kind === "field") {
    const t = keyOf(e.target)
    return t !== undefined ? `f:${t}.${e.field}` : undefined
  }
  if (e.kind === "index") {
    const t = keyOf(e.target)
    const i = keyOf(e.index)
    return t !== undefined && i !== undefined ? `i:${t}[${i}]` : undefined
  }
  return undefined
}

const litNum = (e: IrExpr): number | undefined => {
  if (e.kind === "int" || e.kind === "real") return e.value
  if (e.kind === "unop" && e.op === "-") {
    const inner = litNum(e.expr)
    return inner !== undefined ? -inner : undefined
  }
  return undefined
}

const FLIP_CMP: Readonly<Record<string, string>> = { "<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!=" }

const cmpOf = (e: IrExpr): { readonly key: string; readonly op: string; readonly val: number } | undefined => {
  if (e.kind !== "binop") return undefined
  if (e.op !== "<" && e.op !== "<=" && e.op !== ">" && e.op !== ">=" && e.op !== "==" && e.op !== "!=") return undefined
  const rk = litNum(e.right)
  const lk = litNum(e.left)
  const leftKey = keyOf(e.left)
  if (leftKey !== undefined && rk !== undefined) return { key: leftKey, op: e.op, val: rk }
  const rightKey = keyOf(e.right)
  if (rightKey !== undefined && lk !== undefined) return { key: rightKey, op: FLIP_CMP[e.op]!, val: lk }
  return undefined
}

const flattenOp = (e: IrExpr, op: "&&" | "||", out: IrExpr[]): void => {
  if (e.kind === "binop" && e.op === op) {
    flattenOp(e.left, op, out)
    flattenOp(e.right, op, out)
  } else {
    out.push(e)
  }
}

const isProvenIntKey = (key: string, safeRanges: ReadonlyMap<string, IntRange>): boolean => (key.startsWith("v:") ? safeRanges.has(key.slice(2)) : false)

const hasFiniteBounds = (key: string, reqs: readonly IrExpr[], safeRanges: ReadonlyMap<string, IntRange>): boolean => {
  if (isProvenIntKey(key, safeRanges)) return true
  const cs: IrExpr[] = []
  for (const r of reqs) flattenOp(r, "&&", cs)
  let hasLo = false
  let hasHi = false
  for (const c of cs) {
    const info = cmpOf(c)
    if (info === undefined || info.key !== key) continue
    if (info.op === "==" && Number.isFinite(info.val)) return true
    if ((info.op === ">=" || info.op === ">") && Number.isFinite(info.val)) hasLo = true
    if ((info.op === "<=" || info.op === "<") && Number.isFinite(info.val)) hasHi = true
  }
  return hasLo && hasHi
}

const isSafeIntExpr = (e: IrExpr, safeRanges: ReadonlyMap<string, IntRange>, safeRangeOf: (x: IrExpr, env: ReadonlyMap<string, IntRange>) => IntRange | undefined): boolean =>
  safeRangeOf(e, safeRanges) !== undefined

const substResult = (e: IrExpr, bodyExpr: IrExpr): IrExpr => {
  if (e.kind === "result") return bodyExpr
  if (e.kind === "binop") return { ...e, left: substResult(e.left, bodyExpr), right: substResult(e.right, bodyExpr) }
  if (e.kind === "unop") return { ...e, expr: substResult(e.expr, bodyExpr) }
  if (e.kind === "ternary") return { ...e, cond: substResult(e.cond, bodyExpr), thenExpr: substResult(e.thenExpr, bodyExpr), elseExpr: substResult(e.elseExpr, bodyExpr) }
  if (e.kind === "call") return { ...e, args: e.args.map((a) => substResult(a, bodyExpr)) }
  return e
}

const isNumLit = (x: IrExpr): boolean => x.kind === "int" || x.kind === "real" || (x.kind === "unop" && x.op === "-" && isNumLit(x.expr))
const isPureConstArith = (x: IrExpr): boolean =>
  isNumLit(x) || (x.kind === "binop" && (x.op === "+" || x.op === "-" || x.op === "*" || x.op === "/") && isPureConstArith(x.left) && isPureConstArith(x.right))

const isSafeIntDivArg = (e: IrExpr, safeRanges: ReadonlyMap<string, IntRange>, safeRangeOf: (x: IrExpr, env: ReadonlyMap<string, IntRange>) => IntRange | undefined): boolean =>
  e.kind === "binop" && e.op === "/" && isSafeIntExpr(e.left, safeRanges, safeRangeOf) && isSafeIntExpr(e.right, safeRanges, safeRangeOf)

export interface ExtraJsNumberCtx {
  readonly numericVars: ReadonlySet<string>
  readonly explicitIntVars: ReadonlySet<string>
  readonly safeRanges: ReadonlyMap<string, IntRange>
  readonly safeRangeOf: (e: IrExpr, env: ReadonlyMap<string, IntRange>) => IntRange | undefined
  readonly reqs: readonly IrExpr[]
  readonly enss: readonly IrExpr[]
  readonly bodyExprs: readonly IrExpr[]
  readonly bodyExpr?: IrExpr
  readonly addNote: (key: string, reason: string) => void
}

/** Detect JS Float64/NaN/fraction/rounding/remainder/IsSafeInt/large-constant issues missed by pure integer Dafny lowering. */
export const detectExtraJsNumberIssues = (ctx: ExtraJsNumberCtx): void => {
  const { safeRanges, safeRangeOf, reqs, enss, bodyExprs, bodyExpr, addNote } = ctx

  const checkDisjAndConj = (e: IrExpr, isReq: boolean): void => {
    if (e.kind === "binop" && e.op === "||") {
      const ds: IrExpr[] = []
      flattenOp(e, "||", ds)
      const byKey = new Map<string, { op: string; val: number }[]>()
      for (const d of ds) {
        const c = cmpOf(d)
        if (c === undefined) continue
        const list = byKey.get(c.key) ?? []
        list.push({ op: c.op, val: c.val })
        byKey.set(c.key, list)
      }
      for (const [key, list] of byKey) {
        if (list.length < 2 || isProvenIntKey(key, safeRanges)) continue
        const hasLt = list.some((c) => c.op === "<" || c.op === "<=")
        const hasGt = list.some((c) => c.op === ">" || c.op === ">=")
        const hasEq = list.some((c) => c.op === "==")
        if ((hasLt && hasGt) || (hasEq && (hasLt || hasGt))) {
          addNote(
            `nan-or-frac-disj-${key}`,
            `Numeric disjunction on "${key}" fails for NaN or fractional IEEE-754 Float64 values unless proven safe integer; route through IEEE-754 Float64 verification.`
          )
        }
      }
    }
    if (e.kind === "binop" && e.op === "&&") {
      const cs: IrExpr[] = []
      flattenOp(e, "&&", cs)
      const byKey = new Map<string, { op: string; val: number }[]>()
      for (const c of cs) {
        const info = cmpOf(c)
        if (info === undefined) continue
        const list = byKey.get(info.key) ?? []
        list.push({ op: info.op, val: info.val })
        byKey.set(info.key, list)
      }
      for (const [key, list] of byKey) {
        if (list.length < 2 || isProvenIntKey(key, safeRanges)) continue
        const strictLos = list.filter((c) => c.op === ">")
        const strictHis = list.filter((c) => c.op === "<")
        if (strictLos.some((lo) => strictHis.some((hi) => hi.val > lo.val && hi.val - lo.val <= 1))) {
          addNote(
            `frac-open-interval-${key}`,
            isReq
              ? `Precondition on "${key}" admits fractional IEEE-754 Float64 values inside an open interval; cannot soundly lower to mathematical int.`
              : `Open-interval check on "${key}" can be true for fractional IEEE-754 Float64 values; route through IEEE-754 Float64 verification.`
          )
        }
      }
    }
  }

  const checkExpr = (e: IrExpr, inBody: boolean): void => {
    if (e.kind === "binop" && (e.op === "+" || e.op === "-" || e.op === "*" || e.op === "/")) {
      if (isPureConstArith(e) && !isSafeIntExpr(e, safeRanges, safeRangeOf)) {
        addNote("const-arith-unsafe", "Constant arithmetic expression exceeds IEEE-754 safe-integer range (±9007199254740991); route through IEEE-754 Float64 verification.")
      }
    }
    if (e.kind === "binop" && e.op === "%") {
      if (!isSafeIntExpr(e.left, safeRanges, safeRangeOf) || !isSafeIntExpr(e.right, safeRanges, safeRangeOf)) {
        addNote("raw-mod", "IEEE-754 remainder (%) preserves fractional parts (e.g. 0.5 % 1 === 0.5); cannot soundly lower to integer remainder.")
      }
    }
    if (e.kind === "call" && INT_ROUND_HELPERS.has(e.name) && e.args.length === 1) {
      const arg = e.args[0]!
      if (!isSafeIntExpr(arg, safeRanges, safeRangeOf) && !isSafeIntDivArg(arg, safeRanges, safeRangeOf)) {
        addNote("math-round-float-arg", `${e.name}(...) rounds fractional or overflowing IEEE-754 Float64 values; route through IEEE-754 Float64 verification.`)
      }
    }
    if (inBody && e.kind === "call" && e.name === "IsSafeInt" && e.args.length === 1) {
      const arg = e.args[0]!
      if (!isSafeIntExpr(arg, safeRanges, safeRangeOf)) {
        addNote("is-safe-int-unproven", "Number.isSafeInteger(...) returns false for fractional/NaN/Infinity IEEE-754 Float64 values; route through IEEE-754 Float64 verification.")
      }
    }
    if (e.kind === "call" && e.name === "MathAbs" && e.args.length === 1) {
      const argKey = keyOf(e.args[0]!)
      if (argKey === undefined || !hasFiniteBounds(argKey, reqs, safeRanges)) {
        if (!isSafeIntExpr(e.args[0]!, safeRanges, safeRangeOf)) {
          addNote(
            "math-abs-unbounded",
            "Math.abs(...) returns NaN for NaN inputs and overflows at extreme values; add finite bounds or route through IEEE-754 Float64 verification."
          )
        }
      }
    }
    if (e.kind === "binop" && (e.op === "==" || e.op === "!=")) {
      const lk = keyOf(e.left)
      const rk = keyOf(e.right)
      if (lk !== undefined && lk === rk && (e.left.kind === "index" || e.left.kind === "field")) {
        addNote("nan-refl-member", "IEEE-754 NaN breaks reflexivity (x === x is false) for numeric array/record elements; add a non-NaN guard.")
      }
    }
    checkDisjAndConj(e, false)
    for (const k of kidsOf(e)) checkExpr(k, inBody)
  }

  for (const r of reqs) {
    checkDisjAndConj(r, true)
    for (const k of kidsOf(r)) checkDisjAndConj(k, true)
  }
  for (const e of enss) {
    checkExpr(e, false)
    if (bodyExpr !== undefined) {
      const expanded = substResult(e, bodyExpr)
      if (expanded.kind === "binop" && (expanded.op === "==" || expanded.op === "!=")) {
        const lk = keyOf(expanded.left)
        const rk = keyOf(expanded.right)
        if (lk !== undefined && lk === rk && expanded.left.kind === "var" && ctx.numericVars.has(expanded.left.name)) {
          addNote("nan-refl-subst", "IEEE-754 NaN breaks reflexivity (NaN === NaN is false); add finite bounds or route through IEEE-754 Float64 verification.")
        }
      }
    }
  }
  for (const e of bodyExprs) checkExpr(e, true)
}
