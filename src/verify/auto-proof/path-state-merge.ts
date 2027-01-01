// Type inspection and branch-merge helpers for auto-proof path-sensitive state.
import { unwrapExpr, type TsExpression, type TsModule, type TsStatement } from "../ast-utils"
import type { PathState } from "./path-state"
import { createSmtEnv, exprToSmt, isPredFormula, isPureSmt, symKey, type SmtSort } from "./smt-encode"

export const pushSmtCond = (ts: TsModule, state: PathState, expr: TsExpression, truthy: boolean): void => {
  if (!isPureSmt(ts, expr)) return
  const env = createSmtEnv(state.knownCollections, state.smtTypes)
  const f = exprToSmt(ts, expr, env)
  if (!isPredFormula(f)) {
    if (f !== undefined && env.vars.has(f) && env.types.get(f) === "Bool") {
      state.smtConds.push(truthy ? f : `(not ${f})`)
      for (const v of env.vars) state.smtVars.set(v, env.rev.get(v) ?? v)
      for (const [k, s] of env.types) state.smtTypes.set(k, s)
    }
    return
  }
  state.smtConds.push(truthy ? f : `(not ${f})`)
  for (const v of env.vars) state.smtVars.set(v, env.rev.get(v) ?? v)
  for (const l of env.lengths) state.smtLengths.add(l)
  for (const [k, s] of env.types) {
    if (state.smtTypes.get(k) !== "Real") state.smtTypes.set(k, s)
  }
}

export const applyOrMinLength = (ts: TsModule, u: import("typescript").BinaryExpression, state: PathState, onMinLen: (st: PathState, lk: string, minLen: number) => void): void => {
  const extract = (expr: TsExpression): { readonly arr: string; readonly min: number } | undefined => {
    const e = unwrapExpr(ts, expr)
    if (!ts.isBinaryExpression(e)) return undefined
    const lk = symKey(ts, e.left)
    const r = unwrapExpr(ts, e.right)
    if (lk === undefined || !lk.endsWith(".length") || !ts.isNumericLiteral(r)) return undefined
    const n = Number(r.text)
    const op = e.operatorToken.kind
    if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.GreaterThanEqualsToken) {
      return { arr: lk.slice(0, -7), min: n }
    }
    if (op === ts.SyntaxKind.GreaterThanToken) return { arr: lk.slice(0, -7), min: n + 1 }
    return undefined
  }
  const l = extract(u.left)
  const r = extract(u.right)
  if (l !== undefined && r !== undefined && l.arr === r.arr && Math.min(l.min, r.min) > 0) {
    onMinLen(state, `${l.arr}.length`, Math.min(l.min, r.min))
  }
}

export const nullableType = (ts: TsModule, t: import("typescript").TypeNode | undefined): { readonly null: boolean; readonly undef: boolean } => {
  if (t === undefined) return { null: false, undef: false }
  if (t.kind === ts.SyntaxKind.NullKeyword) return { null: true, undef: false }
  if (t.kind === ts.SyntaxKind.UndefinedKeyword) return { null: false, undef: true }
  if (ts.isLiteralTypeNode(t) && t.literal.kind === ts.SyntaxKind.NullKeyword) return { null: true, undef: false }
  if (ts.isParenthesizedTypeNode(t)) return nullableType(ts, t.type)
  if (!ts.isUnionTypeNode(t)) return { null: false, undef: false }
  return t.types.reduce<{ readonly null: boolean; readonly undef: boolean }>(
    (acc, m) => {
      const s = nullableType(ts, m)
      return { null: acc.null || s.null, undef: acc.undef || s.undef }
    },
    { null: false, undef: false }
  )
}

const COLLECTION_TYPE_RE =
  /^(?:Array|ReadonlyArray|Map|Set|Uint8Array|Int8Array|Uint8ClampedArray|Int16Array|Uint16Array|Int32Array|Uint32Array|Float32Array|Float64Array|BigInt64Array|BigUint64Array)$/

export const isCollectionType = (ts: TsModule, t: import("typescript").TypeNode | undefined): boolean => {
  if (t === undefined) return false
  if (ts.isArrayTypeNode(t) || ts.isTupleTypeNode(t) || t.kind === ts.SyntaxKind.StringKeyword) return true
  if (ts.isParenthesizedTypeNode(t)) return isCollectionType(ts, t.type)
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) return isCollectionType(ts, t.type)
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName)) return COLLECTION_TYPE_RE.test(t.typeName.text)
  if (ts.isUnionTypeNode(t)) {
    const nonNull = t.types.filter((m) => m.kind !== ts.SyntaxKind.NullKeyword && m.kind !== ts.SyntaxKind.UndefinedKeyword)
    return nonNull.length > 0 && nonNull.every((m) => isCollectionType(ts, m))
  }
  return false
}

export const extractSmtSort = (ts: TsModule, t: import("typescript").TypeNode | undefined): SmtSort | undefined => {
  if (t === undefined) return undefined
  if (t.kind === ts.SyntaxKind.BooleanKeyword) return "Bool"
  if (ts.isParenthesizedTypeNode(t)) return extractSmtSort(ts, t.type)
  return undefined
}

export const extractOptionalProps = (ts: TsModule, t: import("typescript").TypeNode | undefined): Set<string> => {
  const out = new Set<string>()
  if (t === undefined) return out
  if (ts.isParenthesizedTypeNode(t)) return extractOptionalProps(ts, t.type)
  if (ts.isTypeLiteralNode(t)) {
    for (const m of t.members) {
      if (ts.isPropertySignature(m) && m.questionToken !== undefined && ts.isIdentifier(m.name)) {
        out.add(m.name.text)
      }
    }
  }
  return out
}

export const stmtExits = (ts: TsModule, stmt: TsStatement): boolean => {
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt) || ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) return true
  if (ts.isBlock(stmt)) return stmt.statements.some((s) => stmtExits(ts, s))
  return ts.isIfStatement(stmt) && stmt.elseStatement !== undefined && stmtExits(ts, stmt.thenStatement) && stmtExits(ts, stmt.elseStatement)
}

const intersectSets = (a: ReadonlySet<string>, b: ReadonlySet<string>): Set<string> => {
  const out = new Set<string>()
  for (const k of a) if (b.has(k)) out.add(k)
  return out
}

export const mergeBranchInto = (target: PathState, a: PathState, b: PathState): void => {
  for (const [k, v] of [...target.consts]) {
    if (a.consts.get(k) !== v || b.consts.get(k) !== v) target.consts.delete(k)
  }
  const newLens = new Map<string, number>()
  for (const [k, av] of a.arrayLengths) {
    if (b.arrayLengths.get(k) === av) newLens.set(k, av)
  }
  target.arrayLengths.clear()
  for (const [k, v] of newLens) target.arrayLengths.set(k, v)

  const newMins = new Map<string, number>()
  for (const [k, av] of a.minLengths) {
    const bv = b.minLengths.get(k)
    if (bv !== undefined && Math.min(av, bv) > 0) newMins.set(k, Math.min(av, bv))
  }
  target.minLengths.clear()
  for (const [k, v] of newMins) target.minLengths.set(k, v)

  const mergedNull = new Set([...a.nullMaybe, ...b.nullMaybe])
  const mergedUndef = new Set([...a.undefMaybe, ...b.undefMaybe])
  const mergedNonNull = intersectSets(a.nonNull, b.nonNull)
  for (const k of mergedNull) mergedNonNull.delete(k)
  for (const k of mergedUndef) mergedNonNull.delete(k)
  target.nullMaybe.clear()
  for (const k of mergedNull) target.nullMaybe.add(k)
  target.undefMaybe.clear()
  for (const k of mergedUndef) target.undefMaybe.add(k)
  target.nonNull.clear()
  for (const k of mergedNonNull) target.nonNull.add(k)

  const mergedMaybeZero = new Set([...a.maybeZero, ...b.maybeZero])
  const mergedNonZero = intersectSets(a.nonZero, b.nonZero)
  for (const k of mergedMaybeZero) mergedNonZero.delete(k)
  target.maybeZero.clear()
  for (const k of mergedMaybeZero) target.maybeZero.add(k)
  target.nonZero.clear()
  for (const k of mergedNonZero) target.nonZero.add(k)

  const mergedPossEmpty = new Set([...a.possiblyEmpty, ...b.possiblyEmpty])
  const mergedNonEmpty = intersectSets(a.nonEmpty, b.nonEmpty)
  for (const k of mergedPossEmpty) mergedNonEmpty.delete(k)
  target.possiblyEmpty.clear()
  for (const k of mergedPossEmpty) target.possiblyEmpty.add(k)
  target.nonEmpty.clear()
  for (const k of mergedNonEmpty) target.nonEmpty.add(k)

  const mergedKeys = intersectSets(a.hasKeys, b.hasKeys)
  target.hasKeys.clear()
  for (const k of mergedKeys) target.hasKeys.add(k)

  const mergedRegex = intersectSets(a.regexMatches, b.regexMatches)
  target.regexMatches.clear()
  for (const k of mergedRegex) target.regexMatches.add(k)

  for (const [k, v] of [...target.groupByKeys]) {
    const av = a.groupByKeys.get(k)
    const bv = b.groupByKeys.get(k)
    if (av === undefined || bv === undefined || av.source !== v.source || bv.source !== v.source || av.keyProp !== v.keyProp || bv.keyProp !== v.keyProp) {
      target.groupByKeys.delete(k)
    }
  }

  for (const [k, v] of [...target.aliases]) {
    if (a.aliases.get(k) !== v || b.aliases.get(k) !== v) target.aliases.delete(k)
  }

  for (const [k, v] of [...target.affine]) {
    const av = a.affine.get(k)
    const bv = b.affine.get(k)
    if (av === undefined || bv === undefined || av.base !== v.base || av.offset !== v.offset || bv.base !== v.base || bv.offset !== v.offset) {
      target.affine.delete(k)
    }
  }

  const mergedMinNums = new Map<string, number>()
  for (const [k, av] of a.minNums) {
    const bv = b.minNums.get(k)
    if (bv !== undefined) mergedMinNums.set(k, Math.min(av, bv))
  }
  target.minNums.clear()
  for (const [k, v] of mergedMinNums) target.minNums.set(k, v)

  const mergedMaxNums = new Map<string, number>()
  for (const [k, av] of a.maxNums) {
    const bv = b.maxNums.get(k)
    if (bv !== undefined) mergedMaxNums.set(k, Math.max(av, bv))
  }
  target.maxNums.clear()
  for (const [k, v] of mergedMaxNums) target.maxNums.set(k, v)
}
