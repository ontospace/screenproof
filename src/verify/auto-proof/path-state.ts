// Path-sensitive abstract state tracking for auto-proof safety verification.
import { unwrapExpr, type TsExpression, type TsModule, type TsStatement } from "../ast-utils"
import { exprToSmt, isPredFormula, isPureSmt, symKey, type SmtEnv } from "./smt-encode"

export interface PathState {
  readonly consts: Map<string, number | string | boolean | null | undefined>
  readonly nonZero: Set<string>
  readonly maybeZero: Set<string>
  readonly nullMaybe: Set<string>
  readonly undefMaybe: Set<string>
  readonly nonNull: Set<string>
  readonly hasKeys: Set<string>
  readonly nonEmpty: Set<string>
  readonly possiblyEmpty: Set<string>
  readonly arrayLengths: Map<string, number>
  readonly minLengths: Map<string, number>
  readonly regexMatches: Set<string>
  readonly smtConds: string[]
  readonly smtVars: Map<string, string>
  readonly smtLengths: Set<string>
  readonly ltBounds: Map<string, Set<string>>
  readonly leBounds: Map<string, Set<string>>
  readonly unreachable: boolean
}

export const emptyState = (): PathState => ({
  consts: new Map(),
  nonZero: new Set(),
  maybeZero: new Set(),
  nullMaybe: new Set(),
  undefMaybe: new Set(),
  nonNull: new Set(),
  hasKeys: new Set(),
  nonEmpty: new Set(),
  possiblyEmpty: new Set(),
  arrayLengths: new Map(),
  minLengths: new Map(),
  regexMatches: new Set(),
  smtConds: [],
  smtVars: new Map(),
  smtLengths: new Set(),
  ltBounds: new Map(),
  leBounds: new Map(),
  unreachable: false,
})

export const cloneState = (s: PathState): PathState => ({
  consts: new Map(s.consts),
  nonZero: new Set(s.nonZero),
  maybeZero: new Set(s.maybeZero),
  nullMaybe: new Set(s.nullMaybe),
  undefMaybe: new Set(s.undefMaybe),
  nonNull: new Set(s.nonNull),
  hasKeys: new Set(s.hasKeys),
  nonEmpty: new Set(s.nonEmpty),
  possiblyEmpty: new Set(s.possiblyEmpty),
  arrayLengths: new Map(s.arrayLengths),
  minLengths: new Map(s.minLengths),
  regexMatches: new Set(s.regexMatches),
  smtConds: [...s.smtConds],
  smtVars: new Map(s.smtVars),
  smtLengths: new Set(s.smtLengths),
  ltBounds: new Map([...s.ltBounds].map(([k, v]) => [k, new Set(v)])),
  leBounds: new Map([...s.leBounds].map(([k, v]) => [k, new Set(v)])),
  unreachable: s.unreachable,
})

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

const addBound = (map: Map<string, Set<string>>, k: string, v: string): void => {
  const s = map.get(k) ?? new Set<string>()
  s.add(v)
  map.set(k, s)
}

const markNonEmpty = (state: PathState, lk: string): void => {
  if (!lk.endsWith(".length")) return
  state.nonEmpty.add(lk.slice(0, -7))
  state.possiblyEmpty.delete(lk.slice(0, -7))
}

const markMaybeEmpty = (state: PathState, lk: string, force: boolean): void => {
  if (!lk.endsWith(".length")) return
  const arr = lk.slice(0, -7)
  if (force || !state.nonEmpty.has(arr)) {
    state.possiblyEmpty.add(arr)
    if (force) state.nonEmpty.delete(arr)
  }
}

const pushSmtCond = (ts: TsModule, state: PathState, expr: TsExpression, truthy: boolean): void => {
  if (!isPureSmt(ts, expr)) return
  const env: SmtEnv = { vars: new Set(), rev: new Map(), lengths: new Set() }
  const f = exprToSmt(ts, expr, env)
  if (!isPredFormula(f)) return
  state.smtConds.push(truthy ? f : `(not ${f})`)
  for (const v of env.vars) state.smtVars.set(v, env.rev.get(v) ?? v)
  for (const l of env.lengths) state.smtLengths.add(l)
}

const setMinLength = (state: PathState, lk: string, minLen: number): void => {
  if (!lk.endsWith(".length") || !Number.isFinite(minLen) || minLen <= 0) return
  const arr = lk.slice(0, -7)
  const prev = state.minLengths.get(arr) ?? 0
  if (minLen > prev) state.minLengths.set(arr, minLen)
  const knownLen = state.arrayLengths.get(arr)
  if (knownLen !== undefined && knownLen < minLen) state.arrayLengths.delete(arr)
  state.nonEmpty.add(arr)
  state.possiblyEmpty.delete(arr)
}

const applyOrMinLength = (ts: TsModule, u: import("typescript").BinaryExpression, state: PathState): void => {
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
    setMinLength(state, `${l.arr}.length`, Math.min(l.min, r.min))
  }
}

const applyBinaryGuard = (ts: TsModule, u: import("typescript").BinaryExpression, state: PathState, truthy: boolean): void => {
  const op = u.operatorToken.kind
  if ((truthy && op === ts.SyntaxKind.AmpersandAmpersandToken) || (!truthy && op === ts.SyntaxKind.BarBarToken)) {
    applyGuard(ts, u.left, state, truthy)
    applyGuard(ts, u.right, state, truthy)
    return
  }
  if (truthy && op === ts.SyntaxKind.BarBarToken) {
    applyOrMinLength(ts, u, state)
    return
  }
  const lk = symKey(ts, u.left)
  const rk = symKey(ts, u.right)
  const rLit = unwrapExpr(ts, u.right)
  const isNull = rLit.kind === ts.SyntaxKind.NullKeyword
  const isUndef = ts.isIdentifier(rLit) && rLit.text === "undefined"
  const rNum = ts.isNumericLiteral(rLit) ? Number(rLit.text) : undefined
  const isZ = rNum === 0
  if (lk !== undefined) {
    const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    const loose = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    if ((truthy && isNeq) || (!truthy && isEq)) {
      if (isNull) {
        state.nullMaybe.delete(lk)
        if (loose) state.undefMaybe.delete(lk)
        if (loose || !state.undefMaybe.has(lk)) state.nonNull.add(lk)
      } else if (isUndef) {
        state.undefMaybe.delete(lk)
        if (loose) state.nullMaybe.delete(lk)
        if (loose || !state.nullMaybe.has(lk)) state.nonNull.add(lk)
      } else if (isZ) {
        state.nonZero.add(lk)
        state.maybeZero.delete(lk)
        markNonEmpty(state, lk)
        setMinLength(state, lk, 1)
      }
    } else if ((truthy && isEq) || (!truthy && isNeq)) {
      if (isZ) {
        state.maybeZero.add(lk)
        state.nonZero.delete(lk)
        markMaybeEmpty(state, lk, true)
      } else if (isNull) state.nullMaybe.add(lk)
      else if (isUndef) state.undefMaybe.add(lk)
      else if (rNum !== undefined && rNum > 0) setMinLength(state, lk, rNum)
    } else if (truthy && isZ && (op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.LessThanToken)) {
      state.nonZero.add(lk)
      state.maybeZero.delete(lk)
      if (op === ts.SyntaxKind.GreaterThanToken) {
        markNonEmpty(state, lk)
        setMinLength(state, lk, 1)
      }
    } else if (truthy && rNum !== undefined && rNum > 0 && op === ts.SyntaxKind.GreaterThanToken) {
      setMinLength(state, lk, rNum + 1)
    } else if ((truthy && op === ts.SyntaxKind.GreaterThanEqualsToken) || (!truthy && op === ts.SyntaxKind.LessThanToken)) {
      if (rNum !== undefined && rNum > 0) setMinLength(state, lk, rNum)
      else if (isZ && !state.nonZero.has(lk)) state.maybeZero.add(lk)
    } else if (truthy && isZ && op === ts.SyntaxKind.LessThanEqualsToken) {
      if (!state.nonZero.has(lk)) state.maybeZero.add(lk)
      markMaybeEmpty(state, lk, true)
    }
    if (truthy && rk !== undefined && op === ts.SyntaxKind.LessThanToken) addBound(state.ltBounds, lk, rk)
    if (truthy && rk !== undefined && op === ts.SyntaxKind.LessThanEqualsToken) addBound(state.leBounds, lk, rk)
  }
  pushSmtCond(ts, state, u, truthy)
}

export const applyGuard = (ts: TsModule, cond: TsExpression, state: PathState, truthy: boolean): void => {
  const u = unwrapExpr(ts, cond)
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
    applyGuard(ts, u.operand, state, !truthy)
    return
  }
  if (ts.isBinaryExpression(u)) {
    applyBinaryGuard(ts, u, state, truthy)
    return
  }
  if (!truthy) return
  const k = symKey(ts, u)
  if (k !== undefined) {
    state.nonNull.add(k)
    state.nullMaybe.delete(k)
    state.undefMaybe.delete(k)
    state.nonZero.add(k)
    state.maybeZero.delete(k)
  } else if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression)) {
    const mapName = symKey(ts, u.expression.expression)
    const m = u.expression.name.text
    if (mapName !== undefined && m === "has" && u.arguments.length === 1) state.hasKeys.add(`${mapName}::${u.arguments[0]!.getText()}`)
    else if (mapName !== undefined && m === "some") setMinLength(state, `${mapName}.length`, 1)
  }
}

export const stmtExits = (ts: TsModule, stmt: TsStatement): boolean => {
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt) || ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) return true
  if (ts.isBlock(stmt)) return stmt.statements.some((s) => stmtExits(ts, s))
  return ts.isIfStatement(stmt) && stmt.elseStatement !== undefined && stmtExits(ts, stmt.thenStatement) && stmtExits(ts, stmt.elseStatement)
}

export const addFactStr = (ts: TsModule, state: PathState, raw: string): void => {
  const st = ts.createSourceFile("__f.ts", `if (${raw}) {}`, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS).statements[0]
  if (st !== undefined && ts.isIfStatement(st)) applyGuard(ts, st.expression, state, true)
}

export const mergeBranchInto = (target: PathState, a: PathState, b: PathState): void => {
  for (const [k, v] of [...target.consts]) {
    const av = a.consts.get(k)
    const bv = b.consts.get(k)
    if (av !== v || bv !== v) target.consts.delete(k)
  }
  for (const [k, v] of [...target.arrayLengths]) {
    const av = a.arrayLengths.get(k)
    const bv = b.arrayLengths.get(k)
    if (av !== v || bv !== v) target.arrayLengths.delete(k)
  }
  for (const k of a.maybeZero) {
    target.maybeZero.add(k)
    target.nonZero.delete(k)
  }
  for (const k of b.maybeZero) {
    target.maybeZero.add(k)
    target.nonZero.delete(k)
  }
  for (const k of a.possiblyEmpty) {
    target.possiblyEmpty.add(k)
    target.nonEmpty.delete(k)
  }
  for (const k of b.possiblyEmpty) {
    target.possiblyEmpty.add(k)
    target.nonEmpty.delete(k)
  }
}
