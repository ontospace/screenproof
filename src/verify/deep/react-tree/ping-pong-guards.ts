// Guard parsing, negation, state-update extraction, and functional bailout matching for ping-pong checks.
import { unwrapExpr } from "../../ast-utils"
import { fastNodeText } from "./index"

export type TsMod = typeof import("../../../lang/ts")
export type TsNode = import("../../../lang/ts").Node
export type TsSf = import("../../../lang/ts").SourceFile
export type TsExpr = import("../../../lang/ts").Expression
export type Op = "==" | "!=" | "<" | "<=" | ">" | ">=" | "truthy" | "falsy"
export type GuardTransform = "len" | "trim" | "trimLen"
export type LiteralVal = { readonly kind: "int"; readonly value: number } | { readonly kind: "str"; readonly value: string } | { readonly kind: "bool"; readonly value: boolean }
export type GuardRhs = LiteralVal | { readonly kind: "sym"; readonly name: string }

export type Guard = {
  readonly lhs: string
  readonly op: Op
  readonly rhs?: GuardRhs
  readonly transform?: GuardTransform
}

export type StateUpd =
  | { readonly field: string; readonly kind: "int-const"; readonly value: number }
  | { readonly field: string; readonly kind: "int-delta"; readonly value: number }
  | { readonly field: string; readonly kind: "int-sym"; readonly name: string }
  | { readonly field: string; readonly kind: "str-const"; readonly value: string }
  | { readonly field: string; readonly kind: "str-append"; readonly value: string }
  | { readonly field: string; readonly kind: "str-prepend"; readonly value: string }
  | { readonly field: string; readonly kind: "str-trim" }
  | { readonly field: string; readonly kind: "bool-const"; readonly value: boolean }
  | { readonly field: string; readonly kind: "bool-not" }

const NEGATE_OP: Readonly<Record<Op, Op>> = {
  "==": "!=",
  "!=": "==",
  "<": ">=",
  "<=": ">",
  ">": "<=",
  ">=": "<",
  truthy: "falsy",
  falsy: "truthy",
}

/** Return the exact negated guard when the condition is a single atomic predicate, or [] otherwise. */
export const negateGuards = (guards: readonly Guard[]): readonly Guard[] => {
  if (guards.length !== 1) return []
  const g = guards[0]
  if (g === undefined) return []
  return [{ ...g, op: NEGATE_OP[g.op] }]
}

/** Return true when a statement definitely exits the enclosing block via return or throw. */
export const stmtAlwaysExits = (ts: TsMod, stmt: import("../../../lang/ts").Statement): boolean => {
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) return true
  if (!ts.isBlock(stmt) || stmt.statements.length === 0) return false
  const last = stmt.statements[stmt.statements.length - 1]
  return last !== undefined && stmtAlwaysExits(ts, last)
}

export const isBailout = (ts: TsMod, arg: TsExpr | undefined, sf: TsSf): boolean => {
  const e = arg ? unwrapExpr(ts, arg) : undefined
  if (!e || !ts.isArrowFunction(e) || !e.parameters[0]) return false
  const [p, t] = [e.parameters[0].name.getText(sf), e.body.getText(sf)]
  return (t.includes("?") && new RegExp(`:\\s*${p}\\b`).test(t)) || new RegExp(`return\\s+${p}\\b`).test(t)
}

const fieldEqName = (ts: TsMod, cond: TsExpr, prev: string, next: string): { readonly field: string; readonly inv: boolean } | undefined => {
  let u = unwrapExpr(ts, cond)
  let neg = false
  while (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
    neg = !neg
    u = unwrapExpr(ts, u.operand)
  }
  let a: TsExpr | undefined
  let b: TsExpr | undefined
  let inv = neg
  if (
    ts.isCallExpression(u) &&
    ts.isPropertyAccessExpression(u.expression) &&
    ts.isIdentifier(u.expression.expression) &&
    u.expression.expression.text === "Object" &&
    u.expression.name.text === "is" &&
    u.arguments.length === 2
  ) {
    const [a0, a1] = u.arguments
    if (a0 === undefined || a1 === undefined) return undefined
    ;[a, b] = [unwrapExpr(ts, a0), unwrapExpr(ts, a1)]
  } else if (ts.isBinaryExpression(u) && !neg) {
    const k = u.operatorToken.kind
    if (k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken) inv = false
    else if (k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken) inv = true
    else return undefined
    ;[a, b] = [unwrapExpr(ts, u.left), unwrapExpr(ts, u.right)]
  } else return undefined
  if (
    !a ||
    !b ||
    !ts.isPropertyAccessExpression(a) ||
    !ts.isPropertyAccessExpression(b) ||
    !ts.isIdentifier(a.expression) ||
    !ts.isIdentifier(b.expression) ||
    a.name.text !== b.name.text
  )
    return undefined
  const pairOk = (a.expression.text === prev && b.expression.text === next) || (a.expression.text === next && b.expression.text === prev)
  return pairOk ? { field: a.name.text, inv } : undefined
}

const parseBailoutCond = (ts: TsMod, cond: TsExpr, prev: string, next: string): { readonly fields: string[]; readonly inv: boolean } | undefined => {
  const u = unwrapExpr(ts, cond)
  const single = fieldEqName(ts, u, prev, next)
  if (single) return { fields: [single.field], inv: single.inv }
  if (!ts.isBinaryExpression(u)) return undefined
  const isAnd = u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken
  const isOr = u.operatorToken.kind === ts.SyntaxKind.BarBarToken
  if (!isAnd && !isOr) return undefined
  const fields: string[] = []
  const collect = (e: TsExpr): boolean => {
    const cur = unwrapExpr(ts, e)
    if (ts.isBinaryExpression(cur) && cur.operatorToken.kind === u.operatorToken.kind) return collect(cur.left) && collect(cur.right)
    const m = fieldEqName(ts, cur, prev, next)
    if (!m || m.inv !== isOr) return false
    if (!fields.includes(m.field)) fields.push(m.field)
    return true
  }
  return collect(u) && fields.length > 0 ? { fields, inv: isOr } : undefined
}

const retIdName = (ts: TsMod, stmt: import("../../../lang/ts").Statement | undefined): string | undefined => {
  const s = stmt && ts.isBlock(stmt) && stmt.statements.length === 1 ? stmt.statements[0] : stmt
  if (!s || !ts.isReturnStatement(s) || !s.expression) return undefined
  const e = unwrapExpr(ts, s.expression)
  return ts.isIdentifier(e) ? e.text : undefined
}

/** Extract field names checked by a functional setter bailout `(prev) => prev.f === next.f ? prev : next` (or equivalent `if`). */
export const parseBailoutFields = (ts: TsMod, arg: TsExpr | undefined, nextParam: string | undefined): readonly string[] | undefined => {
  if (!arg || !nextParam) return undefined
  const e = unwrapExpr(ts, arg)
  if ((!ts.isArrowFunction(e) && !ts.isFunctionExpression(e)) || !e.parameters[0] || !ts.isIdentifier(e.parameters[0].name)) return undefined
  const prev = e.parameters[0].name.text
  const matchBranch = (cond: TsExpr, tName: string | undefined, fName: string | undefined): readonly string[] | undefined => {
    const parsed = parseBailoutCond(ts, cond, prev, nextParam)
    if (!parsed) return undefined
    const ok = parsed.inv ? tName === nextParam && fName === prev : tName === prev && fName === nextParam
    return ok ? parsed.fields : undefined
  }
  if (!ts.isBlock(e.body)) {
    const b = unwrapExpr(ts, e.body)
    if (!ts.isConditionalExpression(b)) return undefined
    const [t, f] = [unwrapExpr(ts, b.whenTrue), unwrapExpr(ts, b.whenFalse)]
    return matchBranch(b.condition, ts.isIdentifier(t) ? t.text : undefined, ts.isIdentifier(f) ? f.text : undefined)
  }
  const st0 = e.body.statements[0]
  if (!st0 || !ts.isIfStatement(st0)) return undefined
  if (st0.elseStatement && e.body.statements.length === 1) return matchBranch(st0.expression, retIdName(ts, st0.thenStatement), retIdName(ts, st0.elseStatement))
  if (!st0.elseStatement && e.body.statements.length === 2) return matchBranch(st0.expression, retIdName(ts, st0.thenStatement), retIdName(ts, e.body.statements[1]))
  return undefined
}

const isPathExpr = (ts: TsMod, expr: TsExpr): boolean => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return true
  if (ts.isPropertyAccessExpression(u)) return isPathExpr(ts, u.expression)
  return false
}

const parseLiteral = (ts: TsMod, expr: TsExpr): LiteralVal | undefined => {
  const u = unwrapExpr(ts, expr)
  if (u.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true }
  if (u.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false }
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return { kind: "str", value: u.text }
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text)
    return Number.isInteger(n) ? { kind: "int", value: n } : undefined
  }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken) {
    const inner = unwrapExpr(ts, u.operand)
    if (ts.isNumericLiteral(inner)) {
      const n = Number(inner.text)
      return Number.isInteger(n) ? { kind: "int", value: -n } : undefined
    }
  }
  return undefined
}

const isTrimCall = (ts: TsMod, expr: TsExpr): TsExpr | undefined => {
  const u = unwrapExpr(ts, expr)
  if (!ts.isCallExpression(u) || u.arguments.length !== 0 || !ts.isPropertyAccessExpression(u.expression)) return undefined
  return u.expression.name.text === "trim" ? u.expression.expression : undefined
}

const parseGuardTarget = (ts: TsMod, sf: TsSf, expr: TsExpr): { readonly lhs: string; readonly transform?: GuardTransform } | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isPropertyAccessExpression(u) && u.name.text === "length") {
    const trimmed = isTrimCall(ts, u.expression)
    if (trimmed !== undefined && isPathExpr(ts, trimmed)) return { lhs: fastNodeText(ts, sf, unwrapExpr(ts, trimmed)).trim(), transform: "trimLen" }
    if (isPathExpr(ts, u.expression)) return { lhs: fastNodeText(ts, sf, u.expression).trim(), transform: "len" }
    return undefined
  }
  const trimmed = isTrimCall(ts, u)
  if (trimmed !== undefined && isPathExpr(ts, trimmed)) return { lhs: fastNodeText(ts, sf, trimmed).trim(), transform: "trim" }
  if (isPathExpr(ts, u)) return { lhs: fastNodeText(ts, sf, u).trim() }
  return undefined
}

const flipOp = (op: Op): Op => (op === "<" ? ">" : op === "<=" ? ">=" : op === ">" ? "<" : op === ">=" ? "<=" : op)

export const parseGuards = (ts: TsMod, sf: TsSf, cond: TsExpr): readonly [readonly Guard[], string] => {
  const guards: Guard[] = []
  const visit = (e: TsExpr): void => {
    const u = unwrapExpr(ts, e)
    if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
      visit(u.left)
      visit(u.right)
      return
    }
    if (ts.isBinaryExpression(u)) {
      const rawOp = u.operatorToken.getText(sf).replace("===", "==").replace("!==", "!=")
      if (rawOp !== "==" && rawOp !== "!=" && rawOp !== "<" && rawOp !== "<=" && rawOp !== ">" && rawOp !== ">=") return
      const rLit = parseLiteral(ts, u.right)
      const lTarget = rLit !== undefined ? parseGuardTarget(ts, sf, u.left) : undefined
      if (rLit !== undefined && lTarget !== undefined) {
        guards.push({ lhs: lTarget.lhs, op: rawOp, rhs: rLit, ...(lTarget.transform ? { transform: lTarget.transform } : {}) })
        return
      }
      const lLit = parseLiteral(ts, u.left)
      const rTarget = lLit !== undefined ? parseGuardTarget(ts, sf, u.right) : undefined
      if (lLit !== undefined && rTarget !== undefined) {
        guards.push({ lhs: rTarget.lhs, op: flipOp(rawOp), rhs: lLit, ...(rTarget.transform ? { transform: rTarget.transform } : {}) })
        return
      }
      const lPath = parseGuardTarget(ts, sf, u.left)
      const rPath = parseGuardTarget(ts, sf, u.right)
      if (lPath !== undefined && rPath !== undefined && lPath.transform === rPath.transform && lPath.lhs !== rPath.lhs) {
        const tf = lPath.transform ? { transform: lPath.transform } : {}
        guards.push({ lhs: lPath.lhs, op: rawOp, rhs: { kind: "sym", name: rPath.lhs }, ...tf })
        guards.push({ lhs: rPath.lhs, op: flipOp(rawOp), rhs: { kind: "sym", name: lPath.lhs }, ...tf })
      }
      return
    }
    let cur = u
    let negated = false
    while (ts.isPrefixUnaryExpression(cur) && cur.operator === ts.SyntaxKind.ExclamationToken) {
      negated = !negated
      cur = unwrapExpr(ts, cur.operand)
    }
    const target = parseGuardTarget(ts, sf, cur)
    if (target !== undefined) guards.push({ lhs: target.lhs, op: negated ? "falsy" : "truthy", ...(target.transform ? { transform: target.transform } : {}) })
  }
  visit(cond)
  return [guards, cond.getText(sf).trim()]
}

const exprMatchesField = (ts: TsMod, expr: TsExpr, fieldKey: string | undefined): boolean => {
  const u = unwrapExpr(ts, expr)
  if (fieldKey === undefined) return ts.isIdentifier(u) || ts.isPropertyAccessExpression(u)
  if (ts.isIdentifier(u)) return u.text === fieldKey
  if (ts.isPropertyAccessExpression(u)) return u.name.text === fieldKey
  return false
}

const parseSingleUpdate = (ts: TsMod, sf: TsSf, expr: TsExpr, fullField: string, fieldKey: string | undefined, varExprs?: ReadonlyMap<string, TsExpr>): StateUpd | undefined => {
  let u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u) && varExprs?.has(u.text)) {
    const resolved = varExprs.get(u.text)
    if (resolved !== undefined) u = unwrapExpr(ts, resolved)
  }
  const lit = parseLiteral(ts, u)
  if (lit !== undefined) {
    if (lit.kind === "int") return { field: fullField, kind: "int-const", value: lit.value }
    if (lit.kind === "str") return { field: fullField, kind: "str-const", value: lit.value }
    return { field: fullField, kind: "bool-const", value: lit.value }
  }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken && exprMatchesField(ts, u.operand, fieldKey)) {
    return { field: fullField, kind: "bool-not" }
  }
  const trimmed = isTrimCall(ts, u)
  if (trimmed !== undefined && exprMatchesField(ts, trimmed, fieldKey)) return { field: fullField, kind: "str-trim" }
  if (ts.isTemplateExpression(u) && u.templateSpans.length === 1) {
    const span = u.templateSpans[0]
    if (span !== undefined && exprMatchesField(ts, span.expression, fieldKey)) {
      if (u.head.text === "") return { field: fullField, kind: "str-append", value: span.literal.text }
      if (span.literal.text === "") return { field: fullField, kind: "str-prepend", value: u.head.text }
    }
  }
  if (ts.isBinaryExpression(u)) {
    const rLit = parseLiteral(ts, u.right)
    const lLit = parseLiteral(ts, u.left)
    if (u.operatorToken.kind === ts.SyntaxKind.PlusToken || u.operatorToken.kind === ts.SyntaxKind.MinusToken) {
      if (rLit?.kind === "int" && exprMatchesField(ts, u.left, fieldKey)) {
        return { field: fullField, kind: "int-delta", value: u.operatorToken.kind === ts.SyntaxKind.PlusToken ? rLit.value : -rLit.value }
      }
      if (u.operatorToken.kind === ts.SyntaxKind.PlusToken) {
        if (rLit?.kind === "str" && exprMatchesField(ts, u.left, fieldKey)) return { field: fullField, kind: "str-append", value: rLit.value }
        if (lLit?.kind === "str" && exprMatchesField(ts, u.right, fieldKey)) return { field: fullField, kind: "str-prepend", value: lLit.value }
      }
    }
  }
  if (isPathExpr(ts, u)) {
    const name = fastNodeText(ts, sf, u).trim()
    const tail = name.split(".").pop()
    if (name.length > 0 && name !== fullField && tail !== fieldKey) return { field: fullField, kind: "int-sym", name }
  }
  return undefined
}

/** Extract numeric, string, boolean, or symbolic updates from a state/callback update argument (including fresh object spreads). */
export const parseStateUpdates = (ts: TsMod, arg: TsExpr | undefined, sf: TsSf, hint: string, varExprs?: ReadonlyMap<string, TsExpr>): readonly StateUpd[] => {
  if (!arg) return []
  let e = unwrapExpr(ts, arg)
  if (ts.isIdentifier(e) && varExprs?.has(e.text)) {
    const resolved = varExprs.get(e.text)
    if (resolved !== undefined) e = unwrapExpr(ts, resolved)
  }
  if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) {
    if (!ts.isBlock(e.body)) e = unwrapExpr(ts, e.body)
  }
  if (ts.isObjectLiteralExpression(e)) {
    const out: StateUpd[] = []
    for (const p of e.properties) {
      if (!ts.isPropertyAssignment(p)) continue
      const k = p.name.getText(sf)
      const upd = parseSingleUpdate(ts, sf, p.initializer, `${hint}.${k}`, k, varExprs)
      if (upd !== undefined) out.push(upd)
    }
    return out
  }
  const single = parseSingleUpdate(ts, sf, e, hint, undefined, varExprs)
  return single !== undefined ? [single] : []
}
