// Guard predicate lowering and Z3 QF_LIA SMT builders for RBAC dominance and XS-Leak checks.
import { readSmtModel, smtInteger } from "../../smt-output"
import type * as tsModule from "../../../lang/ts"

export type TsModule = typeof tsModule
export type TsNode = tsModule.Node
export type TsSourceFile = tsModule.SourceFile

export type GuardPred =
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "roleEq" | "roleNeq" | "roleGte"; readonly idx: number }
  | { readonly kind: "perm"; readonly name: string }
  | { readonly kind: "and" | "or"; readonly left: GuardPred; readonly right: GuardPred }
  | { readonly kind: "not"; readonly inner: GuardPred }

const KNOWN_ROLES = new Set(["viewer", "member", "user", "staff", "moderator", "admin", "owner"])
export const ROLE_INDEX_MAP: Record<string, number> = { viewer: 0, user: 0, member: 1, staff: 2, moderator: 2, admin: 3, owner: 4 }
const ROLE_NAMES = ["viewer", "member", "staff", "admin", "owner"]
export const TRUE_PRED: GuardPred = { kind: "bool", value: true }

export const lower = (s: string): string => s.trim().toLowerCase()
export const stripQ = (s: string): string => s.replaceAll(/["'`]/g, "")
export const roleNameFromModel = (source: string | undefined, unconstrained: string): string => {
  const model = readSmtModel(source)
  if (model === undefined) return "unknown"
  const role = model.get("r")
  return role === undefined ? unconstrained : (ROLE_NAMES[Number(smtInteger(role.value) ?? -1)] ?? "unknown")
}
const permSym = (name: string): string => `perm_${name.toLowerCase().replaceAll(/[^a-z0-9]+/g, "_")}`
export const inferRequiredPerm = (endpoint: string, requiredRole: string, isSsr = false): string | undefined => {
  if (isSsr) return `${requiredRole}:ssr_read`
  const apiMatch = /^HTTP:\/api\/([a-z0-9_-]+)/i.exec(endpoint)
  return apiMatch?.[1] ? `${apiMatch[1].toLowerCase()}:write` : undefined
}

export const predToSmt = (p: GuardPred, reqPerm: string, decls: Set<string>): string => {
  if (p.kind === "bool") return p.value ? "true" : "false"
  if (p.kind === "roleEq") return `(= r ${p.idx})`
  if (p.kind === "roleNeq") return `(not (= r ${p.idx}))`
  if (p.kind === "roleGte") return `(>= r ${p.idx})`
  if (p.kind === "perm") {
    if (lower(p.name) === lower(reqPerm) || lower(p.name) === "admin" || lower(p.name) === "*") return "hasRequiredPerm"
    const sym = permSym(p.name)
    decls.add(sym)
    return sym
  }
  if (p.kind === "not") return `(not ${predToSmt(p.inner, reqPerm, decls)})`
  if (p.kind === "and" || p.kind === "or") return `(${p.kind} ${predToSmt(p.left, reqPerm, decls)} ${predToSmt(p.right, reqPerm, decls)})`
  return "true"
}
export const simplifyNot = (p: GuardPred): GuardPred => {
  if (p.kind === "bool") return { kind: "bool", value: !p.value }
  if (p.kind === "not") return p.inner
  if (p.kind === "roleEq") return { kind: "roleNeq", idx: p.idx }
  if (p.kind === "roleNeq") return { kind: "roleEq", idx: p.idx }
  return { kind: "not", inner: p }
}
export const andPred = (a: GuardPred, b: GuardPred): GuardPred => (a.kind === "bool" && a.value ? b : b.kind === "bool" && b.value ? a : { kind: "and", left: a, right: b })
export const hasNonTrivial = (p: GuardPred): boolean => p.kind !== "bool" || !p.value
export const minRoleOfPred = (p: GuardPred): string | undefined => {
  if (p.kind === "roleEq" || p.kind === "roleGte") return ROLE_NAMES[p.idx]
  return p.kind === "and" || p.kind === "or" ? (minRoleOfPred(p.left) ?? minRoleOfPred(p.right)) : undefined
}
export const declaredPermOfPred = (p: GuardPred): string | undefined => {
  if (p.kind === "perm") return p.name
  return p.kind === "and" || p.kind === "or" ? (declaredPermOfPred(p.left) ?? declaredPermOfPred(p.right)) : undefined
}

export const buildDominanceSmt = (reqIdx: number, guardSmt: string, permDecls: readonly string[] = []): string =>
  [
    "(set-logic QF_LIA)",
    "(declare-const r Int)",
    "(declare-const hasRequiredPerm Bool)",
    "(declare-const guardHolds Bool)",
    "(declare-const handlerReached Bool)",
    ...permDecls.map((sym) => `(declare-const ${sym} Bool)`),
    "(assert (and (>= r 0) (<= r 4)))",
    `(assert (= hasRequiredPerm (>= r ${reqIdx})))`,
    `(assert (= guardHolds ${guardSmt}))`,
    "(assert (= handlerReached guardHolds))",
    "(assert (and (not hasRequiredPerm) handlerReached))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")

export const buildFrameOracleSmt = (dependsOnSecret: boolean): string =>
  `(set-logic QF_LIA)\n(declare-const s1 Int)\n(declare-const s2 Int)\n(declare-const frames1 Int)\n(declare-const frames2 Int)\n(assert (= s1 0))\n(assert (= s2 1))\n(assert (= frames1 ${dependsOnSecret ? "s1" : "1"}))\n(assert (= frames2 ${dependsOnSecret ? "s2" : "1"}))\n(assert (and (not (= s1 s2)) (not (= frames1 frames2))))\n(check-sat)`
export const buildRedirectOracleSmt = (thenTarget: string, elseTarget: string): string =>
  `(set-logic QF_LIA)\n(declare-const exists1 Int)\n(declare-const exists2 Int)\n(declare-const target1 Int)\n(declare-const target2 Int)\n(assert (= exists1 0))\n(assert (= exists2 1))\n(assert (= target1 10))\n(assert (= target2 ${thenTarget !== elseTarget ? "20" : "10"}))\n(assert (and (not (= exists1 exists2)) (not (= target1 target2))))\n(check-sat)`

export const collectBoolBindings = (ts: TsModule, scope: TsNode): Map<string, tsModule.Expression> => {
  const map = new Map<string, tsModule.Expression>()
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) map.set(n.name.text, n.initializer)
    if (n === scope || (!ts.isFunctionDeclaration(n) && !ts.isArrowFunction(n) && !ts.isFunctionExpression(n))) ts.forEachChild(n, visit)
  }
  visit(scope)
  return map
}
const lowerRoleBinExpr = (ts: TsModule, n: tsModule.BinaryExpression): GuardPred | undefined => {
  const op = n.operatorToken.kind
  if (op !== ts.SyntaxKind.EqualsEqualsEqualsToken && op !== ts.SyntaxKind.ExclamationEqualsEqualsToken) return undefined
  const lit = ts.isStringLiteralLike(n.right) ? lower(n.right.text) : ts.isStringLiteralLike(n.left) ? lower(n.left.text) : undefined
  if (lit === undefined || !KNOWN_ROLES.has(lit)) return undefined
  return { kind: op === ts.SyntaxKind.EqualsEqualsEqualsToken ? "roleEq" : "roleNeq", idx: ROLE_INDEX_MAP[lit] ?? 3 }
}
export const lowerGuardExpr = (ts: TsModule, expr: TsNode, env: ReadonlyMap<string, tsModule.Expression>, depth = 0): GuardPred => {
  if (depth > 4) return TRUE_PRED
  if (ts.isParenthesizedExpression(expr)) return lowerGuardExpr(ts, expr.expression, env, depth + 1)
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) return simplifyNot(lowerGuardExpr(ts, expr.operand, env, depth + 1))
  if (ts.isBinaryExpression(expr)) {
    const roleCmp = lowerRoleBinExpr(ts, expr)
    if (roleCmp !== undefined) return roleCmp
    const op = expr.operatorToken.kind
    if (op === ts.SyntaxKind.AmpersandAmpersandToken) return andPred(lowerGuardExpr(ts, expr.left, env, depth + 1), lowerGuardExpr(ts, expr.right, env, depth + 1))
    if (op === ts.SyntaxKind.BarBarToken) {
      const l = lowerGuardExpr(ts, expr.left, env, depth + 1)
      const r = lowerGuardExpr(ts, expr.right, env, depth + 1)
      if (l.kind === "bool") return l.value ? l : r
      if (r.kind === "bool") return r.value ? r : l
      return { kind: "or", left: l, right: r }
    }
    return TRUE_PRED
  }
  if (ts.isCallExpression(expr)) {
    const callee = lower(expr.expression.getText())
    const argLit = [...expr.arguments].map((a) => (ts.isStringLiteralLike(a) ? stripQ(a.getText()) : undefined)).find((s) => s !== undefined)
    if (callee.includes("requireadmin")) return { kind: "roleGte", idx: 3 }
    if (callee.includes("requirerole") || callee.includes("hasrole") || callee.includes("checkrole")) {
      const idx = argLit !== undefined ? ROLE_INDEX_MAP[lower(argLit)] : undefined
      return { kind: "roleGte", idx: idx ?? 3 }
    }
    if (callee.includes("haspermission") || callee === "can") return argLit !== undefined ? { kind: "perm", name: argLit } : { kind: "roleGte", idx: 3 }
    return TRUE_PRED
  }
  if (ts.isIdentifier(expr)) {
    const id = lower(expr.text)
    if (id === "isadmin" || id === "adminonly" || id === "adminguard") return { kind: "roleGte", idx: 3 }
    const bound = env.get(expr.text)
    if (bound !== undefined) {
      const resolved = lowerGuardExpr(ts, bound, env, depth + 1)
      if (hasNonTrivial(resolved)) return resolved
    }
  }
  return TRUE_PRED
}
