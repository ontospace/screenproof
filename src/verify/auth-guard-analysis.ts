// Shared structural and 1-hop inter-procedural auth guard analyzer for HTTP routes and RSC boundaries.
import type tsModule from "typescript"
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile, type TsStatement } from "./ast-utils"

export type AuthGuardKind = "verified-guard" | "noop-stub" | "unchecked-call" | "unknown"
export type AuthBranchRole = "auth-guard-negated" | "auth-guard-positive"
export interface LocalAuthFn {
  readonly sf: TsSourceFile
  readonly body: tsModule.Block | TsExpression
}
export type LocalAuthFnMap = ReadonlyMap<string, LocalAuthFn>
export interface ExternalAuthCallOptions {
  readonly isGuardedReturn: boolean
  readonly authFunctions?: ReadonlySet<string>
}
const EXIT_CALL_RE = /^(?:redirect|notFound|forbidden|unauthorized)$/
const AUTH_STATUS_RE = /^(?:401|403)$/
const NON_AUTH_STATUS_RE = /^(?:400|404|409|422)$/
const NON_AUTH_INPUT_RE = /^(?:req\.(?:json|body|query|params)|JSON\.parse|parseBody|formData)$/
const isNestedFn = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const unwrapVal = (ts: TsModule, raw: TsExpression): TsExpression => {
  let cur = unwrapExpr(ts, raw)
  while (ts.isAwaitExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return cur
}
const calleeNameOf = (ts: TsModule, expr: TsExpression, sf: TsSourceFile): string | undefined => {
  const e = unwrapVal(ts, expr)
  return ts.isIdentifier(e) ? e.text : ts.isPropertyAccessExpression(e) ? e.getText(sf).replace(/\s+/g, "") : undefined
}
const leafOf = (name: string): string => name.slice(name.lastIndexOf(".") + 1)
const statusArgOf = (ts: TsModule, n: tsModule.CallExpression): string | undefined => {
  if (!ts.isPropertyAccessExpression(n.expression)) return undefined
  const m = n.expression.name.text
  const arg = m === "status" || m === "sendStatus" ? n.arguments[0] : m === "json" || m === "text" || m === "html" ? n.arguments[1] : undefined
  const lit = arg !== undefined ? unwrapExpr(ts, arg) : undefined
  return lit && ts.isNumericLiteral(lit) ? lit.text : undefined
}
const isRejectOutcomeOk = (authStatus: boolean, exit: boolean, nonAuthStatus: boolean): boolean => {
  //@ ensures authStatus ==> \result
  //@ ensures (!authStatus && exit && !nonAuthStatus) ==> \result
  //@ ensures (!authStatus && (!exit || nonAuthStatus)) ==> !\result
  return authStatus || (exit && !nonAuthStatus)
}

const isExternalAuthCallVerified = (isGuardedReturn: boolean, inAuthFunctions: boolean, matchesAssertName: boolean, endsWithProtect: boolean): boolean => {
  //@ ensures \result == (isGuardedReturn || inAuthFunctions || matchesAssertName || endsWithProtect)
  return isGuardedReturn || inAuthFunctions || matchesAssertName || endsWithProtect
}

const shouldFollowLocalAuthFn = (depth: number): boolean => {
  //@ ensures \result == (depth <= 1)
  return depth <= 1
}

const isAuthGuardResultPassing = (hasWrite: boolean, ok: boolean, authed: boolean): boolean => {
  //@ ensures hasWrite ==> \result == ok
  //@ ensures !hasWrite ==> \result == authed
  return hasWrite ? ok : authed
}

const classifyIfBranchRole = (thenExits: boolean, elseExits: boolean, isNegated: boolean): string => {
  //@ ensures (thenExits && !elseExits) ==> \result == "auth-guard-negated"
  //@ ensures (elseExits && !thenExits) ==> \result == "auth-guard-positive"
  //@ ensures (!thenExits && !elseExits && !isNegated) ==> \result == "auth-guard-positive"
  //@ ensures (!thenExits && !elseExits && isNegated) ==> \result == "none"
  //@ ensures (thenExits && elseExits) ==> \result == "none"
  if (thenExits && !elseExits) return "auth-guard-negated"
  if (elseExits && !thenExits) return "auth-guard-positive"
  return !thenExits && !elseExits && !isNegated ? "auth-guard-positive" : "none"
}

const scanReject = (ts: TsModule, sf: TsSourceFile, node: TsNode) => {
  let exit = false,
    authStatus = false,
    nonAuthStatus = false,
    explicit = false
  const visit = (n: TsNode): void => {
    if (n !== node && isNestedFn(ts, n)) return
    if (ts.isThrowStatement(n)) exit = explicit = true
    else if (ts.isReturnStatement(n)) {
      const ret = n.expression !== undefined ? unwrapVal(ts, n.expression) : undefined
      if (!(ret && ts.isCallExpression(ret) && ts.isIdentifier(ret.expression) && ret.expression.text === "next")) exit = true
    } else if (ts.isCallExpression(n)) {
      const name = calleeNameOf(ts, n.expression, sf),
        status = statusArgOf(ts, n)
      if (name !== undefined && EXIT_CALL_RE.test(leafOf(name))) exit = explicit = true
      if (status !== undefined && AUTH_STATUS_RE.test(status)) authStatus = exit = explicit = true
      else if (status !== undefined && NON_AUTH_STATUS_RE.test(status)) nonAuthStatus = true
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return { ok: isRejectOutcomeOk(authStatus, exit, nonAuthStatus), explicit }
}
const hasExplicitAuthReject = (ts: TsModule, sf: TsSourceFile, stmt: TsNode): boolean => {
  const res = scanReject(ts, sf, stmt)
  return res.ok && res.explicit
}
const hasCondGuard = (ts: TsModule, sf: TsSourceFile, body: tsModule.Block | TsExpression): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found || (n !== body && isNestedFn(ts, n))) return
    if (ts.isIfStatement(n) && (hasExplicitAuthReject(ts, sf, n.thenStatement) || (n.elseStatement !== undefined && hasExplicitAuthReject(ts, sf, n.elseStatement)))) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  if (found || !ts.isBlock(body)) return found
  return body.statements.some((s, i) => ts.isIfStatement(s) && i + 1 < body.statements.length && hasExplicitAuthReject(ts, sf, body.statements[i + 1]!))
}
const addBindingNames = (ts: TsModule, name: tsModule.BindingName, out: Set<string>): void => {
  if (ts.isIdentifier(name)) out.add(name.text)
  else if (ts.isObjectBindingPattern(name) || ts.isArrayBindingPattern(name)) for (const el of name.elements) if (ts.isBindingElement(el)) addBindingNames(ts, el.name, out)
}
const refsBindings = (ts: TsModule, cond: TsExpression, bindings: ReadonlySet<string>): boolean => {
  let hit = false
  const visit = (n: TsNode): void => {
    if (hit) return
    if (ts.isIdentifier(n) && bindings.has(n.text)) {
      const p = n.parent
      if (!(p && ((ts.isPropertyAccessExpression(p) && p.name === n) || (ts.isPropertyAssignment(p) && p.name === n)))) {
        hit = true
        return
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(cond)
  return hit
}
const isNegatedCond = (ts: TsModule, cond: TsExpression): boolean => {
  const e = unwrapExpr(ts, cond)
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return true
  if (!ts.isBinaryExpression(e)) return false
  const op = e.operatorToken.kind
  if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken)
    return e.right.kind === ts.SyntaxKind.NullKeyword || e.left.kind === ts.SyntaxKind.NullKeyword || e.right.getText() === "undefined"
  return (
    op === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
    op === ts.SyntaxKind.ExclamationEqualsToken ||
    (op === ts.SyntaxKind.BarBarToken && (isNegatedCond(ts, e.left) || isNegatedCond(ts, e.right)))
  )
}
const recordCallBindings = (ts: TsModule, sf: TsSourceFile, stmt: tsModule.VariableStatement, bindings: Set<string>): void => {
  for (const d of stmt.declarationList.declarations) {
    const init = d.initializer !== undefined ? unwrapVal(ts, d.initializer) : undefined
    if (!init || !ts.isCallExpression(init)) continue
    const callee = calleeNameOf(ts, init.expression, sf)
    if (callee === undefined || !NON_AUTH_INPUT_RE.test(callee)) addBindingNames(ts, d.name, bindings)
  }
}
const containsWrite = (ts: TsModule, node: TsNode, isWrite: (n: TsNode) => boolean): boolean => {
  let hit = false
  const visit = (n: TsNode): void => {
    if (hit || (n !== node && isNestedFn(ts, n))) return
    if (isWrite(n)) {
      hit = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return hit
}
const roleOfIf = (ts: TsModule, sf: TsSourceFile, stmt: tsModule.IfStatement): AuthBranchRole | undefined => {
  const thenExits = scanReject(ts, sf, stmt.thenStatement).ok,
    elseExits = stmt.elseStatement !== undefined && scanReject(ts, sf, stmt.elseStatement).ok
  const role = classifyIfBranchRole(thenExits, elseExits, isNegatedCond(ts, stmt.expression))
  return role === "auth-guard-negated" || role === "auth-guard-positive" ? role : undefined
}
const resolveFn = (ts: TsModule, name: string, localFns: LocalAuthFnMap, authFunctions: ReadonlySet<string> | undefined, depth: number): AuthGuardKind => {
  const local = localFns.get(name) ?? localFns.get(leafOf(name))
  if (local !== undefined) return shouldFollowLocalAuthFn(depth) ? classifyAuthFnBody(ts, local.sf, local.body, localFns, { authFunctions, depth }) : "noop-stub"
  return classifyExternalAuthCall(name, { isGuardedReturn: false, ...(authFunctions !== undefined ? { authFunctions } : {}) })
}
/** Collect top-level local function declarations and arrow/function expressions, with optional peer files. */
export const collectLocalAuthFns = (ts: TsModule, sf: TsSourceFile, peers?: ReadonlyMap<string, TsSourceFile>): LocalAuthFnMap => {
  const out = new Map<string, LocalAuthFn>()
  const scan = (f: TsSourceFile): void => {
    for (const stmt of f.statements) {
      if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) out.set(stmt.name.text, { sf: f, body: stmt.body })
      else if (ts.isVariableStatement(stmt))
        for (const d of stmt.declarationList.declarations) {
          const init = ts.isIdentifier(d.name) && d.initializer ? unwrapExpr(ts, d.initializer) : undefined
          if (init && (ts.isArrowFunction(init) || ts.isFunctionExpression(init))) out.set((d.name as tsModule.Identifier).text, { sf: f, body: init.body })
        }
    }
  }
  if (peers !== undefined) for (const peerSf of peers.values()) scan(peerSf)
  scan(sf)
  return out
}
/** Classify an external/imported call with no local body. Never trusts bare `auth()`, `getSession()`, or `require*`/`assert*` names. */
export const classifyExternalAuthCall = (calleeName: string, opts: ExternalAuthCallOptions): AuthGuardKind =>
  isExternalAuthCallVerified(opts.isGuardedReturn, opts.authFunctions?.has(calleeName) === true, false, calleeName.endsWith(".protect")) ? "verified-guard" : "unchecked-call"
/** Classify a function or middleware body structurally, following up to 1 hop of helper calls. */
export const classifyAuthFnBody = (
  ts: TsModule,
  sf: TsSourceFile,
  body: tsModule.Block | TsExpression,
  localFns: LocalAuthFnMap,
  options: { readonly authFunctions?: ReadonlySet<string>; readonly depth?: number } = {}
): AuthGuardKind => {
  if (ts.isBlock(body) && body.statements.length === 0) return "noop-stub"
  if (hasCondGuard(ts, sf, body)) return "verified-guard"
  const nextDepth = (options.depth ?? 0) + 1
  let verified = false
  const visit = (n: TsNode): void => {
    if (verified || (n !== body && isNestedFn(ts, n))) return
    if (ts.isCallExpression(n)) {
      const name = calleeNameOf(ts, n.expression, sf)
      if (name !== undefined && name !== "next" && resolveFn(ts, name, localFns, options.authFunctions, nextDepth) === "verified-guard") {
        verified = true
        return
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return verified ? "verified-guard" : "noop-stub"
}
/** Classify a named local function definition, or return `undefined` when it has no local body. */
export const classifyLocalAuthFn = (
  ts: TsModule,
  name: string,
  localFns: LocalAuthFnMap,
  options: { readonly authFunctions?: ReadonlySet<string>; readonly depth?: number } = {}
): AuthGuardKind | undefined => {
  const local = localFns.get(name)
  return local !== undefined ? classifyAuthFnBody(ts, local.sf, local.body, localFns, options) : undefined
}
/** Classify an Express/Hono/Fastify middleware argument (local fn, inline fn, call, or external name). */
export const classifyAuthMiddleware = (ts: TsModule, sf: TsSourceFile, arg: TsExpression, localFns: LocalAuthFnMap, authFunctions?: ReadonlySet<string>): AuthGuardKind => {
  const e = unwrapExpr(ts, arg)
  if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return classifyAuthFnBody(ts, sf, e.body, localFns, authFunctions !== undefined ? { authFunctions } : {})
  const name = calleeNameOf(ts, ts.isCallExpression(e) ? e.expression : e, sf)
  return name !== undefined ? resolveFn(ts, name, localFns, authFunctions, 0) : "unknown"
}
/** Return true if a bare statement call satisfies auth via local guard body or explicit external assertion. */
export const isVerifiedAuthCall = (ts: TsModule, sf: TsSourceFile, call: tsModule.CallExpression, localFns: LocalAuthFnMap, authFunctions?: ReadonlySet<string>): boolean => {
  const name = calleeNameOf(ts, call.expression, sf)
  return name !== undefined && resolveFn(ts, name, localFns, authFunctions, 0) === "verified-guard"
}
const walkStmts = (
  ts: TsModule,
  sf: TsSourceFile,
  stmts: readonly TsStatement[],
  onVar: (s: tsModule.VariableStatement) => void,
  onIf: (s: tsModule.IfStatement) => void
): void => {
  for (const s of stmts) {
    if (ts.isVariableStatement(s)) onVar(s)
    else if (ts.isIfStatement(s)) {
      onIf(s)
      if (ts.isBlock(s.thenStatement)) walkStmts(ts, sf, s.thenStatement.statements, onVar, onIf)
      if (s.elseStatement && ts.isBlock(s.elseStatement)) walkStmts(ts, sf, s.elseStatement.statements, onVar, onIf)
    } else if (ts.isTryStatement(s)) walkStmts(ts, sf, s.tryBlock.statements, onVar, onIf)
    else if (ts.isBlock(s)) walkStmts(ts, sf, s.statements, onVar, onIf)
  }
}
/** Collect `if` condition branch roles for dominating return-value guards and auth checks inside a block. */
export const collectAuthBranchRoles = (ts: TsModule, sf: TsSourceFile, body: tsModule.Block, extraAuthExprRe?: RegExp): ReadonlyMap<TsExpression, AuthBranchRole> => {
  const roles = new Map<TsExpression, AuthBranchRole>(),
    bindings = new Set<string>()
  walkStmts(
    ts,
    sf,
    body.statements,
    (s) => recordCallBindings(ts, sf, s, bindings),
    (s) => {
      const role = refsBindings(ts, s.expression, bindings) || (extraAuthExprRe !== undefined && extraAuthExprRe.test(s.expression.getText(sf))) ? roleOfIf(ts, sf, s) : undefined
      if (role !== undefined) roles.set(s.expression, role)
    }
  )
  return roles
}
const scanWriteOrRole = (
  ts: TsModule,
  sf: TsSourceFile,
  stmts: readonly TsStatement[],
  isWrite: (n: TsNode) => boolean,
  localFns: LocalAuthFnMap,
  bindings: Set<string>,
  initAuthed: boolean,
  authFunctions?: ReadonlySet<string>
): { ok: boolean; authed: boolean } => {
  let authed = initAuthed
  const bodyOf = (s: TsStatement): readonly TsStatement[] => (ts.isBlock(s) ? s.statements : [s])
  for (const s of stmts) {
    if (ts.isVariableStatement(s)) {
      if (!authed && containsWrite(ts, s, isWrite)) return { ok: false, authed }
      recordCallBindings(ts, sf, s, bindings)
    } else if (ts.isExpressionStatement(s)) {
      const inner = unwrapVal(ts, s.expression)
      if (ts.isCallExpression(inner) && isVerifiedAuthCall(ts, sf, inner, localFns, authFunctions)) {
        authed = true
        continue
      }
      if (!authed && containsWrite(ts, s, isWrite)) return { ok: false, authed }
    } else if (ts.isIfStatement(s)) {
      const role = refsBindings(ts, s.expression, bindings) ? roleOfIf(ts, sf, s) : undefined
      if (role === "auth-guard-negated") {
        if (containsWrite(ts, s.thenStatement, isWrite)) return { ok: false, authed }
        authed = true
      } else if (role === "auth-guard-positive") {
        if (
          !scanWriteOrRole(ts, sf, bodyOf(s.thenStatement), isWrite, localFns, bindings, true, authFunctions).ok ||
          (s.elseStatement && !scanReject(ts, sf, s.elseStatement).ok && !scanWriteOrRole(ts, sf, bodyOf(s.elseStatement), isWrite, localFns, bindings, authed, authFunctions).ok)
        )
          return { ok: false, authed }
      } else if (!authed && containsWrite(ts, s, isWrite)) return { ok: false, authed }
    } else if (ts.isTryStatement(s)) {
      const t = scanWriteOrRole(ts, sf, s.tryBlock.statements, isWrite, localFns, bindings, authed, authFunctions)
      if (!t.ok || (s.catchClause && !scanWriteOrRole(ts, sf, s.catchClause.block.statements, isWrite, localFns, bindings, authed, authFunctions).ok)) return { ok: false, authed }
      authed = t.authed
    } else if (!authed && containsWrite(ts, s, isWrite)) return { ok: false, authed }
  }
  return { ok: true, authed }
}
/** Check whether every write in `body` is dominated by a real guard call or guarded return-value check. */
export const hasDominatingAuthGuard = (
  ts: TsModule,
  sf: TsSourceFile,
  body: tsModule.Block,
  localFns: LocalAuthFnMap,
  isWrite: (n: TsNode) => boolean,
  authFunctions?: ReadonlySet<string>
): boolean => {
  const res = scanWriteOrRole(ts, sf, body.statements, isWrite, localFns, new Set<string>(), false, authFunctions)
  return isAuthGuardResultPassing(containsWrite(ts, body, isWrite), res.ok, res.authed)
}
