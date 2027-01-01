// Shared structural and 1-hop inter-procedural auth guard analyzer backed by the ts-dataflow dominance engine.
import type tsModule from "typescript"
import { resolveLocalTsImport, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "./ast-utils"
import { analyzeAuthFn, dataflowNodeFor, posKey, type AuthCallInfo, type AuthDataflowSpec } from "./auth-guard-dataflow"
import type { DataflowFile, DataflowProgram } from "./ts-dataflow"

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
const AUTH_PRIMITIVE_CALL_RE = /(?:^|\.)(?:auth|getSession|getServerSession|currentUser|getAuth|verifySession|verifyToken|verifyJwt)$/
const AUTH_HEADER_CALL_RE = /(?:^|\.)(?:header|getHeader|get)$/i
const AUTH_HEADER_ARG_RE = /^(?:authorization|cookie|x-api-key|x-auth-token)$/i
const AUTH_HEADER_PROP_RE = /^(?:authorization|cookie)$/i
const AUTH_ERROR_NAME_RE = /(?:unauth|forbid|accessdenied|permission|autherror|authenticationerror|authorizationerror|sessionerror)/i
const AUTH_THROW_MSG_RE =
  /\b(?:401|403|unauth(?:orized|enticated)?|forbidden|not\s+(?:authorized|authenticated)|access\s+denied|invalid\s+(?:token|session|credentials?)|missing\s+(?:auth|token|session|credentials?))\b/i
const NON_AUTH_ROOTS = new Set(["JSON", "Math", "Date", "Object", "Array", "Number", "String", "Boolean", "Buffer", "parseInt", "parseFloat", "console"])
const NON_AUTH_CALLEES = new Set(["formData", "parseBody"])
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
const rootOf = (name: string): string => (name.includes(".") ? name.slice(0, name.indexOf(".")) : name)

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

const isExternalAuthCallVerified = (isGuardedReturn: boolean, inAuthFunctions: boolean): boolean => {
  //@ ensures \result == (isGuardedReturn || inAuthFunctions)
  return isGuardedReturn || inAuthFunctions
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

const isAuthThrowExpr = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): boolean => {
  let [matched, nonAuthStatus] = [false, false]
  const visit = (n: TsNode): void => {
    if (isNestedFn(ts, n)) return
    if (ts.isNewExpression(n) || ts.isCallExpression(n)) {
      const name = calleeNameOf(ts, n.expression, sf)
      if (name !== undefined && AUTH_ERROR_NAME_RE.test(leafOf(name))) matched = true
    } else if (ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) {
      if (AUTH_THROW_MSG_RE.test(n.text)) matched = true
      if (NON_AUTH_STATUS_RE.test(n.text.trim())) nonAuthStatus = true
    } else if (ts.isNumericLiteral(n)) {
      if (AUTH_STATUS_RE.test(n.text)) matched = true
      else if (NON_AUTH_STATUS_RE.test(n.text)) nonAuthStatus = true
    }
    ts.forEachChild(n, visit)
  }
  visit(unwrapExpr(ts, expr))
  return matched && !nonAuthStatus
}

const isHeadersContainer = (ts: TsModule, expr: TsExpression): boolean => {
  const e = unwrapExpr(ts, expr)
  return (ts.isIdentifier(e) && e.text === "headers") || (ts.isPropertyAccessExpression(e) && e.name.text === "headers")
}

const isStrLitAuthHeader = (ts: TsModule, arg: TsExpression | undefined): boolean =>
  arg !== undefined &&
  (ts.isStringLiteral(unwrapExpr(ts, arg)) || ts.isNoSubstitutionTemplateLiteral(unwrapExpr(ts, arg))) &&
  AUTH_HEADER_ARG_RE.test((unwrapExpr(ts, arg) as tsModule.StringLiteralLike).text)

const isAuthHeaderAccess = (ts: TsModule, sf: TsSourceFile, node: TsNode): boolean => {
  if (ts.isPropertyAccessExpression(node)) return AUTH_HEADER_PROP_RE.test(node.name.text) && isHeadersContainer(ts, node.expression)
  if (ts.isElementAccessExpression(node) && isHeadersContainer(ts, node.expression)) return isStrLitAuthHeader(ts, node.argumentExpression)
  if (!ts.isCallExpression(node)) return false
  const callee = calleeNameOf(ts, node.expression, sf)
  return callee !== undefined && AUTH_HEADER_CALL_RE.test(callee) && isStrLitAuthHeader(ts, node.arguments[0])
}

const isKnownAuthSourceCall = (ts: TsModule, sf: TsSourceFile, call: tsModule.CallExpression, authFunctions?: ReadonlySet<string>): boolean => {
  const callee = calleeNameOf(ts, call.expression, sf)
  if (callee === undefined) return false
  return authFunctions?.has(callee) === true || authFunctions?.has(leafOf(callee)) === true || AUTH_PRIMITIVE_CALL_RE.test(callee) || isAuthHeaderAccess(ts, sf, call)
}

const isZeroArgNext = (ts: TsModule, e: TsNode): boolean => ts.isCallExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === "next" && e.arguments.length === 0

const hasNextCall = (ts: TsModule, node: TsNode): boolean => {
  let hit = false
  const visit = (n: TsNode): void => {
    if (hit || (n !== node && isNestedFn(ts, n))) return
    if (isZeroArgNext(ts, n)) hit = true
    else ts.forEachChild(n, visit)
  }
  visit(node)
  return hit
}

const scanReject = (ts: TsModule, sf: TsSourceFile, node: TsNode) => {
  let [exit, authStatus, nonAuthStatus, explicit] = [false, false, false, false]
  const visit = (n: TsNode): void => {
    if (n !== node && isNestedFn(ts, n)) return
    if (ts.isThrowStatement(n)) {
      exit = true
      if (isAuthThrowExpr(ts, sf, n.expression)) explicit = true
    } else if (ts.isReturnStatement(n)) {
      const ret = n.expression !== undefined ? unwrapVal(ts, n.expression) : undefined
      if (!(ret && ts.isCallExpression(ret) && isZeroArgNext(ts, ret))) exit = true
    } else if (ts.isCallExpression(n)) {
      const [name, status] = [calleeNameOf(ts, n.expression, sf), statusArgOf(ts, n)]
      if (name !== undefined && EXIT_CALL_RE.test(leafOf(name))) exit = explicit = true
      if (status !== undefined && AUTH_STATUS_RE.test(status)) authStatus = exit = explicit = true
      else if (status !== undefined && NON_AUTH_STATUS_RE.test(status)) nonAuthStatus = true
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return { ok: isRejectOutcomeOk(authStatus, exit, nonAuthStatus), explicit }
}

const isRejectReturnExpr = (ts: TsModule, sf: TsSourceFile, expr: TsExpression | undefined): boolean => {
  if (expr === undefined) return false
  const r = scanReject(ts, sf, expr)
  return r.ok && r.explicit
}

const isFnLike = (ts: TsModule, node: TsNode | undefined): node is tsModule.FunctionLikeDeclaration =>
  node !== undefined && (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node))

const resolveFn = (ts: TsModule, name: string, localFns: LocalAuthFnMap, authFunctions: ReadonlySet<string> | undefined, depth: number, prog?: DataflowProgram): AuthGuardKind => {
  const local = localFns.get(name) ?? localFns.get(leafOf(name))
  if (local !== undefined) {
    return shouldFollowLocalAuthFn(depth) ? classifyAuthFnBody(ts, local.sf, local.body, localFns, { authFunctions, depth, ...(prog !== undefined ? { prog } : {}) }) : "noop-stub"
  }
  return classifyExternalAuthCall(name, { isGuardedReturn: false, ...(authFunctions !== undefined ? { authFunctions } : {}) })
}

const makeCallClassifier =
  (ts: TsModule, sf: TsSourceFile, localFns: LocalAuthFnMap, authFunctions: ReadonlySet<string> | undefined, depth: number) =>
  (call: tsModule.CallExpression): AuthCallInfo => {
    const name = calleeNameOf(ts, call.expression, sf)
    if (name === undefined) return { kind: "non-auth", throwing: false, labels: [] }
    if (name === "next" || NON_AUTH_ROOTS.has(rootOf(name)) || NON_AUTH_CALLEES.has(leafOf(name))) {
      return { kind: "non-auth", throwing: false, labels: [] }
    }
    if (isAuthHeaderAccess(ts, sf, call)) return { kind: "known", throwing: false, labels: [] }
    const local = localFns.get(name) ?? localFns.get(leafOf(name))
    if (local !== undefined) {
      const kind = shouldFollowLocalAuthFn(depth) ? classifyAuthFnBody(ts, local.sf, local.body, localFns, { authFunctions, depth }) : "noop-stub"
      if (kind === "verified-guard") return { kind: "known", throwing: true, labels: [] }
      if (kind === "unknown") return { kind: "unknown", throwing: true, labels: [name] }
      return { kind: "non-auth", throwing: false, labels: [] }
    }
    if (authFunctions?.has(name) === true || authFunctions?.has(leafOf(name)) === true) {
      return { kind: "known", throwing: true, labels: [] }
    }
    if (isKnownAuthSourceCall(ts, sf, call, authFunctions)) return { kind: "known", throwing: false, labels: [] }
    return { kind: "unknown", throwing: false, labels: [name] }
  }

const makeValueClassifier =
  (ts: TsModule, sf: TsSourceFile) =>
  (expr: TsExpression): AuthCallInfo | undefined =>
    isAuthHeaderAccess(ts, sf, expr) ? { kind: "known", throwing: false, labels: [] } : undefined

const isAsyncFn = (ts: TsModule, node: TsNode): boolean => ts.canHaveModifiers(node) && (ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)

const makeSpec = (
  ts: TsModule,
  sf: TsSourceFile,
  localFns: LocalAuthFnMap,
  authFunctions: ReadonlySet<string> | undefined,
  depth: number,
  isSink: (node: TsNode) => boolean,
  isRejectReturn?: (expr: TsExpression | undefined) => boolean
): AuthDataflowSpec => ({
  classifyCall: makeCallClassifier(ts, sf, localFns, authFunctions, depth),
  classifyValue: makeValueClassifier(ts, sf),
  isSink,
  isTerminatingCall: (call) => {
    const name = calleeNameOf(ts, call.expression, sf)
    return name !== undefined && EXIT_CALL_RE.test(leafOf(name))
  },
  isSyncCall: (call) => {
    const name = calleeNameOf(ts, call.expression, sf)
    const local = name !== undefined ? (localFns.get(name) ?? localFns.get(leafOf(name))) : undefined
    if (local === undefined) return false
    const owner = local.body.parent
    return owner !== undefined && !isAsyncFn(ts, owner) && hasNextCall(ts, local.body)
  },
  ...(isRejectReturn !== undefined ? { isRejectReturn } : {}),
})

const hasAnyWrite = (ts: TsModule, root: TsNode, isWrite: (n: TsNode) => boolean): boolean => {
  let hit = false
  const visit = (n: TsNode): void => {
    if (hit || (n !== root && isNestedFn(ts, n))) return
    if (isWrite(n)) {
      hit = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return hit
}

const isNegatedCondText = (ts: TsModule, cond: TsExpression): boolean => {
  const e = unwrapExpr(ts, cond)
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return true
  if (!ts.isBinaryExpression(e)) return false
  const op = e.operatorToken.kind
  if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken) {
    return e.right.kind === ts.SyntaxKind.NullKeyword || e.left.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(e.right) && e.right.text === "undefined")
  }
  return (
    op === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
    op === ts.SyntaxKind.ExclamationEqualsToken ||
    (op === ts.SyntaxKind.BarBarToken && (isNegatedCondText(ts, e.left) || isNegatedCondText(ts, e.right)))
  )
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

/** Classify an external/imported call with no local body. Never trusts bare `auth()`, `getSession()`, `.protect`, or `require*`/`assert*` names. */
export const classifyExternalAuthCall = (calleeName: string, opts: ExternalAuthCallOptions): AuthGuardKind =>
  isExternalAuthCallVerified(opts.isGuardedReturn, opts.authFunctions?.has(calleeName) === true) ? "verified-guard" : "unchecked-call"

const normRelPath = (p: string): string => p.replaceAll("\\", "/").replace(/^\/+/, "").replace(/^\.\//, "")
const importSpecifiersIn = (ts: TsModule, sf: TsSourceFile): readonly string[] => {
  const out: string[] = []
  for (const s of sf.statements) {
    if (ts.isImportDeclaration(s) && !s.importClause?.isTypeOnly && ts.isStringLiteral(s.moduleSpecifier)) out.push(s.moduleSpecifier.text)
    else if (ts.isExportDeclaration(s) && !s.isTypeOnly && s.moduleSpecifier && ts.isStringLiteral(s.moduleSpecifier)) out.push(s.moduleSpecifier.text)
  }
  return out
}
/** Transitively resolve relative value-imported local files for cross-file auth analysis (bounded BFS). */
export const collectImportedProjectFiles = (
  ts: TsModule,
  entryPath: string,
  entryCode: string,
  projectFiles: readonly DataflowFile[] | undefined,
  maxHops = 4
): readonly DataflowFile[] => {
  const entryNorm = normRelPath(entryPath)
  if (!projectFiles || projectFiles.length === 0) return [{ path: entryPath, code: entryCode }]
  const byRel = new Map<string, DataflowFile>(projectFiles.map((f) => [normRelPath(f.path), f]))
  byRel.set(entryNorm, { path: entryPath, code: entryCode })
  const relSet = new Set(byRel.keys())
  const visited = new Set<string>([entryNorm])
  const out: DataflowFile[] = [{ path: entryPath, code: entryCode }]
  const queue: { readonly rel: string; readonly code: string; readonly depth: number }[] = [{ rel: entryNorm, code: entryCode, depth: 0 }]
  while (queue.length > 0) {
    const cur = queue.shift()!
    if (cur.depth >= maxHops) continue
    const sf = ts.createSourceFile(cur.rel, cur.code, ts.ScriptTarget.ES2022, true)
    for (const spec of importSpecifiersIn(ts, sf)) {
      const hit = resolveLocalTsImport(cur.rel, spec, relSet)
      const f = hit !== undefined && !visited.has(hit) ? byRel.get(hit) : undefined
      if (hit === undefined || f === undefined) continue
      visited.add(hit)
      out.push(f)
      queue.push({ rel: hit, code: f.code, depth: cur.depth + 1 })
    }
  }
  return out
}
const fnBodyOfDecl = (ts: TsModule, d: TsNode): LocalAuthFn | undefined => {
  if (isFnLike(ts, d) && d.body !== undefined) return { sf: d.getSourceFile(), body: d.body }
  if (ts.isVariableDeclaration(d) && d.initializer !== undefined) {
    const init = unwrapExpr(ts, d.initializer)
    if ((ts.isArrowFunction(init) || ts.isFunctionExpression(init)) && init.body !== undefined) return { sf: init.getSourceFile(), body: init.body }
  }
  return undefined
}
/** Collect imported value functions referenced in `sf` by following TypeScript symbol aliases across `prog`. */
export const collectImportedAuthFns = (prog: DataflowProgram, sf: TsSourceFile): LocalAuthFnMap => {
  const out = new Map<string, LocalAuthFn>()
  const add = (ident: tsModule.Identifier): void => {
    const sym = prog.symbolOf(ident)
    const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
    const hit = decl !== undefined ? fnBodyOfDecl(prog.ts, decl) : undefined
    if (hit !== undefined) out.set(ident.text, hit)
  }
  for (const stmt of sf.statements) {
    if (!prog.ts.isImportDeclaration(stmt) || !stmt.importClause || stmt.importClause.isTypeOnly) continue
    if (stmt.importClause.name) add(stmt.importClause.name)
    const nb = stmt.importClause.namedBindings
    if (nb && prog.ts.isNamedImports(nb)) for (const el of nb.elements) if (!el.isTypeOnly) add(el.name)
  }
  return out
}

const matchNodeInSf = <T extends TsNode>(ts: TsModule, psf: TsSourceFile, node: T): T | undefined => {
  if (node.getSourceFile() === psf) return node
  let hit: TsNode | undefined
  const visit = (n: TsNode): void => {
    if (hit !== undefined || n.pos > node.pos || n.end < node.end) return
    if (n.pos === node.pos && n.end === node.end && n.kind === node.kind) hit = n
    else ts.forEachChild(n, visit)
  }
  visit(psf)
  return hit as T | undefined
}
/** Classify a function or middleware body via ts-dataflow dominance, following up to 1 hop of local helper calls. */
export const classifyAuthFnBody = (
  ts: TsModule,
  sf: TsSourceFile,
  body: tsModule.Block | TsExpression,
  localFns: LocalAuthFnMap,
  options: { readonly authFunctions?: ReadonlySet<string>; readonly depth?: number; readonly prog?: DataflowProgram } = {}
): AuthGuardKind => {
  if (ts.isBlock(body) && body.statements.length === 0) return "noop-stub"
  const nextDepth = (options.depth ?? 0) + 1
  if (!ts.isBlock(body)) {
    const u = unwrapVal(ts, body)
    const name = ts.isCallExpression(u) ? calleeNameOf(ts, u.expression, sf) : undefined
    return name !== undefined ? resolveFn(ts, name, localFns, options.authFunctions, nextDepth) : "noop-stub"
  }
  if (!isFnLike(ts, body.parent)) return "unknown"
  const optPsf = options.prog?.getSourceFile(sf.fileName)
  const { prog, node: dfFn } = options.prog && optPsf ? { prog: options.prog, node: matchNodeInSf(ts, optPsf, body.parent) } : dataflowNodeFor(ts, sf, body.parent)
  const psf = prog.getSourceFile(sf.fileName)
  if (!dfFn || !psf) return "unknown"
  const hasNext = hasNextCall(ts, dfFn)
  const spec = makeSpec(ts, psf, localFns, options.authFunctions, nextDepth, (n) => hasNext && isZeroArgNext(ts, n), hasNext ? undefined : (e) => isRejectReturnExpr(ts, psf, e))
  const res = analyzeAuthFn(prog, dfFn, spec, hasNext ? "ops" : "exits")
  if (res.status === "inconclusive") return "unknown"
  if (res.status === "error") return "noop-stub"
  if (!hasNext && res.guardCalls.size === 0 && !scanReject(ts, sf, body).explicit) return "noop-stub"
  return res.sinks.length > 0 ? "verified-guard" : "noop-stub"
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
export const classifyAuthMiddleware = (
  ts: TsModule,
  sf: TsSourceFile,
  arg: TsExpression,
  localFns: LocalAuthFnMap,
  authFunctions?: ReadonlySet<string>,
  prog?: DataflowProgram
): AuthGuardKind => {
  const e = unwrapExpr(ts, arg)
  if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) {
    return classifyAuthFnBody(ts, sf, e.body, localFns, { ...(authFunctions !== undefined ? { authFunctions } : {}), ...(prog !== undefined ? { prog } : {}) })
  }
  const name = calleeNameOf(ts, ts.isCallExpression(e) ? e.expression : e, sf)
  return name !== undefined ? resolveFn(ts, name, localFns, authFunctions, 0, prog) : "unknown"
}

/** Return true if a bare statement call satisfies auth via local guard body or explicit external assertion. */
export const isVerifiedAuthCall = (ts: TsModule, sf: TsSourceFile, call: tsModule.CallExpression, localFns: LocalAuthFnMap, authFunctions?: ReadonlySet<string>): boolean => {
  const name = calleeNameOf(ts, call.expression, sf)
  return name !== undefined && resolveFn(ts, name, localFns, authFunctions, 0) === "verified-guard"
}

/** Collect `if` condition branch roles for dominating return-value guards and auth checks inside a block. */
export const collectAuthBranchRoles = (
  ts: TsModule,
  sf: TsSourceFile,
  body: tsModule.Block,
  extraAuthExprRe?: RegExp,
  authFunctions?: ReadonlySet<string>
): ReadonlyMap<TsExpression, AuthBranchRole> => {
  const roles = new Map<TsExpression, AuthBranchRole>()
  let guardConds: ReadonlyMap<string, boolean> = new Map()
  if (isFnLike(ts, body.parent)) {
    const { prog, node: dfFn } = dataflowNodeFor(ts, sf, body.parent)
    const psf = prog.getSourceFile(sf.fileName)
    if (dfFn !== undefined && psf !== undefined) {
      guardConds = analyzeAuthFn(
        prog,
        dfFn,
        makeSpec(ts, psf, new Map(), authFunctions, 1, () => false),
        "ops"
      ).guardConds
    }
  }
  const visit = (n: TsNode): void => {
    if (n !== body && isNestedFn(ts, n)) return
    if (ts.isIfStatement(n)) {
      const dfPol = guardConds.get(posKey(n.expression))
      if (dfPol !== undefined) {
        roles.set(n.expression, dfPol ? "auth-guard-positive" : "auth-guard-negated")
      } else if (extraAuthExprRe !== undefined && extraAuthExprRe.test(n.expression.getText(sf))) {
        const thenExits = scanReject(ts, sf, n.thenStatement).ok
        const elseExits = n.elseStatement !== undefined && scanReject(ts, sf, n.elseStatement).ok
        const role = classifyIfBranchRole(thenExits, elseExits, isNegatedCondText(ts, n.expression))
        if (role === "auth-guard-negated" || role === "auth-guard-positive") roles.set(n.expression, role)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return roles
}

/** Check whether every write in `body` is dominated by a real guard call or guarded return-value check via ts-dataflow. */
export const hasDominatingAuthGuard = (
  ts: TsModule,
  sf: TsSourceFile,
  body: tsModule.Block,
  localFns: LocalAuthFnMap,
  isWrite: (n: TsNode) => boolean,
  authFunctions?: ReadonlySet<string>
): boolean => {
  const hasWrite = hasAnyWrite(ts, body, isWrite)
  if (!isFnLike(ts, body.parent)) return false
  const { prog, node: dfFn } = dataflowNodeFor(ts, sf, body.parent)
  const psf = prog.getSourceFile(sf.fileName)
  if (dfFn === undefined || psf === undefined) return false
  const res = analyzeAuthFn(prog, dfFn, makeSpec(ts, psf, localFns, authFunctions, 1, isWrite), "ops")
  return isAuthGuardResultPassing(hasWrite, res.status === "proved", res.sinks.length === 0 && res.status === "proved")
}
