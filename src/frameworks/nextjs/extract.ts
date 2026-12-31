// lemmascript-exempt(io-adapter): TypeScript AST extractor for Next.js Server Actions, cache isolation, Route Handlers, and swallowed control-flow signals.
import { getCachedAst, lineOf, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"

export type NextjsRuleId = "nextjs/server-action-auth" | "nextjs/cache-tenant-isolation" | "nextjs/redirect-swallowed" | "nextjs/route-handler-auth"

export const NEXTJS_RULE_IDS: readonly NextjsRuleId[] = ["nextjs/server-action-auth", "nextjs/cache-tenant-isolation", "nextjs/redirect-swallowed", "nextjs/route-handler-auth"]

export type NextjsSignalKind = "RedirectSignal" | "NotFoundSignal" | "ForbiddenSignal" | "UnauthorizedSignal"

export interface NextjsObligation {
  readonly ruleId: NextjsRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly safe: boolean
  readonly message: string
  readonly counterexample?: string
  readonly signalKind?: NextjsSignalKind
  readonly catchMode?: "OutsideTry" | "RethrowsSignal" | "SwallowsSignal"
}

type FnNode = import("typescript").FunctionLikeDeclaration
type CallNode = import("typescript").CallExpression
type CatchNode = import("typescript").CatchClause
type StmtNode = import("typescript").Statement
type TaggedNode = import("typescript").TaggedTemplateExpression

const NEXTJS_CUE_RE = /["']use (?:server|cache)["']|["']next\/(?:cache|navigation|headers|server)["']/
const ROUTE_FILE_RE = /(?:^|\/)route\.[cm]?[jt]sx?$/i
const MUTATING_HTTP_METHODS = new Set(["POST", "PUT", "PATCH", "DELETE"])
const WRITE_METHODS = new Set(["insert", "update", "delete", "create", "upsert", "createMany", "updateMany", "deleteMany"])
const DB_ROOTS = new Set(["prisma", "db", "sql", "tx", "knex", "drizzle"])
const AUTH_CALLEES = new Set([
  "auth",
  "getSession",
  "getServerSession",
  "currentUser",
  "getUser",
  "getCurrentUser",
  "validateRequest",
  "requireAuth",
  "verifySession",
  "requireUser",
  "assertAuth",
  "getAuth",
  "authz",
])
const TENANT_IDENT_RE = /^(?:tenantId|tenant_id|userId|user_id|orgId|org_id|organizationId|accountId|workspaceId|teamId|session|currentUser|user)$/
const TENANT_FETCHERS = new Set(["auth", "getSession", "getServerSession", "currentUser", "cookies", "headers"])
const SQL_WRITE_RE = /\b(?:INSERT|UPDATE|DELETE|ALTER|DROP|TRUNCATE)\b/i
const RETHROW_HELPERS = new Set(["unstable_rethrow", "isRedirectError", "isNotFoundError", "isForbiddenError", "isUnauthorizedError"])
const CONTROL_FLOW_SIGNALS: Readonly<Record<string, NextjsSignalKind>> = {
  redirect: "RedirectSignal",
  permanentRedirect: "RedirectSignal",
  notFound: "NotFoundSignal",
  forbidden: "ForbiddenSignal",
  unauthorized: "UnauthorizedSignal",
}

/** Fast regex cue check for Next.js Server files or App Router `route.*` handlers. */
export const hasNextjsCue = (filePath: string, code: string): boolean => ROUTE_FILE_RE.test(filePath) || NEXTJS_CUE_RE.test(code)

const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const isDirective = (ts: TsModule, stmt: StmtNode, value: string): boolean =>
  ts.isExpressionStatement(stmt) && ts.isStringLiteral(stmt.expression) && stmt.expression.text === value
const hasLeadingDirective = (ts: TsModule, stmts: readonly StmtNode[], value: string): boolean => stmts.length > 0 && isDirective(ts, stmts[0]!, value)
const hasBodyDirective = (ts: TsModule, fn: FnNode, value: string): boolean => fn.body !== undefined && ts.isBlock(fn.body) && hasLeadingDirective(ts, fn.body.statements, value)
const hasExportMod = (ts: TsModule, n: TsNode): boolean => ts.canHaveModifiers(n) && (ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false)

const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
  const step = (n: TsNode): void => {
    if (n !== root && isFn(ts, n)) return
    visit(n)
    ts.forEachChild(n, step)
  }
  step(root)
}

const pushOb = (obs: NextjsObligation[], sf: TsSourceFile, file: string, node: TsNode, info: Omit<NextjsObligation, "file" | "line">): void => {
  obs.push({ ...info, file, line: lineOf(sf, node) })
}

const rootIdentName = (ts: TsModule, expr: TsExpression): string | undefined => {
  let cur = unwrapExpr(ts, expr)
  while (ts.isPropertyAccessExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return ts.isIdentifier(cur) ? cur.text : undefined
}

const isWriteMember = (name: string, root: string | undefined): boolean => WRITE_METHODS.has(name) || (root !== undefined && DB_ROOTS.has(root) && name === "execute")

const isWriteCall = (ts: TsModule, call: CallNode): boolean => {
  const callee = unwrapExpr(ts, call.expression)
  if (!ts.isPropertyAccessExpression(callee)) return false
  return isWriteMember(callee.name.text, rootIdentName(ts, callee.expression))
}

const templateText = (ts: TsModule, node: TaggedNode): string => (ts.isNoSubstitutionTemplateLiteral(node.template) ? node.template.text : node.template.head.text)

const isSqlWriteTemplate = (ts: TsModule, node: TaggedNode): boolean => {
  const tag = unwrapExpr(ts, node.tag)
  return ts.isIdentifier(tag) && tag.text === "sql" && SQL_WRITE_RE.test(templateText(ts, node))
}

const isMutationNode = (ts: TsModule, n: TsNode): boolean => (ts.isCallExpression(n) && isWriteCall(ts, n)) || (ts.isTaggedTemplateExpression(n) && isSqlWriteTemplate(ts, n))

const firstMutation = (ts: TsModule, root: TsNode): TsNode | undefined => {
  let hit: TsNode | undefined
  walkLocal(ts, root, (n) => {
    const found = hit === undefined && isMutationNode(ts, n)
    if (found) hit = n
  })
  return hit
}

const pickAuthName = (name: string): string | undefined => (AUTH_CALLEES.has(name) ? name : undefined)

const authCalleeName = (ts: TsModule, call: CallNode): string | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(callee)) return pickAuthName(callee.text)
  return ts.isPropertyAccessExpression(callee) ? pickAuthName(callee.name.text) : undefined
}

const minPos = (cur: number | undefined, next: number): number => (cur === undefined || next < cur ? next : cur)

const firstAuthPos = (ts: TsModule, sf: TsSourceFile, root: TsNode): number | undefined => {
  let earliest: number | undefined
  walkLocal(ts, root, (n) => {
    if (ts.isCallExpression(n) && authCalleeName(ts, n) !== undefined) earliest = minPos(earliest, n.getStart(sf))
  })
  return earliest
}

const paramNamesOf = (ts: TsModule, fn: FnNode): ReadonlySet<string> => {
  const out = new Set<string>()
  const collect = (pat: import("typescript").BindingName): void => {
    if (ts.isIdentifier(pat)) out.add(pat.text)
    else pat.elements.forEach((el) => (ts.isBindingElement(el) ? collect(el.name) : undefined))
  }
  fn.parameters.forEach((p) => collect(p.name))
  return out
}

const varParentName = (ts: TsModule, node: TsNode): string => (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) ? node.name.text : "anonymous")

const extractFnName = (ts: TsModule, fn: FnNode): string => (fn.name !== undefined && ts.isIdentifier(fn.name) ? fn.name.text : varParentName(ts, fn.parent))

const isExportedStmtFn = (ts: TsModule, s: StmtNode): import("typescript").FunctionDeclaration | undefined => {
  if (ts.isFunctionDeclaration(s) && hasExportMod(ts, s)) return s
  return undefined
}

const varDeclFn = (ts: TsModule, d: import("typescript").VariableDeclaration): { readonly name: string; readonly fn: FnNode } | undefined => {
  if (!ts.isIdentifier(d.name) || d.initializer === undefined) return undefined
  const init = unwrapExpr(ts, d.initializer)
  return isFn(ts, init) ? { name: d.name.text, fn: init } : undefined
}

const exportedVarHandlers = (ts: TsModule, s: StmtNode): { readonly name: string; readonly fn: FnNode }[] => {
  if (!ts.isVariableStatement(s) || !hasExportMod(ts, s)) return []
  return s.declarationList.declarations.flatMap((d) => {
    const hit = varDeclFn(ts, d)
    return hit === undefined ? [] : [hit]
  })
}

const collectExportedHandlers = (ts: TsModule, sf: TsSourceFile): { readonly name: string; readonly fn: FnNode }[] =>
  sf.statements.flatMap((s) => {
    const fn = isExportedStmtFn(ts, s)
    return fn?.name !== undefined ? [{ name: fn.name.text, fn }] : exportedVarHandlers(ts, s)
  })

const authMessageFor = (kindLabel: string, subject: string, safe: boolean, hasAuth: boolean): string => {
  if (safe) return `${kindLabel} "${subject}" verifies authentication before mutating persistent state.`
  return hasAuth
    ? `${kindLabel} "${subject}" calls auth check after a DB mutation. Move auth verification before every write.`
    : `${kindLabel} "${subject}" mutates persistent state without in-handler auth verification.`
}

const authCounterexample = (safe: boolean, subject: string): { readonly counterexample?: string } =>
  safe ? {} : { counterexample: `Unauthenticated caller invokes "${subject}" and executes DbWrite with authChecked == false (unauthWrites == 1).` }

const emitAuthCheckOb = (obs: NextjsObligation[], sf: TsSourceFile, file: string, ruleId: NextjsRuleId, subject: string, mutNode: TsNode, authPos: number | undefined): void => {
  const safe = authPos !== undefined && authPos < mutNode.getStart(sf)
  const kindLabel = ruleId === "nextjs/server-action-auth" ? "Server Action" : "Route Handler"
  const message = authMessageFor(kindLabel, subject, safe, authPos !== undefined)
  pushOb(obs, sf, file, mutNode, { ruleId, subject, safe, message, ...authCounterexample(safe, subject) })
}

const checkServerActionFn = (ts: TsModule, sf: TsSourceFile, file: string, fn: FnNode, obs: NextjsObligation[]): void => {
  if (fn.body === undefined) return
  const mutNode = firstMutation(ts, fn.body)
  if (mutNode === undefined) return
  emitAuthCheckOb(obs, sf, file, "nextjs/server-action-auth", extractFnName(ts, fn), mutNode, firstAuthPos(ts, sf, fn.body))
}

const isTargetActionBody = (ts: TsModule, fileUseServer: boolean, n: FnNode): boolean => hasBodyDirective(ts, n, "use server") || (fileUseServer && isTopLevelExportedFn(ts, n))

const isActionTarget = (ts: TsModule, fileUseServer: boolean, n: TsNode): n is FnNode => isFn(ts, n) && n.body !== undefined && isTargetActionBody(ts, fileUseServer, n)

const isTopLevelExportedFn = (ts: TsModule, fn: FnNode): boolean => {
  if (ts.isFunctionDeclaration(fn)) return hasExportMod(ts, fn)
  const stmt = fn.parent?.parent?.parent
  return stmt !== undefined && ts.isVariableStatement(stmt) && hasExportMod(ts, stmt)
}

const collectServerActions = (ts: TsModule, sf: TsSourceFile, file: string, obs: NextjsObligation[]): void => {
  const fileUseServer = hasLeadingDirective(ts, sf.statements, "use server")
  const visit = (n: TsNode): void => {
    if (isActionTarget(ts, fileUseServer, n)) checkServerActionFn(ts, sf, file, n, obs)
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const checkMutatingHandler = (ts: TsModule, sf: TsSourceFile, file: string, h: { readonly name: string; readonly fn: FnNode }, obs: NextjsObligation[]): void => {
  if (!MUTATING_HTTP_METHODS.has(h.name) || h.fn.body === undefined) return
  const mutNode = firstMutation(ts, h.fn.body)
  if (mutNode !== undefined) emitAuthCheckOb(obs, sf, file, "nextjs/route-handler-auth", h.name, mutNode, firstAuthPos(ts, sf, h.fn.body))
}

const collectRouteHandlers = (ts: TsModule, sf: TsSourceFile, file: string, obs: NextjsObligation[]): void => {
  if (!ROUTE_FILE_RE.test(file)) return
  collectExportedHandlers(ts, sf).forEach((h) => checkMutatingHandler(ts, sf, file, h, obs))
}

const isPropName = (ts: TsModule, n: TsNode): boolean => ts.isPropertyAccessExpression(n.parent) && n.parent.name === n
const isObjPropKey = (ts: TsModule, n: TsNode): boolean => ts.isPropertyAssignment(n.parent) && n.parent.name === n
const isTenantFetcherCall = (ts: TsModule, n: TsNode): string | undefined =>
  ts.isCallExpression(n) && ts.isIdentifier(n.expression) && TENANT_FETCHERS.has(n.expression.text) ? n.expression.text : undefined
const isTenantIdent = (ts: TsModule, n: TsNode): boolean => ts.isIdentifier(n) && TENANT_IDENT_RE.test(n.text) && !isPropName(ts, n) && !isObjPropKey(ts, n)

const isTenantRef = (ts: TsModule, n: TsNode): string | undefined => {
  const fetcher = isTenantFetcherCall(ts, n)
  if (fetcher !== undefined) return fetcher
  return isTenantIdent(ts, n) ? (n as import("typescript").Identifier).text : undefined
}

const collectTenantRefs = (ts: TsModule, root: TsNode): Set<string> => {
  const refs = new Set<string>()
  walkLocal(ts, root, (n) => {
    const ref = isTenantRef(ts, n)
    if (ref !== undefined) refs.add(ref)
  })
  return refs
}

const collectKeyIdents = (ts: TsModule, keyArg: TsExpression | undefined): Set<string> => {
  const keys = new Set<string>()
  if (keyArg === undefined) return keys
  const visit = (n: TsNode): void => {
    if (ts.isIdentifier(n)) keys.add(n.text)
    if (ts.isStringLiteral(n)) keys.add(n.text)
    ts.forEachChild(n, visit)
  }
  visit(keyArg)
  return keys
}

const isScopedRefKeyed = (ref: string, params: ReadonlySet<string>, keyIdents: ReadonlySet<string>): boolean => !TENANT_FETCHERS.has(ref) && (params.has(ref) || keyIdents.has(ref))

const emitCacheOb = (obs: NextjsObligation[], sf: TsSourceFile, file: string, node: TsNode, label: string, unkeyed: readonly string[]): void => {
  const safe = unkeyed.length === 0
  const detail = unkeyed.join(", ")
  const msg = safe
    ? `Cached function "${label}" isolates tenant-scoped state in its cache key/parameters.`
    : `Cached function "${label}" reads tenant-scoped value (${detail}) without including it in cache key or parameters.`
  const ce = safe ? undefined : `Tenant 1 warms "${label}"; tenant 2 receives tenant 1's cached entry because key lacks ${detail}.`
  pushOb(obs, sf, file, node, { ruleId: "nextjs/cache-tenant-isolation", subject: label, safe, message: msg, ...(ce !== undefined ? { counterexample: ce } : {}) })
}

const unwrapCacheFn = (ts: TsModule, arg: TsExpression | undefined): FnNode | undefined => {
  const inner = arg === undefined ? undefined : unwrapExpr(ts, arg)
  return inner !== undefined && isFn(ts, inner) ? inner : undefined
}

const checkUnstableCacheCall = (ts: TsModule, sf: TsSourceFile, file: string, call: CallNode, obs: NextjsObligation[]): void => {
  const fn = unwrapCacheFn(ts, call.arguments[0])
  if (fn?.body === undefined) return
  const refs = [...collectTenantRefs(ts, fn.body)]
  if (refs.length === 0) return
  const params = paramNamesOf(ts, fn)
  const keys = collectKeyIdents(ts, call.arguments[1])
  emitCacheOb(
    obs,
    sf,
    file,
    call,
    "unstable_cache",
    refs.filter((r) => !isScopedRefKeyed(r, params, keys))
  )
}

const checkUseCacheFn = (ts: TsModule, sf: TsSourceFile, file: string, fn: FnNode, obs: NextjsObligation[]): void => {
  if (fn.body === undefined) return
  const refs = [...collectTenantRefs(ts, fn.body)]
  if (refs.length === 0) return
  const params = paramNamesOf(ts, fn)
  emitCacheOb(
    obs,
    sf,
    file,
    fn,
    extractFnName(ts, fn),
    refs.filter((r) => !isScopedRefKeyed(r, params, new Set()))
  )
}

const isTargetUseCacheBody = (ts: TsModule, fileUseCache: boolean, n: FnNode): boolean => hasBodyDirective(ts, n, "use cache") || (fileUseCache && isTopLevelExportedFn(ts, n))

const isUseCacheTarget = (ts: TsModule, fileUseCache: boolean, n: TsNode): n is FnNode => isFn(ts, n) && n.body !== undefined && isTargetUseCacheBody(ts, fileUseCache, n)

const isUnstableCacheCall = (ts: TsModule, n: TsNode): n is CallNode => ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "unstable_cache"

const collectCacheObs = (ts: TsModule, sf: TsSourceFile, file: string, obs: NextjsObligation[]): void => {
  const fileUseCache = hasLeadingDirective(ts, sf.statements, "use cache")
  const visit = (n: TsNode): void => {
    if (isUnstableCacheCall(ts, n)) checkUnstableCacheCall(ts, sf, file, n, obs)
    if (isUseCacheTarget(ts, fileUseCache, n)) checkUseCacheFn(ts, sf, file, n, obs)
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const signalNameOf = (ts: TsModule, call: CallNode): { readonly name: string; readonly kind: NextjsSignalKind } | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  if (!ts.isIdentifier(callee)) return undefined
  const kind = CONTROL_FLOW_SIGNALS[callee.text]
  return kind !== undefined ? { name: callee.text, kind } : undefined
}

const isRethrowNode = (ts: TsModule, n: TsNode): boolean =>
  ts.isThrowStatement(n) || (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && RETHROW_HELPERS.has(n.expression.text))

const catchRethrows = (ts: TsModule, clause: CatchNode): boolean => {
  let ok = false
  walkLocal(ts, clause.block, (n) => {
    if (isRethrowNode(ts, n)) ok = true
  })
  return ok
}

const catchOfTry = (ts: TsModule, parent: TsNode, child: TsNode): CatchNode | undefined => (ts.isTryStatement(parent) && parent.tryBlock === child ? parent.catchClause : undefined)

const isOuterFnNode = (ts: TsModule, cur: TsNode, origin: TsNode): boolean => cur !== origin && isFn(ts, cur)

const findEnclosingCatch = (ts: TsModule, node: TsNode): CatchNode | undefined => {
  let cur: TsNode = node
  while (cur.parent !== undefined) {
    if (isOuterFnNode(ts, cur, node)) return undefined
    const clause = catchOfTry(ts, cur.parent, cur)
    if (clause !== undefined) return clause
    cur = cur.parent
  }
  return undefined
}

const signalMessage = (name: string, rethrows: boolean): string =>
  rethrows
    ? `${name}() inside try/catch is rethrown cleanly via throw/unstable_rethrow/isRedirectError.`
    : `${name}() inside try block is swallowed by catch without rethrowing (unstable_rethrow / isRedirectError / throw).`

const emitCaughtSignalOb = (
  ts: TsModule,
  obs: NextjsObligation[],
  sf: TsSourceFile,
  file: string,
  call: CallNode,
  sig: { readonly name: string; readonly kind: NextjsSignalKind },
  clause: CatchNode
): void => {
  const rethrows = catchRethrows(ts, clause)
  const ce = rethrows ? {} : { counterexample: `${sig.name}() throws ${sig.kind}; catch swallows it so DeliverSignal == false.` }
  pushOb(obs, sf, file, call, {
    ruleId: "nextjs/redirect-swallowed",
    subject: sig.name,
    safe: rethrows,
    signalKind: sig.kind,
    catchMode: rethrows ? "RethrowsSignal" : "SwallowsSignal",
    message: signalMessage(sig.name, rethrows),
    ...ce,
  })
}

const emitSignalOb = (
  ts: TsModule,
  obs: NextjsObligation[],
  sf: TsSourceFile,
  file: string,
  call: CallNode,
  sig: { readonly name: string; readonly kind: NextjsSignalKind },
  clause: CatchNode | undefined
): void => {
  if (clause !== undefined) return emitCaughtSignalOb(ts, obs, sf, file, call, sig, clause)
  pushOb(obs, sf, file, call, {
    ruleId: "nextjs/redirect-swallowed",
    subject: sig.name,
    safe: true,
    signalKind: sig.kind,
    catchMode: "OutsideTry",
    message: `${sig.name}() runs outside try/catch so Next.js receives its control-flow exception.`,
  })
}

const collectSignalObs = (ts: TsModule, sf: TsSourceFile, file: string, obs: NextjsObligation[]): void => {
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) {
      const sig = signalNameOf(ts, n)
      if (sig !== undefined) emitSignalOb(ts, obs, sf, file, n, sig, findEnclosingCatch(ts, n))
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

/** Extract Next.js Server obligations from a parsed `.ts`/`.tsx`/`.js`/`.jsx` file. */
export const extractNextjsObligations = (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  filePath: string,
  code: string,
  existingSf?: TsSourceFile
): readonly NextjsObligation[] => {
  if (!hasNextjsCue(filePath, code)) return []
  const sf = existingSf ?? getCachedAst(ts, astCache, filePath, code)
  const obs: NextjsObligation[] = []
  collectServerActions(ts, sf, filePath, obs)
  collectRouteHandlers(ts, sf, filePath, obs)
  collectCacheObs(ts, sf, filePath, obs)
  collectSignalObs(ts, sf, filePath, obs)
  return obs
}
