// TypeScript AST extractor for Next.js Server Actions, cache isolation, Route Handlers, and swallowed control-flow signals.
import { getCachedAst, lineOf, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { findFailingBranchAssignment, formatBranchCounterexample, lowerBodyToCfg } from "../../verify/symbolic-cfg"
import {
  MUTATING_HTTP_METHODS,
  NEXTJS_CUE_RE,
  NEXTJS_RULE_IDS,
  RETHROW_HELPERS,
  ROUTE_FILE_RE,
  TENANT_FETCHERS,
  TENANT_IDENT_RE,
  authMessageFor,
  collectExportedHandlers,
  collectLocalFns,
  collectPrincipalBindings,
  createNextjsAuthClassifier,
  extractFnName,
  firstAuthPos,
  firstMutation,
  hasBodyDirective,
  hasLeadingDirective,
  isFn,
  isTopLevelExportedFn,
  nextjsSignalClassifier,
  paramNamesOf,
  preserveSwallowedCatches,
  pushOb,
  signalMessage,
  signalNameOf,
  simulateAuthCfg,
  simulateSignalCfg,
  walkLocal,
  type CallNode,
  type CatchNode,
  type FnNode,
  type NextjsAuthOptions,
  type NextjsObligation,
  type NextjsRuleId,
  type NextjsSignalKind,
} from "./extract-helpers"

export { NEXTJS_RULE_IDS, type NextjsAuthOptions, type NextjsObligation, type NextjsRuleId, type NextjsSignalKind }

/** Fast regex cue check for Next.js Server files or App Router `route.*` handlers. */
export const hasNextjsCue = (filePath: string, code: string): boolean => ROUTE_FILE_RE.test(filePath) || NEXTJS_CUE_RE.test(code)

interface AuthExtractCtx {
  readonly localFns: ReadonlyMap<string, FnNode>
  readonly authFunctions?: ReadonlySet<string>
}

const emitAuthCheckOb = (
  ts: TsModule,
  obs: NextjsObligation[],
  sf: TsSourceFile,
  file: string,
  ruleId: NextjsRuleId,
  subject: string,
  fnBody: TsNode,
  mutNode: TsNode,
  authCtx: AuthExtractCtx
): void => {
  const principalBindings = collectPrincipalBindings(ts, sf, fnBody, authCtx.localFns)
  const authPos = firstAuthPos(ts, sf, fnBody, authCtx.localFns, principalBindings, authCtx.authFunctions)
  const rawCfg = lowerBodyToCfg(ts, sf, fnBody, createNextjsAuthClassifier(authCtx.localFns, principalBindings, authCtx.authFunctions))
  const cfg = preserveSwallowedCatches(ts, sf, fnBody, rawCfg)
  const failingEnv = findFailingBranchAssignment(cfg, (env) => simulateAuthCfg(cfg.stmts, env) !== undefined)
  const safe = cfg.overBudget ? authPos !== undefined && authPos < mutNode.getStart(sf) : failingEnv === undefined
  const hit = failingEnv !== undefined ? simulateAuthCfg(cfg.stmts, failingEnv) : undefined
  const summary =
    hit !== undefined
      ? `line ${hit.line} ${hit.label} runs unauthenticated`
      : `An unauthenticated caller can invoke "${subject}" and run a database write before any auth check executes.`
  const counterexample = safe ? undefined : formatBranchCounterexample(cfg, undefined, summary, failingEnv)
  const message = authMessageFor(ruleId === "nextjs/server-action-auth" ? "Server Action" : "Route Handler", subject, safe, authPos !== undefined)
  pushOb(obs, sf, file, mutNode, { ruleId, subject, safe, message, cfg, ...(counterexample !== undefined ? { counterexample } : {}) })
}

const checkServerActionFn = (ts: TsModule, sf: TsSourceFile, file: string, fn: FnNode, obs: NextjsObligation[], authCtx: AuthExtractCtx): void => {
  if (fn.body === undefined) return
  const mutNode = firstMutation(ts, fn.body)
  if (mutNode === undefined) return
  emitAuthCheckOb(ts, obs, sf, file, "nextjs/server-action-auth", extractFnName(ts, fn), fn.body, mutNode, authCtx)
}

const isTargetActionBody = (ts: TsModule, fileUseServer: boolean, n: FnNode): boolean => hasBodyDirective(ts, n, "use server") || (fileUseServer && isTopLevelExportedFn(ts, n))
const isActionTarget = (ts: TsModule, fileUseServer: boolean, n: TsNode): n is FnNode => isFn(ts, n) && n.body !== undefined && isTargetActionBody(ts, fileUseServer, n)

const collectServerActions = (ts: TsModule, sf: TsSourceFile, file: string, obs: NextjsObligation[], authCtx: AuthExtractCtx): void => {
  const fileUseServer = hasLeadingDirective(ts, sf.statements, "use server")
  const visit = (n: TsNode): void => {
    if (isActionTarget(ts, fileUseServer, n)) checkServerActionFn(ts, sf, file, n, obs, authCtx)
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const checkMutatingHandler = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  h: { readonly name: string; readonly fn: FnNode },
  obs: NextjsObligation[],
  authCtx: AuthExtractCtx
): void => {
  if (!MUTATING_HTTP_METHODS.has(h.name) || h.fn.body === undefined) return
  const mutNode = firstMutation(ts, h.fn.body)
  if (mutNode !== undefined) emitAuthCheckOb(ts, obs, sf, file, "nextjs/route-handler-auth", h.name, h.fn.body, mutNode, authCtx)
}

const collectRouteHandlers = (ts: TsModule, sf: TsSourceFile, file: string, obs: NextjsObligation[], authCtx: AuthExtractCtx): void => {
  if (!ROUTE_FILE_RE.test(file)) return
  collectExportedHandlers(ts, sf).forEach((h) => checkMutatingHandler(ts, sf, file, h, obs, authCtx))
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
    if (ts.isIdentifier(n) && !isPropName(ts, n) && !isObjPropKey(ts, n)) keys.add(n.text)
    ts.forEachChild(n, visit)
  }
  visit(keyArg)
  return keys
}

const isScopedRefKeyed = (ref: string, params: ReadonlySet<string>, keyIdents: ReadonlySet<string>): boolean => !TENANT_FETCHERS.has(ref) && (params.has(ref) || keyIdents.has(ref))

const emitCacheOb = (
  obs: NextjsObligation[],
  sf: TsSourceFile,
  file: string,
  node: TsNode,
  label: string,
  refs: readonly string[],
  keyedRefs: readonly string[],
  unkeyed: readonly string[]
): void => {
  const safe = unkeyed.length === 0
  const detail = unkeyed.join(", ")
  const msg = safe
    ? `Cached function "${label}" isolates tenant-scoped state in its cache key/parameters.`
    : `Cached function "${label}" reads tenant-scoped value (${detail}) without including it in cache key or parameters.`
  const ce = safe ? undefined : `Tenant 1 warms "${label}"; tenant 2 receives tenant 1's cached entry because key lacks ${detail}.`
  pushOb(obs, sf, file, node, {
    ruleId: "nextjs/cache-tenant-isolation",
    subject: label,
    safe,
    message: msg,
    tenantRefs: refs,
    keyedRefs,
    ...(ce !== undefined ? { counterexample: ce } : {}),
  })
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
    refs,
    [...new Set([...params, ...keys])].filter((k) => !TENANT_FETCHERS.has(k)),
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
    refs,
    [...params].filter((k) => !TENANT_FETCHERS.has(k)),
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

const emitCaughtSignalOb = (
  ts: TsModule,
  obs: NextjsObligation[],
  sf: TsSourceFile,
  file: string,
  call: CallNode,
  sig: { readonly name: string; readonly kind: NextjsSignalKind },
  clause: CatchNode
): void => {
  const targetLine = lineOf(sf, call)
  const cfg = lowerBodyToCfg(ts, sf, clause.parent, nextjsSignalClassifier)
  const failingEnv = findFailingBranchAssignment(cfg, (env) => simulateSignalCfg(cfg.stmts, targetLine, env))
  const rethrows = cfg.overBudget ? catchRethrows(ts, clause) : failingEnv === undefined
  const summary = `${sig.name}() at line ${targetLine} throws a Next.js control-flow exception swallowed by catch at line ${lineOf(sf, clause)}`
  const ce = rethrows ? {} : { counterexample: formatBranchCounterexample(cfg, undefined, summary, failingEnv) }
  pushOb(obs, sf, file, call, {
    ruleId: "nextjs/redirect-swallowed",
    subject: sig.name,
    safe: rethrows,
    signalKind: sig.kind,
    catchMode: rethrows ? "RethrowsSignal" : "SwallowsSignal",
    targetLine,
    cfg,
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
  const targetLine = lineOf(sf, call)
  const cfg = lowerBodyToCfg(ts, sf, call.parent ?? call, nextjsSignalClassifier)
  pushOb(obs, sf, file, call, {
    ruleId: "nextjs/redirect-swallowed",
    subject: sig.name,
    safe: true,
    signalKind: sig.kind,
    catchMode: "OutsideTry",
    targetLine,
    cfg,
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
  existingSf?: TsSourceFile,
  authOpts?: NextjsAuthOptions
): readonly NextjsObligation[] => {
  if (!hasNextjsCue(filePath, code)) return []
  const sf = existingSf ?? getCachedAst(ts, astCache, filePath, code)
  const authCtx: AuthExtractCtx = {
    localFns: collectLocalFns(ts, sf),
    ...(authOpts?.authFunctions !== undefined && authOpts.authFunctions.length > 0 ? { authFunctions: new Set(authOpts.authFunctions) } : {}),
  }
  const obs: NextjsObligation[] = []
  collectServerActions(ts, sf, filePath, obs, authCtx)
  collectRouteHandlers(ts, sf, filePath, obs, authCtx)
  collectCacheObs(ts, sf, filePath, obs)
  collectSignalObs(ts, sf, filePath, obs)
  return obs
}
