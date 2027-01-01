// AST extractor for HTTP double-response, unauthenticated mutation, and error-middleware order obligations.
import { lineOf, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { analyzeDoubleResponse, isHandlerFn } from "./extract-double-response"
import {
  classifyAuthMiddleware,
  collectAuthBranchRoles,
  collectLocalAuthFns,
  hasDominatingAuthGuard,
  isVerifiedAuthCall,
  type LocalAuthFnMap,
} from "../../verify/auth-guard-analysis"
import {
  findFailingBranchAssignment,
  formatBranchCounterexample,
  lowerBodyToCfg,
  type CfgBranchRole,
  type CfgClassifier,
  type CfgLowering,
  type CfgStmt,
} from "../../verify/symbolic-cfg"

export type HttpAstRuleId = "http/double-response" | "http/unauthenticated-mutation"
export type HttpVerb = "GET" | "HEAD" | "OPTIONS" | "POST" | "PUT" | "PATCH" | "DELETE"

export interface HttpAstObligation {
  readonly ruleId: HttpAstRuleId | "http/error-middleware-order"
  readonly file: string
  readonly line: number
  readonly symbol: string
  readonly safe: boolean
  readonly message: string
  readonly method?: HttpVerb
  readonly errOrder?: number
  readonly lastRouteOrder?: number
  readonly counterexample?: string
  readonly cfg?: CfgLowering
  readonly hasMiddlewareAuth?: boolean
}

const HTTP_IMPORT_RE = /["'](?:express|fastify|hono|koa|@trpc\/server)(?:\/[^"']*)?["']/
const ALL_ROUTE_METHODS = new Set(["get", "post", "put", "patch", "delete", "all"])
const MUTATING_METHODS = new Set(["post", "put", "patch", "delete"])
const AUTH_EXPR_RE = /\b(?:req\.(?:user|session|auth)|ctx\.(?:user|session|auth)|c\.get\(\s*["'](?:user|session)["']|isAuthenticated)\b/
const WRITE_METHOD_NAMES = new Set([
  "create",
  "insert",
  "update",
  "delete",
  "destroy",
  "save",
  "upsert",
  "remove",
  "set",
  "execute",
  "writeFile",
  "writeFileSync",
  "push",
  "splice",
])
const WRITE_RECV_RE = /(?:db|prisma|repo|store|collection|table|users|items|orders|records|model|fs|promises|sql)/i
const VERB_MAP: Readonly<Record<string, HttpVerb>> = { get: "GET", head: "HEAD", options: "OPTIONS", post: "POST", put: "PUT", patch: "PATCH", delete: "DELETE" }

const all = (xs: readonly boolean[]): boolean => xs.every(Boolean)
const any = (xs: readonly boolean[]): boolean => xs.some(Boolean)

/** Fast predicate checking whether a source file imports Express, Fastify, Hono, Koa, or tRPC. */
export const hasHttpImportCue = (code: string): boolean => HTTP_IMPORT_RE.test(code)

const emitDoubleResponse = (ts: TsModule, sf: TsSourceFile, filePath: string, symbol: string, body: import("typescript").Block, out: HttpAstObligation[]): void => {
  const res = analyzeDoubleResponse(ts, sf, symbol, body)
  if (res !== undefined) out.push({ ruleId: "http/double-response", file: filePath, symbol, ...res })
}

const isWriteCall = (ts: TsModule, n: TsNode): boolean => {
  if (!ts.isCallExpression(n)) return false
  if (!ts.isPropertyAccessExpression(n.expression)) return false
  return all([WRITE_METHOD_NAMES.has(n.expression.name.text), WRITE_RECV_RE.test(n.expression.expression.getText())])
}

const hasDataWrite = (ts: TsModule, body: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (isWriteCall(ts, n)) found = true
    ts.forEachChild(n, visit)
  }
  visit(body)
  return found
}

const isAuthMiddlewareArg = (ts: TsModule, sf: TsSourceFile, arg: TsExpression, localFns: LocalAuthFnMap, authFns?: ReadonlySet<string>): boolean =>
  classifyAuthMiddleware(ts, sf, arg, localFns, authFns) === "verified-guard"

const isTrpcProtected = (call: import("typescript").CallExpression): boolean => /(?:protected|authed|admin)Procedure|\.use\([^)]*auth/i.test(call.getText())

const mutationMessage = (method: HttpVerb, symbol: string, safe: boolean): string =>
  safe
    ? `Mutating route ${method} "${symbol}" is guarded by auth middleware or in-handler check.`
    : `Mutating route ${method} "${symbol}" writes data without dominating authentication middleware or check.`

const makeHttpAuthClassifier = (localFns: LocalAuthFnMap, branchRoles: ReadonlyMap<TsExpression, CfgBranchRole>, authFns?: ReadonlySet<string>): CfgClassifier => ({
  classifyNode: (ts, sf, n) => {
    if (!ts.isCallExpression(n)) return []
    if (isVerifiedAuthCall(ts, sf, n, localFns, authFns)) return [{ kind: "event", event: "auth-check", line: lineOf(sf, n), label: n.expression.getText(sf).replace(/\s+/g, " ") }]
    if (isWriteCall(ts, n)) return [{ kind: "event", event: "db-write", line: lineOf(sf, n), label: n.expression.getText(sf).replace(/\s+/g, " ") }]
    return []
  },
  classifyBranchRole: (_ts, _sf, cond) => branchRoles.get(cond) ?? "none",
})

const simulateHttpAuth = (stmts: readonly CfgStmt[], env: ReadonlyMap<string, boolean>, initAuth: boolean): { line: number; label: string } | undefined => {
  let auth = initAuth
  let exited = false
  let hit: { line: number; label: string } | undefined
  const run = (list: readonly CfgStmt[]): void => {
    for (const s of list) {
      if (s.kind === "event") {
        if (exited) continue
        if (s.event === "auth-check") auth = true
        if (s.event === "db-write" && !auth && hit === undefined) hit = { line: s.line, label: s.label }
      } else if (s.kind === "return" || s.kind === "throw") {
        exited = true
      } else if (s.kind === "if") {
        if (exited) continue
        const take = env.get(s.branch.varName) === true
        if (take) {
          if (s.branch.role === "auth-guard-positive") auth = true
          run(s.thenBody)
        } else {
          if (s.branch.role === "auth-guard-negated") auth = true
          run(s.elseBody)
        }
      } else if (s.kind === "switch") {
        if (exited) continue
        const c = s.cases.find((item) => env.get(item.branch.varName) === true)
        run(c !== undefined ? c.body : s.defaultBody)
      } else if (s.kind === "try") {
        if (exited) continue
        if (env.get(s.catchBranch.varName) === true && s.catchBody.length > 0) run(s.catchBody)
        else run(s.tryBody)
      }
    }
  }
  run(stmts)
  return hit
}

const emitMutationObligation = (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  method: HttpVerb,
  symbol: string,
  body: import("typescript").Block,
  authProtected: boolean,
  line: number,
  localFns: LocalAuthFnMap,
  out: HttpAstObligation[],
  authFns?: ReadonlySet<string>
): void => {
  if (!hasDataWrite(ts, body)) return
  const branchRoles = collectAuthBranchRoles(ts, sf, body, AUTH_EXPR_RE)
  const cfg = lowerBodyToCfg(ts, sf, body, makeHttpAuthClassifier(localFns, branchRoles, authFns))
  const failingEnv = findFailingBranchAssignment(cfg, (env) => simulateHttpAuth(cfg.stmts, env, authProtected) !== undefined)
  const safe = cfg.overBudget ? any([authProtected, hasDominatingAuthGuard(ts, sf, body, localFns, (n) => isWriteCall(ts, n), authFns)]) : failingEnv === undefined
  const hit = failingEnv !== undefined ? simulateHttpAuth(cfg.stmts, failingEnv, authProtected) : undefined
  const summary = hit !== undefined ? `line ${hit.line} ${hit.label} runs unauthenticated` : `Unauthenticated ${method} request reaches data write in "${symbol}".`
  out.push({
    ruleId: "http/unauthenticated-mutation",
    file: filePath,
    line,
    symbol,
    method,
    safe,
    cfg,
    hasMiddlewareAuth: authProtected,
    message: mutationMessage(method, symbol, safe),
    ...(!safe ? { counterexample: formatBranchCounterexample(cfg, undefined, summary, failingEnv) } : {}),
  })
}

const isRouteCall = (ts: TsModule, node: TsNode): node is import("typescript").CallExpression & { readonly expression: import("typescript").PropertyAccessExpression } =>
  all([ts.isCallExpression(node), ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression)])

const isErrorHandlerFn = (ts: TsModule, arg: TsExpression): boolean => all([isHandlerFn(ts, arg), isHandlerFn(ts, arg) && arg.parameters.length === 4])

const isUseCall = (ts: TsModule, call: import("typescript").CallExpression): boolean =>
  all([ts.isPropertyAccessExpression(call.expression), ts.isPropertyAccessExpression(call.expression) && call.expression.name.text === "use"])

const routePathLabel = (call: import("typescript").CallExpression): string => {
  const first = call.arguments[0]
  return first !== undefined ? first.getText().replaceAll(/^["'`]|["'`]$/g, "") : "route"
}

const PUBLIC_ROUTE_RE = /^\/(?:api\/)?(?:v\d+\/)?(?:sign-?up|sign-?in|log-?in|log-?out|register|auth|webhooks?|health|csrf|reset-password|forgot-password)(?:\/|$)/i

const verbFor = (m: string): HttpVerb => VERB_MAP[m] ?? "POST"

const isBlockHandler = (
  ts: TsModule,
  handler: import("typescript").ArrowFunction | import("typescript").FunctionExpression | undefined
): handler is (import("typescript").ArrowFunction | import("typescript").FunctionExpression) & { readonly body: import("typescript").Block } =>
  handler !== undefined ? ts.isBlock(handler.body) : false

const inspectRouteCall = (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  call: import("typescript").CallExpression & { readonly expression: import("typescript").PropertyAccessExpression },
  globalAuth: boolean,
  localFns: LocalAuthFnMap,
  out: HttpAstObligation[],
  authFns?: ReadonlySet<string>
): void => {
  const m = call.expression.name.text
  if (!ALL_ROUTE_METHODS.has(m)) return
  const handlers = call.arguments.filter((a) => isHandlerFn(ts, a))
  const handler = handlers[handlers.length - 1]
  if (!isBlockHandler(ts, handler)) return
  const routeAuth = any([globalAuth, call.arguments.slice(1, call.arguments.length - 1).some((a) => isAuthMiddlewareArg(ts, sf, a, localFns, authFns))])
  const rawPath = routePathLabel(call)
  const label = `${m.toUpperCase()} ${rawPath}`
  emitDoubleResponse(ts, sf, filePath, label, handler.body, out)
  if (MUTATING_METHODS.has(m) && !PUBLIC_ROUTE_RE.test(rawPath)) {
    emitMutationObligation(ts, sf, filePath, verbFor(m), label, handler.body, routeAuth, lineOf(sf, call.getStart(sf)), localFns, out, authFns)
  }
}

const isTrpcMutationCall = (ts: TsModule, call: import("typescript").CallExpression): boolean =>
  all([ts.isPropertyAccessExpression(call.expression), ts.isPropertyAccessExpression(call.expression) && call.expression.name.text === "mutation"])

const inspectTrpcMutation = (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  call: import("typescript").CallExpression,
  localFns: LocalAuthFnMap,
  out: HttpAstObligation[],
  authFns?: ReadonlySet<string>
): void => {
  if (!isTrpcMutationCall(ts, call)) return
  const handler = call.arguments.find((a) => isHandlerFn(ts, a))
  if (handler === undefined || !ts.isBlock(handler.body)) return
  emitMutationObligation(ts, sf, filePath, "POST", "tRPC.mutation", handler.body, isTrpcProtected(call), lineOf(sf, call.getStart(sf)), localFns, out, authFns)
}

const errorOrderMessage = (safe: boolean): string =>
  safe ? "Error middleware is registered after all routes." : "4-arg error middleware is registered before routes and will not catch their errors."

const recordErrorOrder = (filePath: string, errLines: readonly { readonly idx: number; readonly line: number }[], lastRouteIdx: number, out: HttpAstObligation[]): void => {
  if (lastRouteIdx < 0) return
  for (const e of errLines) {
    const safe = e.idx > lastRouteIdx
    out.push({
      ruleId: "http/error-middleware-order",
      file: filePath,
      line: e.line,
      symbol: "errorMiddleware",
      safe,
      errOrder: e.idx,
      lastRouteOrder: lastRouteIdx,
      message: errorOrderMessage(safe),
    })
  }
}

interface ScanState {
  idx: number
  globalAuth: boolean
  lastRouteIdx: number
  errLines: { idx: number; line: number }[]
}
const trackUseCall = (
  ts: TsModule,
  sf: TsSourceFile,
  call: import("typescript").CallExpression,
  localFns: LocalAuthFnMap,
  state: ScanState,
  authFns?: ReadonlySet<string>
): void => {
  if (!isUseCall(ts, call)) return
  if (call.arguments.some((a) => isAuthMiddlewareArg(ts, sf, a, localFns, authFns))) state.globalAuth = true
  if (call.arguments.some((a) => isErrorHandlerFn(ts, a))) state.errLines.push({ idx: state.idx, line: lineOf(sf, call.getStart(sf)) })
}
const collectTopCall = (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  call: import("typescript").CallExpression,
  localFns: LocalAuthFnMap,
  state: ScanState,
  out: HttpAstObligation[],
  authFns?: ReadonlySet<string>
): void => {
  state.idx += 1
  trackUseCall(ts, sf, call, localFns, state, authFns)
  if (isRouteCall(ts, call)) {
    if (ALL_ROUTE_METHODS.has(call.expression.name.text)) state.lastRouteIdx = state.idx
    inspectRouteCall(ts, sf, filePath, call, state.globalAuth, localFns, out, authFns)
  }
  inspectTrpcMutation(ts, sf, filePath, call, localFns, out, authFns)
}
/** Extract HTTP double-response, unauthenticated mutation, and error-middleware order obligations from one file. */
export const extractHttpAstObligations = (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  opts?: { readonly authFunctions?: readonly string[] }
): readonly HttpAstObligation[] => {
  const out: HttpAstObligation[] = []
  const localFns = collectLocalAuthFns(ts, sf)
  const authFns = opts?.authFunctions !== undefined && opts.authFunctions.length > 0 ? new Set(opts.authFunctions) : undefined
  const state: ScanState = { idx: 0, globalAuth: false, lastRouteIdx: -1, errLines: [] }
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) collectTopCall(ts, sf, filePath, n, localFns, state, out, authFns)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  recordErrorOrder(filePath, state.errLines, state.lastRouteIdx, out)
  return out
}
