// lemmascript-exempt(io-adapter): AST extractor for HTTP double-response, unauthenticated mutation, and error-middleware order obligations.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"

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
}

const HTTP_IMPORT_RE = /["'](?:express|fastify|hono|koa|@trpc\/server)(?:\/[^"']*)?["']/
const ALL_ROUTE_METHODS = new Set(["get", "post", "put", "patch", "delete", "all"])
const MUTATING_METHODS = new Set(["post", "put", "patch", "delete"])
const RESP_SEND_METHODS = new Set(["send", "json", "end", "redirect", "sendStatus", "sendFile"])
const HONO_RESP_METHODS = new Set(["json", "text", "html", "redirect"])
const AUTH_MW_RE = /(?:auth|session|jwt|token|bearer|basic|protect|passport|requireuser|requireadmin|requirerole|verifyjwt|requireauth|isauthenticated)/i
const AUTH_CALL_RE = /\b(?:requireAuth|requireSession|requireUser|requireAdmin|authenticate|verifyJwt|verifyToken|ensureAuth|checkAuth|authorize|getSession)\s*\(/
const AUTH_CHECK_RE = /(?:req\.user|req\.session|ctx\.session|ctx\.user|c\.get\(\s*["'](?:user|session)|!session\b|!user\b|auth|isauthenticated)/i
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

const isHandlerFn = (ts: TsModule, node: TsNode): node is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  any([ts.isArrowFunction(node), ts.isFunctionExpression(node)])

const rootName = (ts: TsModule, expr: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, expr)
  if (ts.isIdentifier(e)) return e.text
  if (ts.isPropertyAccessExpression(e)) return rootName(ts, e.expression)
  return ts.isCallExpression(e) ? rootName(ts, e.expression) : undefined
}

const isRecvSend = (recv: string | undefined, name: string): boolean => any([all([recv === "res", RESP_SEND_METHODS.has(name)]), all([recv === "c", HONO_RESP_METHODS.has(name)])])

const isResSendCall = (ts: TsModule, raw: TsExpression): boolean => {
  const e = unwrapExpr(ts, raw)
  if (!ts.isCallExpression(e)) return false
  if (!ts.isPropertyAccessExpression(e.expression)) return false
  return isRecvSend(rootName(ts, e.expression.expression), e.expression.name.text)
}

const exprContainsResSend = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (any([found, isHandlerFn(ts, n)])) return
    if (all([ts.isCallExpression(n), isResSendCall(ts, n as TsExpression)])) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

interface FlowState {
  readonly sent: "none" | "maybe" | "definitely"
  readonly exited: boolean
  readonly doubleLine?: number
}

const NONE_FLOW: FlowState = { sent: "none", exited: false }
const withLine = (line: number | undefined): { readonly doubleLine?: number } => (line !== undefined ? { doubleLine: line } : {})
const firstLine = (a: FlowState, b: FlowState): number | undefined => (a.doubleLine !== undefined ? a.doubleLine : b.doubleLine)

const combineSeq = (a: FlowState, b: FlowState): FlowState => {
  if (a.exited) return a
  const sent = b.sent === "none" ? a.sent : b.sent
  return { sent, exited: b.exited, ...withLine(firstLine(a, b)) }
}

const mergeBothLive = (a: FlowState, b: FlowState): FlowState => {
  const sent = all([a.sent === "none", b.sent === "none"]) ? "none" : "maybe"
  return { sent, exited: false, ...withLine(firstLine(a, b)) }
}

const mergeBranches = (a: FlowState, b: FlowState): FlowState => {
  const dl = withLine(firstLine(a, b))
  if (all([a.exited, b.exited])) return { sent: "none", exited: true, ...dl }
  if (a.exited) return { sent: b.sent, exited: false, ...dl }
  return b.exited ? { sent: a.sent, exited: false, ...dl } : mergeBothLive(a, b)
}

const nextDoubleLine = (sf: TsSourceFile, stmt: import("typescript").Statement, prior: FlowState): number | undefined => {
  if (prior.doubleLine !== undefined) return prior.doubleLine
  return prior.sent !== "none" ? lineOf(sf, stmt.getStart(sf)) : undefined
}

const checkSimpleStmt = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").Statement, prior: FlowState): FlowState => {
  if (any([ts.isReturnStatement(stmt), ts.isThrowStatement(stmt)])) return { ...prior, exited: true }
  const isSend = all([ts.isExpressionStatement(stmt), ts.isExpressionStatement(stmt) && exprContainsResSend(ts, stmt.expression)])
  if (!isSend) return prior
  return { sent: "definitely", exited: false, ...withLine(nextDoubleLine(sf, stmt, prior)) }
}

const analyzeIfStmt = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").IfStatement, prior: FlowState): FlowState => {
  const thenRes = analyzeStmt(ts, sf, stmt.thenStatement, prior)
  const elseRes = stmt.elseStatement !== undefined ? analyzeStmt(ts, sf, stmt.elseStatement, prior) : prior
  return mergeBranches(thenRes, elseRes)
}

const analyzeStmt = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").Statement, prior: FlowState): FlowState => {
  if (prior.exited) return prior
  if (ts.isBlock(stmt)) return analyzeStmts(ts, sf, stmt.statements, prior)
  return ts.isIfStatement(stmt) ? analyzeIfStmt(ts, sf, stmt, prior) : checkSimpleStmt(ts, sf, stmt, prior)
}

const analyzeStmts = (ts: TsModule, sf: TsSourceFile, stmts: readonly import("typescript").Statement[], start: FlowState): FlowState => {
  let state = start
  for (const stmt of stmts) state = combineSeq(state, analyzeStmt(ts, sf, stmt, state))
  return state
}

const countResSends = (ts: TsModule, body: TsNode): number => {
  let n = 0
  const visit = (cur: TsNode): void => {
    if (isHandlerFn(ts, cur)) return
    if (all([ts.isCallExpression(cur), isResSendCall(ts, cur as TsExpression)])) n += 1
    ts.forEachChild(cur, visit)
  }
  visit(body)
  return n
}

const emitDoubleResponse = (ts: TsModule, sf: TsSourceFile, filePath: string, symbol: string, body: import("typescript").Block, out: HttpAstObligation[]): void => {
  if (countResSends(ts, body) < 2) return
  const res = analyzeStmts(ts, sf, body.statements, NONE_FLOW)
  if (res.doubleLine !== undefined) {
    out.push({
      ruleId: "http/double-response",
      file: filePath,
      line: res.doubleLine,
      symbol,
      safe: false,
      message: `Handler "${symbol}" may invoke a response-terminating write twice on the same execution path (missing return?).`,
      counterexample: "First response sent without returning; execution falls through to a second send.",
    })
    return
  }
  out.push({
    ruleId: "http/double-response",
    file: filePath,
    line: lineOf(sf, body.getStart(sf)),
    symbol,
    safe: true,
    message: `Handler "${symbol}" terminates after sending each response.`,
  })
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

const isAuthMiddlewareArg = (arg: TsExpression): boolean => AUTH_MW_RE.test(arg.getText())

const isAuthCheckIf = (ts: TsModule, stmt: import("typescript").IfStatement): boolean => {
  const thenTxt = stmt.thenStatement.getText()
  const exits = any([thenTxt.includes("return"), thenTxt.includes("throw")])
  return all([exits, AUTH_CHECK_RE.test(stmt.expression.getText())])
}

const isAuthStmt = (ts: TsModule, s: import("typescript").Statement): boolean =>
  any([all([ts.isIfStatement(s), ts.isIfStatement(s) && isAuthCheckIf(ts, s)]), all([ts.isExpressionStatement(s), AUTH_CALL_RE.test(s.getText())])])

const hasInHandlerAuthCheck = (ts: TsModule, body: import("typescript").Block): boolean => body.statements.some((s) => isAuthStmt(ts, s))

const isTrpcProtected = (call: import("typescript").CallExpression): boolean => /(?:protected|authed|admin)Procedure|\.use\([^)]*auth/i.test(call.getText())

const mutationMessage = (method: HttpVerb, symbol: string, safe: boolean): string =>
  safe
    ? `Mutating route ${method} "${symbol}" is guarded by auth middleware or in-handler check.`
    : `Mutating route ${method} "${symbol}" writes data without dominating authentication middleware or check.`

const emitMutationObligation = (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  method: HttpVerb,
  symbol: string,
  body: import("typescript").Block,
  authProtected: boolean,
  line: number,
  out: HttpAstObligation[]
): void => {
  if (!hasDataWrite(ts, body)) return
  const safe = any([authProtected, hasInHandlerAuthCheck(ts, body)])
  out.push({
    ruleId: "http/unauthenticated-mutation",
    file: filePath,
    line,
    symbol,
    method,
    safe,
    message: mutationMessage(method, symbol, safe),
    ...(!safe ? { counterexample: `Unauthenticated ${method} request reaches data write in "${symbol}".` } : {}),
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
  out: HttpAstObligation[]
): void => {
  const m = call.expression.name.text
  if (!ALL_ROUTE_METHODS.has(m)) return
  const handlers = call.arguments.filter((a) => isHandlerFn(ts, a))
  const handler = handlers[handlers.length - 1]
  if (!isBlockHandler(ts, handler)) return
  const routeAuth = any([globalAuth, call.arguments.slice(1, call.arguments.length - 1).some(isAuthMiddlewareArg)])
  const rawPath = routePathLabel(call)
  const label = `${m.toUpperCase()} ${rawPath}`
  emitDoubleResponse(ts, sf, filePath, label, handler.body, out)
  if (MUTATING_METHODS.has(m) && !PUBLIC_ROUTE_RE.test(rawPath)) {
    emitMutationObligation(ts, sf, filePath, verbFor(m), label, handler.body, routeAuth, lineOf(sf, call.getStart(sf)), out)
  }
}

const isTrpcMutationCall = (ts: TsModule, call: import("typescript").CallExpression): boolean =>
  all([ts.isPropertyAccessExpression(call.expression), ts.isPropertyAccessExpression(call.expression) && call.expression.name.text === "mutation"])

const inspectTrpcMutation = (ts: TsModule, sf: TsSourceFile, filePath: string, call: import("typescript").CallExpression, out: HttpAstObligation[]): void => {
  if (!isTrpcMutationCall(ts, call)) return
  const handler = call.arguments.find((a) => isHandlerFn(ts, a))
  if (any([handler === undefined, handler !== undefined && !ts.isBlock(handler.body)])) return
  emitMutationObligation(ts, sf, filePath, "POST", "tRPC.mutation", handler!.body as import("typescript").Block, isTrpcProtected(call), lineOf(sf, call.getStart(sf)), out)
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

const trackUseCall = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression, state: ScanState): void => {
  if (!isUseCall(ts, call)) return
  if (call.arguments.some(isAuthMiddlewareArg)) state.globalAuth = true
  if (call.arguments.some((a) => isErrorHandlerFn(ts, a))) state.errLines.push({ idx: state.idx, line: lineOf(sf, call.getStart(sf)) })
}

const collectTopCall = (ts: TsModule, sf: TsSourceFile, filePath: string, call: import("typescript").CallExpression, state: ScanState, out: HttpAstObligation[]): void => {
  state.idx += 1
  trackUseCall(ts, sf, call, state)
  if (isRouteCall(ts, call)) {
    if (ALL_ROUTE_METHODS.has(call.expression.name.text)) state.lastRouteIdx = state.idx
    inspectRouteCall(ts, sf, filePath, call, state.globalAuth, out)
  }
  inspectTrpcMutation(ts, sf, filePath, call, out)
}

/** Extract HTTP double-response, unauthenticated mutation, and error-middleware order obligations from one file. */
export const extractHttpAstObligations = (ts: TsModule, sf: TsSourceFile, filePath: string): readonly HttpAstObligation[] => {
  const out: HttpAstObligation[] = []
  const state: ScanState = { idx: 0, globalAuth: false, lastRouteIdx: -1, errLines: [] }
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) collectTopCall(ts, sf, filePath, n, state, out)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  recordErrorOrder(filePath, state.errLines, state.lastRouteIdx, out)
  return out
}
