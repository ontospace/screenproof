// AST extraction and Z3 QF_S witness synthesis for HTTP SSRF URL and path traversal guard bypasses.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { SmtRunResult } from "../../verify/smt"
import {
  matchSafeOriginTarget,
  matchesResolvedBaseDir,
  solvePathObs,
  solveSsrfObs,
  type HttpGuardObligation,
  type HttpGuardOptions,
  type HttpGuardRuleId,
  type WeakStringGuard,
} from "./guards-smt"

export type { HttpGuardObligation, HttpGuardOptions, HttpGuardRuleId }

interface GuardEnv {
  readonly tainted: Set<string>
  readonly strConsts: Map<string, string>
  readonly safeOrigins: Set<string>
  readonly safePaths: Set<string>
  readonly resolvedPaths: Set<string>
  readonly resolvedBases: Map<string, string>
  readonly weakGuards: Map<string, WeakStringGuard[]>
}

const REQUEST_ROOTS = new Set(["req", "request", "ctx", "c"])
const REQUEST_PROPS = new Set(["query", "params", "body", "headers", "url", "originalUrl", "path", "searchParams"])
const REQ_PARAM_RE = /(?:url|target|endpoint|callback|redirect|dest|file|filepath|filename|path|slug)$/i
const HTTP_SINKS = new Set(["fetch", "got", "axios"])
const AXIOS_METHODS = new Set(["get", "post", "put", "patch", "delete", "head", "request"])
const FS_SINKS = new Set(["readFile", "readFileSync", "createReadStream", "writeFile", "writeFileSync", "sendFile", "open"])
const ROUTE_METHODS = new Set(["get", "post", "put", "patch", "delete", "all", "use", "route"])
const WEAK_STR_METHODS = new Set(["startsWith", "includes", "endsWith"])
const STR_WRAPS = new Set(["String", "decodeURIComponent", "decodeURI"])

const all = (xs: readonly boolean[]): boolean => xs.every(Boolean)
const any = (xs: readonly boolean[]): boolean => xs.some(Boolean)

const isStrLit = (ts: TsModule, e: TsNode | undefined): e is import("typescript").StringLiteralLike =>
  e !== undefined ? any([ts.isStringLiteral(e), ts.isNoSubstitutionTemplateLiteral(e)]) : false

const emptyEnv = (): GuardEnv => ({
  tainted: new Set(),
  strConsts: new Map(),
  safeOrigins: new Set(),
  safePaths: new Set(),
  resolvedPaths: new Set(),
  resolvedBases: new Map(),
  weakGuards: new Map(),
})

const cloneEnv = (env: GuardEnv): GuardEnv => {
  const weakGuards = new Map<string, WeakStringGuard[]>()
  env.weakGuards.forEach((v, k) => weakGuards.set(k, [...v]))
  return {
    tainted: new Set(env.tainted),
    strConsts: new Map(env.strConsts),
    safeOrigins: new Set(env.safeOrigins),
    safePaths: new Set(env.safePaths),
    resolvedPaths: new Set(env.resolvedPaths),
    resolvedBases: new Map(env.resolvedBases),
    weakGuards,
  }
}

const addWeakGuard = (map: Map<string, WeakStringGuard[]>, key: string, g: WeakStringGuard): void => {
  const list = map.get(key)
  if (list === undefined) map.set(key, [g])
  else list.push(g)
}

const rootIdent = (ts: TsModule, raw: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) return e.text
  return ts.isPropertyAccessExpression(e) ? rootIdent(ts, e.expression) : undefined
}

const isReqProp = (ts: TsModule, e: import("typescript").PropertyAccessExpression): boolean =>
  all([REQUEST_ROOTS.has(rootIdent(ts, e.expression) ?? ""), REQUEST_PROPS.has(e.name.text)])

const isReqElem = (ts: TsModule, e: import("typescript").ElementAccessExpression): boolean =>
  all([REQUEST_ROOTS.has(rootIdent(ts, e.expression) ?? ""), e.expression.getText().includes(".")])

const isHonoReqCall = (ts: TsModule, e: import("typescript").CallExpression): boolean =>
  all([ts.isPropertyAccessExpression(e.expression), /\bc\.req\.(?:query|param|header|json|text)$/.test(e.expression.getText())])

const isSearchParamGet = (ts: TsModule, e: import("typescript").CallExpression): boolean =>
  ts.isPropertyAccessExpression(e.expression) ? all([e.expression.name.text === "get", e.expression.expression.getText().includes("searchParams")]) : false

const isStringWrapTainted = (ts: TsModule, e: import("typescript").CallExpression, env: GuardEnv): boolean => {
  const fn = ts.isIdentifier(e.expression) ? e.expression.text : ""
  const arg0 = e.arguments[0]
  return all([STR_WRAPS.has(fn), arg0 !== undefined && isTaintedExpr(ts, arg0, env)])
}

const isTaintedCall = (ts: TsModule, e: import("typescript").CallExpression, env: GuardEnv): boolean =>
  any([isHonoReqCall(ts, e), isSearchParamGet(ts, e), isStringWrapTainted(ts, e, env)])

const isTaintedProp = (ts: TsModule, e: import("typescript").PropertyAccessExpression, env: GuardEnv): boolean =>
  any([isReqProp(ts, e), env.tainted.has(rootIdent(ts, e.expression) ?? ""), isTaintedExpr(ts, e.expression, env)])

const isTaintedBinary = (ts: TsModule, e: import("typescript").BinaryExpression, env: GuardEnv): boolean => {
  const k = e.operatorToken.kind
  if (k === ts.SyntaxKind.QuestionQuestionToken || k === ts.SyntaxKind.BarBarToken || k === ts.SyntaxKind.PlusToken) {
    return any([isTaintedExpr(ts, e.left, env), isTaintedExpr(ts, e.right, env)])
  }
  return k === ts.SyntaxKind.AmpersandAmpersandToken ? isTaintedExpr(ts, e.right, env) : false
}

const isTaintedExpr = (ts: TsModule, raw: TsExpression, env: GuardEnv): boolean => {
  const e = unwrapExpr(ts, raw)
  const checks: readonly [boolean, () => boolean][] = [
    [ts.isIdentifier(e), () => env.tainted.has((e as import("typescript").Identifier).text)],
    [ts.isPropertyAccessExpression(e), () => isTaintedProp(ts, e as import("typescript").PropertyAccessExpression, env)],
    [
      ts.isElementAccessExpression(e),
      () => any([isReqElem(ts, e as import("typescript").ElementAccessExpression), isTaintedExpr(ts, (e as import("typescript").ElementAccessExpression).expression, env)]),
    ],
    [ts.isCallExpression(e), () => isTaintedCall(ts, e as import("typescript").CallExpression, env)],
    [ts.isBinaryExpression(e), () => isTaintedBinary(ts, e as import("typescript").BinaryExpression, env)],
    [ts.isTemplateExpression(e), () => (e as import("typescript").TemplateExpression).templateSpans.some((s) => isTaintedExpr(ts, s.expression, env))],
  ]
  const hit = checks.find(([ok]) => ok)
  return hit !== undefined ? hit[1]() : false
}

const isFixedOriginTemplate = (ts: TsModule, raw: TsExpression): boolean => {
  const e = unwrapExpr(ts, raw)
  if (!ts.isTemplateExpression(e)) return false
  return any([/^https?:\/\/[^/?#${}\s]+\//.test(e.head.text), /^\/[^/]/.test(e.head.text)])
}

const isNewUrl = (ts: TsModule, raw: TsExpression): raw is import("typescript").NewExpression => {
  const e = unwrapExpr(ts, raw)
  if (!ts.isNewExpression(e)) return false
  return all([ts.isIdentifier(e.expression), ts.isIdentifier(e.expression) && e.expression.text === "URL"])
}

const pathCallKind = (ts: TsModule, e: import("typescript").CallExpression): "join" | "resolve" | undefined => {
  if (!ts.isPropertyAccessExpression(e.expression)) return undefined
  const recvOk = any([rootIdent(ts, e.expression.expression) === "path", rootIdent(ts, e.expression.expression) === undefined])
  const name = e.expression.name.text
  return all([recvOk, any([name === "join", name === "resolve"])]) ? (name as "join" | "resolve") : undefined
}

const pathCallWithTaint = (ts: TsModule, raw: TsExpression, env: GuardEnv): import("typescript").CallExpression | undefined => {
  const e = unwrapExpr(ts, raw)
  if (!ts.isCallExpression(e)) return undefined
  return all([pathCallKind(ts, e) !== undefined, e.arguments.slice(1).some((a) => isTaintedExpr(ts, a, env))]) ? e : undefined
}

const resolveConstStr = (ts: TsModule, raw: TsExpression | undefined, env: GuardEnv): string | undefined => {
  if (raw === undefined) return undefined
  const e = unwrapExpr(ts, raw)
  if (isStrLit(ts, e)) return e.text
  return ts.isIdentifier(e) ? env.strConsts.get(e.text) : undefined
}

const isSepTemplate = (e: import("typescript").TemplateExpression): boolean => all([e.templateSpans.length === 1, e.templateSpans[0]!.literal.text.startsWith("/")])

const isSepAppend = (ts: TsModule, raw: TsExpression, env: GuardEnv): boolean => {
  const e = unwrapExpr(ts, raw)
  if (ts.isTemplateExpression(e)) return isSepTemplate(e)
  if (!ts.isBinaryExpression(e)) return false
  return all([e.operatorToken.kind === ts.SyntaxKind.PlusToken, any([e.right.getText().includes("path.sep"), resolveConstStr(ts, e.right, env) === "/"])])
}

const sepBaseName = (ts: TsModule, raw: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, raw)
  if (ts.isTemplateExpression(e)) return e.templateSpans[0]?.expression.getText()
  return ts.isBinaryExpression(e) ? e.left.getText() : undefined
}

const recordOriginGuard = (ts: TsModule, cond: TsExpression, invert: boolean, env: GuardEnv): void => {
  const target = matchSafeOriginTarget(ts, cond, invert)
  if (target !== undefined) env.safeOrigins.add(target)
}
const isNotExpr = (ts: TsModule, e: TsExpression): e is import("typescript").PrefixUnaryExpression =>
  all([ts.isPrefixUnaryExpression(e), ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken])
const guardKindOf = (method: string, neg: boolean): WeakStringGuard["kind"] => (all([neg, method === "includes"]) ? "notIncludes" : (method as WeakStringGuard["kind"]))
const recordLitGuard = (recv: string, method: string, lit: string, neg: boolean, env: GuardEnv): void => {
  addWeakGuard(env.weakGuards, recv, { kind: guardKindOf(method, neg), value: lit })
  if (!neg && method === "startsWith" && env.resolvedPaths.has(recv) && matchesResolvedBaseDir(recv, lit, env.resolvedBases)) env.safePaths.add(recv)
}
const isSafeStartsWithSep = (ts: TsModule, method: string, arg: TsExpression, neg: boolean, env: GuardEnv): boolean =>
  all([method === "startsWith", isSepAppend(ts, arg, env), !neg])
const applyWeakStrMethod = (ts: TsModule, method: string, recv: string, arg: TsExpression, neg: boolean, env: GuardEnv): void => {
  if (isSafeStartsWithSep(ts, method, arg, neg, env)) {
    env.safePaths.add(recv)
    return
  }
  const lit = resolveConstStr(ts, arg, env)
  if (lit !== undefined) recordLitGuard(recv, method, lit, neg, env)
}
const recordWeakStrCall = (ts: TsModule, call: import("typescript").CallExpression, neg: boolean, env: GuardEnv): void => {
  if (!ts.isPropertyAccessExpression(call.expression)) return
  const [method, arg] = [call.expression.name.text, call.arguments[0]]
  if (any([!WEAK_STR_METHODS.has(method), arg === undefined])) return
  applyWeakStrMethod(ts, method, call.expression.expression.getText(), arg!, neg, env)
}
const isReturnOrThrowBlock = (ts: TsModule, then: import("typescript").Statement): boolean => {
  if (any([ts.isReturnStatement(then), ts.isThrowStatement(then)])) return true
  if (!ts.isBlock(then)) return false
  const last = then.statements[then.statements.length - 1]
  return last !== undefined ? any([ts.isReturnStatement(last), ts.isThrowStatement(last)]) : false
}
const unwrapNeg = (ts: TsModule, raw: TsExpression): readonly [TsExpression, boolean] => {
  let cur = unwrapExpr(ts, raw)
  let neg = false
  while (isNotExpr(ts, cur)) {
    neg = !neg
    cur = unwrapExpr(ts, cur.operand)
  }
  return [cur, neg]
}
const isStartsWithSepArg = (ts: TsModule, name: string, arg: TsExpression | undefined, env: GuardEnv): boolean =>
  arg !== undefined ? all([name === "startsWith", isSepAppend(ts, arg, env)]) : false
const recordSepCall = (ts: TsModule, call: import("typescript").CallExpression, neg: boolean, env: GuardEnv): void => {
  if (neg || !ts.isPropertyAccessExpression(call.expression)) return
  const arg = call.arguments[0]
  if (!isStartsWithSepArg(ts, call.expression.name.text, arg, env)) return
  const base = sepBaseName(ts, arg!)
  env.safePaths.add(base !== undefined ? base : call.expression.expression.getText())
}

const applyCond = (ts: TsModule, cond: TsExpression, invert: boolean, env: GuardEnv): void => {
  const [inner, wasNot] = unwrapNeg(ts, cond)
  const effInv = wasNot ? !invert : invert
  if (ts.isBinaryExpression(inner)) {
    const op = inner.operatorToken.kind
    if ((!effInv && op === ts.SyntaxKind.AmpersandAmpersandToken) || (effInv && op === ts.SyntaxKind.BarBarToken)) {
      applyCond(ts, inner.left, effInv, env)
      applyCond(ts, inner.right, effInv, env)
      return
    }
    recordOriginGuard(ts, inner, effInv, env)
    return
  }
  if (!ts.isCallExpression(inner)) return
  recordWeakStrCall(ts, inner, effInv, env)
  recordSepCall(ts, inner, effInv, env)
}

const registerNewUrlTaint = (ts: TsModule, name: string, init: TsExpression, env: GuardEnv): void => {
  const urlArg = isNewUrl(ts, init) ? init.arguments?.[0] : undefined
  if (urlArg !== undefined && isTaintedExpr(ts, urlArg, env)) env.tainted.add(name)
}

const registerUrlOrPath = (ts: TsModule, name: string, init: TsExpression, env: GuardEnv): void => {
  registerNewUrlTaint(ts, name, init, env)
  const pc = pathCallWithTaint(ts, init, env)
  if (pc === undefined) return
  env.tainted.add(name)
  if (pathCallKind(ts, pc) === "resolve") {
    env.resolvedPaths.add(name)
    const baseLit = resolveConstStr(ts, pc.arguments[0], env)
    if (baseLit !== undefined) env.resolvedBases.set(name, baseLit)
  }
}

const registerDecl = (ts: TsModule, name: string, init: TsExpression, env: GuardEnv): void => {
  const lit = resolveConstStr(ts, init, env)
  if (lit !== undefined) env.strConsts.set(name, lit)
  if (isTaintedExpr(ts, init, env)) env.tainted.add(name)
  registerUrlOrPath(ts, name, init, env)
}

const isTaintedParam = (name: string): boolean => any([REQUEST_ROOTS.has(name), REQ_PARAM_RE.test(name)])

const seedParams = (ts: TsModule, fn: import("typescript").FunctionLikeDeclarationBase, env: GuardEnv): void => {
  for (const p of fn.parameters) {
    if (all([ts.isIdentifier(p.name), ts.isIdentifier(p.name) && isTaintedParam(p.name.text)])) env.tainted.add((p.name as import("typescript").Identifier).text)
  }
}

const isAxiosOrGotMethod = (ts: TsModule, callee: import("typescript").PropertyAccessExpression): boolean =>
  all([any([rootIdent(ts, callee.expression) === "axios", rootIdent(ts, callee.expression) === "got"]), AXIOS_METHODS.has(callee.name.text)])

const httpSinkArg = (ts: TsModule, call: import("typescript").CallExpression): TsExpression | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  const isDirect = ts.isIdentifier(callee) ? HTTP_SINKS.has(callee.text) : false
  const isMethod = ts.isPropertyAccessExpression(callee) ? isAxiosOrGotMethod(ts, callee) : false
  return any([isDirect, isMethod]) ? call.arguments[0] : undefined
}

const calleeTailName = (ts: TsModule, callee: TsExpression): string => {
  if (ts.isIdentifier(callee)) return callee.text
  return ts.isPropertyAccessExpression(callee) ? callee.name.text : ""
}

const fsSinkArg = (ts: TsModule, call: import("typescript").CallExpression): TsExpression | undefined =>
  FS_SINKS.has(calleeTailName(ts, unwrapExpr(ts, call.expression))) ? call.arguments[0] : undefined

const isSafeOrigin = (exprText: string, base: string | undefined, env: GuardEnv): boolean => env.safeOrigins.has(exprText) || (base !== undefined && env.safeOrigins.has(base))

const hasEnvKey = (set: ReadonlySet<string>, exprText: string, base: string | undefined): boolean => any([set.has(exprText), base !== undefined ? set.has(base) : false])

const mapList = <T>(map: ReadonlyMap<string, readonly T[]>, key: string | undefined): readonly T[] => (key !== undefined ? (map.get(key) ?? []) : [])

const weakGuardsFor = (exprText: string, base: string | undefined, env: GuardEnv): readonly WeakStringGuard[] => {
  const extra = base !== exprText ? mapList(env.weakGuards, base) : []
  return [...mapList(env.weakGuards, exprText), ...extra]
}

const pushObs = (out: HttpGuardObligation[], ob: HttpGuardObligation): void => {
  out.push(ob)
}

const checkSsrfCall = async (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  call: import("typescript").CallExpression,
  arg: TsExpression,
  env: GuardEnv,
  memo: Map<string, SmtRunResult>,
  opts: HttpGuardOptions,
  out: HttpGuardObligation[]
): Promise<void> => {
  if (any([isFixedOriginTemplate(ts, arg), !isTaintedExpr(ts, arg, env)])) return
  const [exprText, base, line] = [arg.getText(sf), rootIdent(ts, arg), lineOf(sf, call.getStart(sf))]
  if (isSafeOrigin(exprText, base, env)) {
    return pushObs(out, {
      ruleId: "http/ssrf-url-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: true,
      message: `URL "${exprText}" is dominated by strict origin validation.`,
    })
  }
  await solveSsrfObs(filePath, line, exprText, weakGuardsFor(exprText, base, env), memo, opts, out)
}

const isSafePath = (exprText: string, base: string | undefined, env: GuardEnv): boolean =>
  all([hasEnvKey(env.safePaths, exprText, base), hasEnvKey(env.resolvedPaths, exprText, base)])

const isPathCallArg = (ts: TsModule, arg: TsExpression): arg is import("typescript").CallExpression => (ts.isCallExpression(arg) ? pathCallKind(ts, arg) !== undefined : false)

const inferBaseDir = (ts: TsModule, arg: TsExpression, env: GuardEnv): string => {
  const fromCall = isPathCallArg(ts, arg) ? resolveConstStr(ts, arg.arguments[0], env) : undefined
  if (fromCall !== undefined) return fromCall
  const sw = weakGuardsFor(arg.getText(), rootIdent(ts, arg), env).find((g) => all([g.kind === "startsWith", g.value.startsWith("/")]))
  return sw !== undefined ? sw.value : "/srv/uploads"
}

const isPathCandidate = (ts: TsModule, arg: TsExpression, exprText: string, env: GuardEnv): boolean => {
  const base = rootIdent(ts, arg)
  const taintedPath = any([pathCallWithTaint(ts, arg, env) !== undefined, all([base !== undefined, env.tainted.has(base ?? ""), isTaintedExpr(ts, arg, env)])])
  const looksPath = any([exprText.includes("path."), env.resolvedPaths.has(exprText), env.weakGuards.has(exprText)])
  return all([taintedPath, looksPath])
}

const checkPathSink = async (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  call: import("typescript").CallExpression,
  arg: TsExpression,
  env: GuardEnv,
  memo: Map<string, SmtRunResult>,
  opts: HttpGuardOptions,
  out: HttpGuardObligation[]
): Promise<void> => {
  const exprText = arg.getText(sf)
  if (!isPathCandidate(ts, arg, exprText, env)) return
  const [base, line] = [rootIdent(ts, arg), lineOf(sf, call.getStart(sf))]
  if (isSafePath(exprText, base, env)) {
    return pushObs(out, {
      ruleId: "http/path-traversal-bypass",
      file: filePath,
      line,
      symbol: exprText,
      safe: true,
      message: `Path "${exprText}" uses path.resolve() with trailing-separator prefix guard.`,
    })
  }
  const usesResolve = any([env.resolvedPaths.has(exprText), all([ts.isCallExpression(arg), ts.isCallExpression(arg) && pathCallKind(ts, arg) === "resolve"])])
  await solvePathObs(filePath, line, exprText, inferBaseDir(ts, arg, env), weakGuardsFor(exprText, base, env), usesResolve, memo, opts, out)
}

const checkCallSinks = async (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  call: import("typescript").CallExpression,
  env: GuardEnv,
  memo: Map<string, SmtRunResult>,
  opts: HttpGuardOptions,
  out: HttpGuardObligation[]
): Promise<void> => {
  const httpArg = httpSinkArg(ts, call)
  if (httpArg !== undefined) await checkSsrfCall(ts, sf, filePath, call, httpArg, env, memo, opts, out)
  const fsArg = fsSinkArg(ts, call)
  if (fsArg !== undefined) await checkPathSink(ts, sf, filePath, call, fsArg, env, memo, opts, out)
}

const walkNodeSinks = async (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  node: TsNode,
  env: GuardEnv,
  memo: Map<string, SmtRunResult>,
  opts: HttpGuardOptions,
  out: HttpGuardObligation[]
): Promise<void> => {
  if (ts.isCallExpression(node)) await checkCallSinks(ts, sf, filePath, node, env, memo, opts, out)
  const kids: TsNode[] = []
  ts.forEachChild(node, (c) => {
    kids.push(c)
  })
  for (const k of kids) await walkNodeSinks(ts, sf, filePath, k, env, memo, opts, out)
}

const handleIfStmt = async (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  stmt: import("typescript").IfStatement,
  env: GuardEnv,
  memo: Map<string, SmtRunResult>,
  opts: HttpGuardOptions,
  out: HttpGuardObligation[]
): Promise<void> => {
  const thenEnv = cloneEnv(env)
  applyCond(ts, stmt.expression, false, thenEnv)
  await walkNodeSinks(ts, sf, filePath, stmt.thenStatement, thenEnv, memo, opts, out)
  if (stmt.elseStatement !== undefined) {
    const elseEnv = cloneEnv(env)
    applyCond(ts, stmt.expression, true, elseEnv)
    await walkNodeSinks(ts, sf, filePath, stmt.elseStatement, elseEnv, memo, opts, out)
  }
  if (isReturnOrThrowBlock(ts, stmt.thenStatement)) applyCond(ts, stmt.expression, true, env)
}

const registerVarStmt = (ts: TsModule, stmt: import("typescript").VariableStatement, env: GuardEnv): void => {
  for (const d of stmt.declarationList.declarations) {
    if (all([ts.isIdentifier(d.name), d.initializer !== undefined])) registerDecl(ts, (d.name as import("typescript").Identifier).text, d.initializer!, env)
  }
}

const walkBlock = async (
  ts: TsModule,
  sf: TsSourceFile,
  filePath: string,
  stmts: readonly import("typescript").Statement[],
  baseEnv: GuardEnv,
  memo: Map<string, SmtRunResult>,
  opts: HttpGuardOptions,
  out: HttpGuardObligation[]
): Promise<void> => {
  const env = cloneEnv(baseEnv)
  for (const stmt of stmts) {
    if (ts.isVariableStatement(stmt)) registerVarStmt(ts, stmt, env)
    if (ts.isIfStatement(stmt)) {
      await handleIfStmt(ts, sf, filePath, stmt, env, memo, opts, out)
      continue
    }
    await walkNodeSinks(ts, sf, filePath, stmt, env, memo, opts, out)
  }
}

const isHandlerArg = (ts: TsModule, arg: TsExpression): arg is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  any([ts.isArrowFunction(arg), ts.isFunctionExpression(arg)])

const isRouteCallNode = (ts: TsModule, n: TsNode): n is import("typescript").CallExpression =>
  all([
    ts.isCallExpression(n),
    ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression),
    ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ROUTE_METHODS.has(n.expression.name.text),
  ])

const collectHandlers = (ts: TsModule, sf: TsSourceFile): readonly import("typescript").FunctionLikeDeclarationBase[] => {
  const out: import("typescript").FunctionLikeDeclarationBase[] = []
  const visit = (n: TsNode): void => {
    if (isRouteCallNode(ts, n)) n.arguments.filter((a) => isHandlerArg(ts, a)).forEach((h) => out.push(h))
    if (all([ts.isFunctionDeclaration(n), ts.isFunctionDeclaration(n) && n.body !== undefined])) out.push(n as import("typescript").FunctionDeclaration)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return out
}

/** Extract and Z3 QF_S verify SSRF URL and path traversal guard obligations for one source file. */
export const extractHttpGuardObligations = async (ts: TsModule, sf: TsSourceFile, filePath: string, opts: HttpGuardOptions = {}): Promise<readonly HttpGuardObligation[]> => {
  const out: HttpGuardObligation[] = []
  const memo = new Map<string, SmtRunResult>()
  for (const fn of collectHandlers(ts, sf)) {
    if (any([fn.body === undefined, fn.body !== undefined && !ts.isBlock(fn.body)])) continue
    const env = emptyEnv()
    seedParams(ts, fn, env)
    await walkBlock(ts, sf, filePath, (fn.body as import("typescript").Block).statements, env, memo, opts, out)
  }
  return out
}
