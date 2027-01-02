// SSRF URL and path traversal guard obligations: symbol taint, ts-dataflow guard dominance, and Z3 QF_S witness synthesis.
import { mapAsync, someAsync } from "../../lang/ts/async"
import type * as tsM from "../../lang/ts"
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { SmtRunResult } from "../../verify/smt"
import { getOrCreateDataflowProgram, type DataflowFile, type DataflowProgram } from "../../verify/ts-dataflow"
import { resolveSourceFn } from "../server-flow/source"
import { analyzeGuardHelperCall, isHttpRequestParam, type HelperAnalysisEnv } from "./guard-helpers"
import {
  analyzeFunctionFlow,
  makeCollectionTrust,
  makeGuardResolver,
  pathCallKind,
  querySinkFact,
  resolveBaseOf,
  type FunctionFlow,
  type GuardFlowCtx,
  type SinkVerdict,
} from "./guards-flow"
import { isDeclaredFileOperation, isDeclaredOutbound, standardFunction } from "./guard-identity"
import { collectRegisteredRoutes } from "./registrations"
import { collectTrpcRoutes } from "./trpc-registrations"
import { collectImportedProjectFiles } from "../../verify/auth-guard-imports"
import { solveDynamicBasePathObs, solvePathObs, solveSsrfObs, type HttpGuardObligation, type HttpGuardOptions as BaseHttpGuardOptions, type HttpGuardRuleId } from "./guards-smt"

export interface HttpGuardOptions extends BaseHttpGuardOptions {
  readonly projectFiles?: readonly DataflowFile[]
}

export type { HttpGuardObligation, HttpGuardRuleId }

const REQUEST_PROPS = new Set(["query", "params", "body", "headers", "url", "originalUrl", "path", "searchParams"])
const HTTP_SINKS = new Set(["fetch", "got", "axios"])
const AXIOS_METHODS = new Set(["get", "post", "put", "patch", "delete", "head", "request"])
const FS_SINKS = new Set(["readFile", "readFileSync", "createReadStream", "writeFile", "writeFileSync", "sendFile", "open"])
const STR_WRAPS = new Set(["String", "decodeURIComponent", "decodeURI", "encodeURIComponent", "encodeURI"])
const TAINT_METHODS = new Set([
  "toString",
  "valueOf",
  "trim",
  "trimStart",
  "trimEnd",
  "toLowerCase",
  "toUpperCase",
  "slice",
  "substring",
  "replace",
  "replaceAll",
  "concat",
  "normalize",
])
const ROOT_UNWRAP_METHODS = new Set(["toString", "valueOf"])

interface Ctx {
  readonly prog: DataflowProgram
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly filePath: string
  readonly flowCtx: GuardFlowCtx
  readonly helperEnv: HelperAnalysisEnv
  readonly requestIds: Set<string>
  readonly tainted: Set<string>
  readonly responseIds: ReadonlySet<string>
  readonly memo: Map<string, SmtRunResult>
  readonly opts: HttpGuardOptions
  readonly out: HttpGuardObligation[]
}

const rootIdentNode = (ts: TsModule, raw: TsExpression): tsM.Identifier | undefined => {
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) return e
  if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && ROOT_UNWRAP_METHODS.has(e.expression.name.text) && e.arguments.length === 0) {
    return rootIdentNode(ts, e.expression.expression)
  }
  return ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e) ? rootIdentNode(ts, e.expression) : undefined
}
const rootName = (ts: TsModule, raw: TsExpression): string => rootIdentNode(ts, raw)?.text ?? ""

const isFnLike = (ts: TsModule, n: TsNode): n is tsM.FunctionLikeDeclaration =>
  ts.isFunctionDeclaration(n) ||
  ts.isFunctionExpression(n) ||
  ts.isArrowFunction(n) ||
  ts.isMethodDeclaration(n) ||
  ts.isConstructorDeclaration(n) ||
  ts.isGetAccessorDeclaration(n) ||
  ts.isSetAccessorDeclaration(n)

const isRequestSourceCall = async (c: Ctx, e: tsM.CallExpression): Promise<boolean> => {
  const { ts } = c
  if (!ts.isPropertyAccessExpression(e.expression)) return false
  const recv = unwrapExpr(ts, e.expression.expression)
  if (e.expression.name.text === "get" && ts.isPropertyAccessExpression(recv) && recv.name.text === "searchParams") {
    return (await isRequestRootExpr(c, recv.expression)) || (await isTainted(c, recv.expression))
  }
  const method = e.expression.name.text
  if (
    (method === "query" || method === "param" || method === "header" || method === "json" || method === "text" || method === "valid") &&
    ts.isPropertyAccessExpression(recv) &&
    recv.name.text === "req"
  ) {
    return await isRequestRootExpr(c, recv.expression)
  }
  return false
}

const isRequestRootExpr = async (c: Ctx, raw: TsExpression): Promise<boolean> => {
  const id = rootIdentNode(c.ts, raw)
  if (id === undefined) return false
  const symId = await c.prog.symbolId(id)
  return symId !== undefined && c.requestIds.has(symId)
}

const isTaintedCall = async (c: Ctx, e: tsM.CallExpression): Promise<boolean> => {
  const { ts } = c
  if (await isRequestSourceCall(c, e)) return true
  const callee = unwrapExpr(ts, e.expression)
  const arg0 = e.arguments[0]
  if (ts.isIdentifier(callee) && STR_WRAPS.has(callee.text)) return arg0 !== undefined && (await isTainted(c, arg0))
  if (ts.isPropertyAccessExpression(callee) && TAINT_METHODS.has(callee.name.text) && (await isTainted(c, callee.expression))) return true
  return (await pathCallKind(c.prog, e)) !== undefined && (await someAsync(e.arguments, async (a) => await isTainted(c, a)))
}

const isTaintedBinary = async (c: Ctx, e: tsM.BinaryExpression): Promise<boolean> => {
  const k = e.operatorToken.kind
  const { SyntaxKind } = c.ts
  if (k === SyntaxKind.QuestionQuestionToken || k === SyntaxKind.BarBarToken || k === SyntaxKind.PlusToken) return (await isTainted(c, e.left)) || (await isTainted(c, e.right))
  return k === SyntaxKind.AmpersandAmpersandToken ? await isTainted(c, e.right) : false
}

/** Request-derived value check over symbol-keyed taint (flow-insensitive over-approximation). */
const isTainted = async (c: Ctx, raw: TsExpression): Promise<boolean> => {
  const { ts } = c
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) return c.tainted.has((await c.prog.symbolId(e)) ?? "")
  if (ts.isPropertyAccessExpression(e)) return (REQUEST_PROPS.has(e.name.text) && (await isRequestRootExpr(c, e.expression))) || (await isTainted(c, e.expression))
  if (ts.isElementAccessExpression(e)) return (await isRequestRootExpr(c, e.expression)) || (await isTainted(c, e.expression))
  if (ts.isCallExpression(e)) return await isTaintedCall(c, e)
  if (ts.isNewExpression(e)) return ts.isIdentifier(e.expression) && e.expression.text === "URL" && e.arguments?.[0] !== undefined && (await isTainted(c, e.arguments[0]))
  if (ts.isAwaitExpression(e)) return await isTainted(c, e.expression)
  if (ts.isBinaryExpression(e)) return await isTaintedBinary(c, e)
  if (ts.isConditionalExpression(e)) return (await isTainted(c, e.whenTrue)) || (await isTainted(c, e.whenFalse))
  return ts.isTemplateExpression(e) ? await someAsync(e.templateSpans, async (s) => await isTainted(c, s.expression)) : false
}

const seedTaint = async (c: Ctx, routeHandlers: ReadonlySet<TsNode>, allFns: readonly tsM.FunctionLikeDeclaration[]): Promise<void> => {
  const { ts, prog } = c
  for (const h of routeHandlers) {
    if (!isFnLike(ts, h)) continue
    const reqParam = h.parameters[0]
    const id = reqParam !== undefined && ts.isIdentifier(reqParam.name) ? await prog.symbolId(reqParam.name) : undefined
    if (id !== undefined) {
      c.requestIds.add(id)
      c.tainted.add(id)
    }
  }
  for (const fn of allFns) {
    for (const p of fn.parameters) {
      if (ts.isIdentifier(p.name) && (await isHttpRequestParam(prog, p))) {
        const id = await prog.symbolId(p.name)
        if (id !== undefined) {
          c.requestIds.add(id)
          c.tainted.add(id)
        }
      }
    }
  }
  const flows: (readonly [TsNode, TsExpression])[] = []
  const calls: tsM.CallExpression[] = []
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) flows.push([n.name, n.initializer])
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(unwrapExpr(ts, n.left))) flows.push([unwrapExpr(ts, n.left), n.right])
    if (ts.isCallExpression(n)) calls.push(n)
    ts.forEachChild(n, visit)
  }
  visit(c.sf)
  const localFnSet = new Set<TsNode>(allFns)
  const callEdges: (readonly [TsNode, TsExpression])[] = []
  for (const call of calls) {
    const resolved = await resolveSourceFn(prog, call.expression)
    if (resolved === undefined || !localFnSet.has(resolved)) continue
    for (let i = 0; i < call.arguments.length; i++) {
      const param = resolved.parameters[i]
      if (param !== undefined && ts.isIdentifier(param.name)) callEdges.push([param.name, call.arguments[i]!])
    }
  }
  const allEdges = [...flows, ...callEdges]
  for (let changed = true, round = 0; changed && round < 32; round++) {
    changed = false
    for (const [lhs, rhs] of allEdges) {
      const id = await prog.symbolId(lhs)
      if (id !== undefined && !c.tainted.has(id) && (await isTainted(c, rhs))) {
        c.tainted.add(id)
        changed = true
      }
    }
  }
}

const httpSinkArg = (ts: TsModule, call: tsM.CallExpression): TsExpression | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  const direct = ts.isIdentifier(callee) && HTTP_SINKS.has(callee.text)
  const method =
    ts.isPropertyAccessExpression(callee) && (rootName(ts, callee.expression) === "axios" || rootName(ts, callee.expression) === "got") && AXIOS_METHODS.has(callee.name.text)
  return direct || method ? call.arguments[0] : undefined
}

const fsSinkArg = (ts: TsModule, call: tsM.CallExpression): TsExpression | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  const name = ts.isIdentifier(callee) ? callee.text : ts.isPropertyAccessExpression(callee) ? callee.name.text : ""
  return FS_SINKS.has(name) ? call.arguments[0] : undefined
}

/** Calls that read but cannot retain or mutate a validated URL object (the sinks themselves and string coercions). */
const isBenignCall = async (c: Ctx, n: TsNode): Promise<boolean> => {
  if (!c.ts.isCallExpression(n)) return false
  const callee = unwrapExpr(c.ts, n.expression)
  return (await isDeclaredOutbound(c.prog, callee)) || (await someAsync([...STR_WRAPS], async (name) => await standardFunction(c.prog, callee, name)))
}

const isFixedOriginTemplate = (ts: TsModule, raw: TsExpression): boolean => {
  const e = unwrapExpr(ts, raw)
  return ts.isTemplateExpression(e) && (/^https?:\/\/[^/?#${}\s]+\//.test(e.head.text) || /^\/[^/]/.test(e.head.text))
}

const subjectKey = async (c: Ctx, arg: TsExpression): Promise<string | undefined> => {
  const root = rootIdentNode(c.ts, arg)
  return root !== undefined ? await c.prog.symbolId(root) : undefined
}

const inconclusiveOb = (c: Ctx, ruleId: HttpGuardRuleId, line: number, symbol: string, why: string): void => {
  const label = ruleId === "http/ssrf-url-bypass" ? "SSRF URL allowlist check" : "Path traversal guard check"
  c.out.push({ ruleId, file: c.filePath, line, symbol, safe: false, inconclusive: true, message: `${label} on "${symbol}" is inconclusive (${why}).` })
}

const verdictFor = async (c: Ctx, flow: FunctionFlow, call: tsM.CallExpression, arg: TsExpression, kind: "ssrf" | "path"): Promise<SinkVerdict> =>
  await querySinkFact(
    c.flowCtx,
    flow,
    call,
    await subjectKey(c, arg),
    kind,
    async (n) => await isBenignCall(c, n),
    kind === "ssrf" ? async (helperCall, argIdx) => await analyzeGuardHelperCall(c.helperEnv, helperCall, argIdx) : undefined
  )

const checkSsrf = async (c: Ctx, flow: FunctionFlow, call: tsM.CallExpression, arg: TsExpression): Promise<void> => {
  if (c.opts.enabledRuleIds !== undefined && !c.opts.enabledRuleIds.has("http/ssrf-url-bypass")) return
  if (isFixedOriginTemplate(c.ts, arg) || !(await isTainted(c, arg))) return
  const [symbol, line] = [arg.getText(c.sf), lineOf(c.sf, call.getStart(c.sf))]
  const v = await verdictFor(c, flow, call, arg, "ssrf")
  if (v.status === "proved") {
    if (!(await isDeclaredOutbound(c.prog, unwrapExpr(c.ts, call.expression)))) {
      return inconclusiveOb(c, "http/ssrf-url-bypass", line, symbol, "the outbound operation is not bound to a supported HTTP API")
    }
    c.out.push({
      ruleId: "http/ssrf-url-bypass",
      file: c.filePath,
      line,
      symbol,
      safe: true,
      message: `The outbound URL "${symbol}" passes the modeled URL authority allowlist before the call.`,
      defensiveEvidence:
        "A forward CFG fixed point checked the parsed hostname or origin condition on every incoming edge, including alias invalidation. Network behavior after the initial outbound call is outside the modeled policy.",
    })
    return
  }
  if (v.status === "inconclusive") return inconclusiveOb(c, "http/ssrf-url-bypass", line, symbol, `unmodeled: ${v.reasons.join("; ")}`)
  await solveSsrfObs(c.filePath, line, symbol, v.weak, c.memo, c.opts, c.out)
}

const pathBaseOf = async (c: Ctx, e: TsExpression | undefined): Promise<{ readonly base: string | undefined; readonly kind: "join" | "resolve" } | undefined> => {
  const kind = e !== undefined ? await pathCallKind(c.prog, e) : undefined
  if (e === undefined || kind === undefined) return undefined
  const call = unwrapExpr(c.ts, e)
  const first = c.ts.isCallExpression(call) ? call.arguments[0] : undefined
  return { base: kind === "resolve" ? await resolveBaseOf(c.flowCtx, e) : first !== undefined ? await c.flowCtx.resolver.constStr(first) : undefined, kind }
}

const pathOrigin = async (c: Ctx, arg: TsExpression, v: SinkVerdict): Promise<{ readonly base: string | undefined; readonly kind: "join" | "resolve" } | undefined> => {
  const direct = await pathBaseOf(c, arg)
  if (direct !== undefined) return direct
  const origins = await mapAsync(v.defs, async (d) => await pathBaseOf(c, d))
  if (origins.length === 0 || origins.some((o) => o === undefined)) return undefined
  const first = origins[0]!
  return origins.every((o) => o!.base === first.base && o!.kind === first.kind) ? first : { base: undefined, kind: first.kind }
}

const extractFallbackLiteral = async (c: Ctx, raw: TsExpression, depth = 0): Promise<string | undefined> => {
  if (depth >= 6) return undefined
  const { ts } = c
  const e = unwrapExpr(ts, raw)
  if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return e.text.startsWith("/") ? e.text : undefined
  if (ts.isCallExpression(e) && ts.isIdentifier(e.expression) && STR_WRAPS.has(e.expression.text) && e.arguments[0] !== undefined) {
    return await extractFallbackLiteral(c, e.arguments[0], depth + 1)
  }
  if (ts.isBinaryExpression(e) && (e.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || e.operatorToken.kind === ts.SyntaxKind.BarBarToken)) {
    return await extractFallbackLiteral(c, e.right, depth + 1)
  }
  if (ts.isIdentifier(e)) {
    const decl = (await c.prog.symbolOf(e))?.valueDeclaration
    if (decl !== undefined && ts.isVariableDeclaration(decl) && decl.initializer !== undefined) {
      return await extractFallbackLiteral(c, decl.initializer, depth + 1)
    }
  }
  return undefined
}

const findTaintedBaseInfo = async (c: Ctx, e: TsExpression | undefined): Promise<{ readonly found: true; readonly intendedBase: string | undefined } | undefined> => {
  if (e === undefined) return undefined
  const { ts } = c
  const u = unwrapExpr(ts, e)
  if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.PlusToken && (await isTainted(c, u.left))) {
    return { found: true, intendedBase: await extractFallbackLiteral(c, u.left) }
  }
  if (ts.isTemplateExpression(u) && u.head.text.length === 0 && u.templateSpans.length > 0 && (await isTainted(c, u.templateSpans[0]!.expression))) {
    return { found: true, intendedBase: await extractFallbackLiteral(c, u.templateSpans[0]!.expression) }
  }
  if (ts.isCallExpression(u) && (await pathCallKind(c.prog, u)) !== undefined && u.arguments[0] !== undefined && (await isTainted(c, u.arguments[0]))) {
    return { found: true, intendedBase: await extractFallbackLiteral(c, u.arguments[0]) }
  }
  return undefined
}

const findDynamicPathInfo = async (c: Ctx, arg: TsExpression, v: SinkVerdict): Promise<{ readonly found: true; readonly intendedBase: string | undefined } | undefined> => {
  const direct = await findTaintedBaseInfo(c, arg)
  if (direct !== undefined) return direct
  for (const d of v.defs) {
    const hit = await findTaintedBaseInfo(c, d)
    if (hit !== undefined) return hit
  }
  return undefined
}

const checkPath = async (c: Ctx, flow: FunctionFlow, call: tsM.CallExpression, arg: TsExpression): Promise<void> => {
  if (c.opts.enabledRuleIds !== undefined && !c.opts.enabledRuleIds.has("http/path-traversal-bypass")) return
  if (!(await isTainted(c, arg))) return
  const v = await verdictFor(c, flow, call, arg, "path")
  const origin = await pathOrigin(c, arg, v)
  const [symbol, line] = [arg.getText(c.sf), lineOf(c.sf, call.getStart(c.sf))]
  if (origin === undefined && v.weak.length === 0 && v.status !== "proved") {
    const dyn = await findDynamicPathInfo(c, arg, v)
    if (dyn !== undefined) {
      await solveDynamicBasePathObs(c.filePath, line, symbol, dyn.intendedBase, c.memo, c.opts, c.out)
    }
    return
  }
  if (v.status === "proved") {
    const callee = unwrapExpr(c.ts, call.expression)
    const responder = c.ts.isPropertyAccessExpression(callee) && callee.name.text === "sendFile" ? rootIdentNode(c.ts, callee.expression) : undefined
    if (!(await isDeclaredFileOperation(c.prog, callee)) && (responder === undefined || !c.responseIds.has((await c.prog.symbolId(responder)) ?? ""))) {
      return inconclusiveOb(c, "http/path-traversal-bypass", line, symbol, "the file operation is not bound to a supported filesystem or response API")
    }
    c.out.push({
      ruleId: "http/path-traversal-bypass",
      file: c.filePath,
      line,
      symbol,
      safe: true,
      message: `Path "${symbol}" remains lexically within the configured directory.`,
      defensiveEvidence:
        "A forward CFG fixed point checked the resolved POSIX path and segment boundary on every incoming edge. Filesystem symlinks, mounts, and subsequent filesystem changes are outside the modeled policy.",
    })
    return
  }
  if (v.status === "inconclusive") return inconclusiveOb(c, "http/path-traversal-bypass", line, symbol, `unmodeled: ${v.reasons.join("; ")}`)
  const guardBase = v.weak.find((g) => g.kind === "startsWith" && g.value.startsWith("/"))?.value
  const base = origin !== undefined ? origin.base : guardBase
  if (base === undefined) return inconclusiveOb(c, "http/path-traversal-bypass", line, symbol, "base directory is not a constant")
  await solvePathObs(c.filePath, line, symbol, base, v.weak, origin?.kind === "resolve" || origin?.kind === "join", c.memo, c.opts, c.out)
}

const directSinks = (ts: TsModule, fn: tsM.FunctionLikeDeclaration): tsM.CallExpression[] => {
  const out: tsM.CallExpression[] = []
  const visit = (n: TsNode): void => {
    if (n !== fn && isFnLike(ts, n)) return
    if (ts.isCallExpression(n) && (httpSinkArg(ts, n) !== undefined || fsSinkArg(ts, n) !== undefined)) out.push(n)
    ts.forEachChild(n, visit)
  }
  if (fn.body !== undefined) visit(fn.body)
  return out
}

const checkFunction = async (c: Ctx, fn: tsM.FunctionLikeDeclaration): Promise<void> => {
  const sinks = directSinks(c.ts, fn)
  if (sinks.length === 0) return
  const flow = await analyzeFunctionFlow(c.prog, fn)
  for (const call of sinks) {
    const httpArg = httpSinkArg(c.ts, call)
    if (httpArg !== undefined) await checkSsrf(c, flow, call, httpArg)
    const fsArg = fsSinkArg(c.ts, call)
    if (fsArg !== undefined) await checkPath(c, flow, call, fsArg)
  }
}

const batchBySource = new WeakMap<TsSourceFile, readonly DataflowFile[]>()
const dataflowFilesFor = (sf: TsSourceFile, filePath: string): readonly DataflowFile[] => {
  const hit = batchBySource.get(sf)
  if (hit !== undefined) return hit
  const files = [{ path: filePath, code: sf.text }]
  batchBySource.set(sf, files)
  return files
}

/** Extract and Z3 QF_S verify SSRF URL and path traversal guard obligations for one source file. */
export const extractHttpGuardObligations = async (ts: TsModule, sf: TsSourceFile, filePath: string, opts: HttpGuardOptions = {}): Promise<readonly HttpGuardObligation[]> => {
  const files = opts.projectFiles !== undefined ? await collectImportedProjectFiles(ts, filePath, sf.text, opts.projectFiles) : []
  const prog = await getOrCreateDataflowProgram(ts, files.length > 1 ? files : dataflowFilesFor(sf, filePath))
  const psf = prog.getSourceFile(filePath)
  if (psf === undefined) return []
  const trustByFile = new Map<TsSourceFile, (ctx: GuardFlowCtx, key: string) => Promise<boolean>>()
  const trustFor = async (file: TsSourceFile, key: string): Promise<boolean> => {
    let fn = trustByFile.get(file)
    if (fn === undefined) {
      fn = await makeCollectionTrust(prog, file)
      trustByFile.set(file, fn)
    }
    return await fn({ prog, sf: file, resolver, trustedCollection: async (k) => await trustFor(file, k) }, key)
  }
  const resolver = makeGuardResolver(prog)
  const flowCtx: GuardFlowCtx = { prog, sf: psf, resolver, trustedCollection: async (k) => await trustFor(psf, k) }
  const helperEnv: HelperAnalysisEnv = {
    prog,
    resolver,
    analyzeFlow: async (fn) => await analyzeFunctionFlow(prog, fn),
    trustedCollection: async (file, key) => await trustFor(file, key),
    isBenignCall: async (n) => await isBenignCall(c, n),
    visiting: new Set(),
  }
  const responses = new Set<string>()
  const routeHandlers = new Set<TsNode>()
  const registry = await collectRegisteredRoutes(prog, psf)
  for (const route of registry.routes) {
    for (const handler of [route.handler, ...route.middleware]) {
      if (handler.fn !== undefined) routeHandlers.add(handler.fn)
      if (route.dialect !== "express") continue
      const param = handler.fn?.parameters[1]
      const id = param !== undefined && prog.ts.isIdentifier(param.name) ? await prog.symbolId(param.name) : undefined
      if (id !== undefined) responses.add(id)
    }
  }
  for (const route of await collectTrpcRoutes(prog, psf)) {
    if (route.handler.fn !== undefined) routeHandlers.add(route.handler.fn)
  }
  const c: Ctx = { prog, ts: prog.ts, sf: psf, filePath, flowCtx, helperEnv, requestIds: new Set(), tainted: new Set(), responseIds: responses, memo: new Map(), opts, out: [] }
  const fns: tsM.FunctionLikeDeclaration[] = []
  const visit = (n: TsNode): void => {
    if (isFnLike(c.ts, n) && n.body !== undefined) fns.push(n)
    c.ts.forEachChild(n, visit)
  }
  visit(psf)
  await seedTaint(c, routeHandlers, fns)
  for (const fn of fns) await checkFunction(c, fn)
  return c.out
}
