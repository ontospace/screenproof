// Recover route registrations from framework imports, constructor identities, and ordered calls.
import { flatMapAsync, forEachChildAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type * as ts from "../../lang/ts"
import { resolveLocalTsImport, unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { constInitializer, declarationOf, moduleExportOf, resolveSourceFn, staticMemberName } from "../server-flow/source"
import { isFunction, siteOf, type FlowFunction } from "../server-flow/types"
import { importedTypeOf } from "./guard-helpers"

export type HttpDialect = "express" | "fastify" | "hono" | "koa" | "trpc"
const ROUTE_METHODS = new Set(["get", "head", "options", "post", "put", "patch", "delete", "all"])
const KOA_ROUTERS = new Set(["@koa/router", "koa-router"])

interface Router {
  readonly id: string
  readonly dialect: HttpDialect
  readonly chainedPath?: string
  readonly caseSensitive?: boolean
}

interface HandlerArg {
  readonly expression: ts.Expression
  readonly fn?: FlowFunction
}

export interface RegisteredRoute {
  readonly call: ts.CallExpression
  readonly dialect: HttpDialect
  readonly routerId: string
  readonly method: string
  readonly path: string | undefined
  readonly middleware: readonly HandlerArg[]
  readonly handler: HandlerArg
  readonly registrationUncertainty?: string
}

export interface TrpcMount {
  readonly call: ts.CallExpression
  readonly prefix: string | undefined
  readonly routerExpr: ts.Expression
}

export interface RouteRegistry {
  readonly routes: readonly RegisteredRoute[]
  readonly expressErrors: readonly { readonly routerId: string; readonly call: ts.CallExpression }[]
  readonly trpcMounts?: readonly TrpcMount[]
}

const FASTIFY_PLUGIN_TYPES: Readonly<Record<string, ReadonlySet<string>>> = {
  fastify: new Set(["FastifyPluginAsync", "FastifyPluginCallback"]),
  "@fastify/type-provider-typebox": new Set(["FastifyPluginAsyncTypebox", "FastifyPluginCallbackTypebox"]),
}

const importedDialect = (module: string, name: string, construct: boolean): HttpDialect | undefined => {
  if (module === "express" && !construct && (name === "default" || name === "*" || name === "Router")) return "express"
  if (module === "fastify" && !construct && (name === "default" || name === "*" || name === "fastify")) return "fastify"
  if ((module === "hono" || module.startsWith("hono/")) && construct && name === "Hono") return "hono"
  if (module === "@hono/zod-openapi" && construct && name === "OpenAPIHono") return "hono"
  if (KOA_ROUTERS.has(module) && construct && (name === "default" || name === "*")) return "koa"
  return undefined
}

const isFastifyTypeRef = async (prog: DataflowProgram, typeNode: ts.TypeNode | undefined, kinds: Readonly<Record<string, ReadonlySet<string>>>): Promise<boolean> => {
  const { ts } = prog
  if (typeNode === undefined) return false
  if (ts.isParenthesizedTypeNode(typeNode)) return await isFastifyTypeRef(prog, typeNode.type, kinds)
  if (!ts.isTypeReferenceNode(typeNode) || !ts.isIdentifier(typeNode.typeName)) return false
  const api = (await moduleExportOf(prog, typeNode.typeName)) ?? (await importedTypeOf(prog, typeNode.typeName))
  return api !== undefined && kinds[api.module]?.has(api.name) === true
}

const isFastifyPluginFn = async (prog: DataflowProgram, node: ts.Node): Promise<boolean> => {
  const { ts } = prog
  if (!ts.isArrowFunction(node) && !ts.isFunctionExpression(node) && !ts.isFunctionDeclaration(node)) return false
  const firstParam = node.parameters[0]
  if (firstParam !== undefined && (await isFastifyTypeRef(prog, firstParam.type, { fastify: new Set(["FastifyInstance"]) }))) return true
  const parent = node.parent
  if (parent !== undefined && ts.isVariableDeclaration(parent) && parent.initializer === node && (await isFastifyTypeRef(prog, parent.type, FASTIFY_PLUGIN_TYPES))) return true
  if (parent !== undefined && (ts.isAsExpression(parent) || ts.isSatisfiesExpression(parent)) && parent.expression === node) {
    if (await isFastifyTypeRef(prog, parent.type, FASTIFY_PLUGIN_TYPES)) return true
  }
  return false
}

const stringValue = async (prog: DataflowProgram, expr: ts.Expression | undefined, seen = new Set<ts.Node>()): Promise<string | undefined> => {
  const { ts } = prog
  if (expr === undefined) return undefined
  const node = unwrapExpr(ts, expr)
  if (seen.has(node) || seen.size >= 12) return undefined
  seen.add(node)
  if (ts.isStringLiteralLike(node)) return node.text
  if (!ts.isIdentifier(node)) return undefined
  return await stringValue(prog, constInitializer(prog, await declarationOf(prog, node)), seen)
}

const callMember = (prog: DataflowProgram, expr: ts.Expression): { readonly recv: ts.Expression; readonly name: string } | undefined => {
  const { ts } = prog
  const callee = unwrapExpr(ts, expr)
  const name = ts.isPropertyAccessExpression(callee) ? callee.name.text : ts.isElementAccessExpression(callee) ? staticMemberName(prog, callee.argumentExpression) : undefined
  return name !== undefined && (ts.isPropertyAccessExpression(callee) || ts.isElementAccessExpression(callee)) ? { recv: callee.expression, name } : undefined
}

const routerFor = async (prog: DataflowProgram, raw: ts.Expression, pluginRouters: ReadonlyMap<string, Router>, seen = new Set<ts.Node>()): Promise<Router | undefined> => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  if (seen.has(expr) || seen.size >= 12) return undefined
  seen.add(expr)
  if (ts.isIdentifier(expr)) {
    const symId = await prog.symbolId(expr)
    const plugged = symId !== undefined ? pluginRouters.get(symId) : undefined
    if (plugged !== undefined) return plugged
    const init = constInitializer(prog, await declarationOf(prog, expr))
    return init === undefined ? undefined : await routerFor(prog, init, pluginRouters, seen)
  }
  if (!ts.isCallExpression(expr) && !ts.isNewExpression(expr)) return undefined
  const api = await moduleExportOf(prog, expr.expression)
  const dialect = api === undefined ? undefined : importedDialect(api.module, api.name, ts.isNewExpression(expr))
  if (dialect !== undefined) {
    const opts = dialect === "express" && api?.name === "Router" ? properties(prog, expr.arguments?.[0]) : undefined
    const flag = opts?.get("caseSensitive")
    const caseSensitive = flag === undefined ? undefined : await prog.isKnownConstantBool(flag)
    return { dialect, id: siteOf(expr), ...(caseSensitive === undefined ? {} : { caseSensitive }) }
  }
  const member = callMember(prog, expr.expression)
  if (member === undefined || !ts.isCallExpression(expr)) return undefined
  const router = await routerFor(prog, member.recv, pluginRouters, seen)
  if (router?.dialect === "express" && member.name === "route") {
    const path = await stringValue(prog, expr.arguments[0])
    return path === undefined ? undefined : { ...router, chainedPath: path }
  }
  if (router !== undefined && ROUTE_METHODS.has(member.name)) return router
  return undefined
}

const handlerArgs = async (prog: DataflowProgram, exprs: readonly ts.Expression[]): Promise<readonly HandlerArg[]> => {
  const { ts } = prog
  return await flatMapAsync(exprs, async (expression) => {
    const node = unwrapExpr(ts, expression)
    if (ts.isArrayLiteralExpression(node)) return await handlerArgs(prog, node.elements)
    const fn = await resolveSourceFn(prog, expression)
    return [fn === undefined ? { expression } : { fn, expression }]
  })
}

const properties = (prog: DataflowProgram, expr: ts.Expression | undefined): ReadonlyMap<string, ts.Expression> | undefined => {
  if (expr === undefined) return undefined
  const { ts } = prog
  const node = unwrapExpr(ts, expr)
  if (!ts.isObjectLiteralExpression(node)) return undefined
  const fields = new Map<string, ts.Expression>()
  for (const prop of node.properties) {
    if (ts.isPropertyAssignment(prop) && (ts.isIdentifier(prop.name) || ts.isStringLiteralLike(prop.name))) fields.set(prop.name.text, prop.initializer)
    else if (ts.isShorthandPropertyAssignment(prop)) fields.set(prop.name.text, prop.name)
    else return undefined
  }
  return fields
}

interface RegisteredMiddleware {
  readonly prefix: string | undefined
  readonly args: readonly HandlerArg[]
  readonly conditional: boolean
}

const pathApplies = (prefix: string | undefined, path: string | undefined, caseSensitive: boolean): boolean | undefined => {
  if (prefix === "/") return true
  const dynamic = /[:*?()[\]{}]/
  if (prefix === undefined || path === undefined || dynamic.test(prefix)) return undefined
  const normalized = prefix.endsWith("/") ? prefix.slice(0, -1) : prefix
  const pathSegments = (caseSensitive ? path : path.toLowerCase()).split("/")
  const prefixSegments = (caseSensitive ? normalized : normalized.toLowerCase()).split("/")
  for (const [index, expected] of prefixSegments.entries()) {
    const segment = pathSegments[index]
    if (segment === undefined) return false
    if (dynamic.test(segment)) return undefined
    if (segment !== expected) return segment.startsWith(`${expected}.`) ? undefined : false
  }
  return true
}

export const collectRegisteredRoutes = async (prog: DataflowProgram, sf: ts.SourceFile): Promise<RouteRegistry> => {
  const { ts } = prog
  const routes: RegisteredRoute[] = []
  const expressErrors: RouteRegistry["expressErrors"][number][] = []
  const trpcMounts: TrpcMount[] = []
  const pluginRouters = new Map<string, Router>()
  const uses = new Map<string, RegisteredMiddleware[]>()
  const caseModes = new Map<string, boolean | undefined>()
  const putUse = (router: Router, prefix: string | undefined, args: readonly HandlerArg[], conditional: boolean): void => {
    uses.set(router.id, [...(uses.get(router.id) ?? []), { prefix, args, conditional }])
  }
  const route = (call: ts.CallExpression, router: Router, method: string, path: string | undefined, args: readonly HandlerArg[], conditional: boolean): void => {
    const handler = args.at(-1)
    if (handler === undefined) return
    const applies = (uses.get(router.id) ?? []).map((use) => ({
      use,
      matches:
        router.dialect === "express" || use.prefix === "/"
          ? caseModes.has(router.id) && caseModes.get(router.id) === undefined && use.prefix !== "/"
            ? undefined
            : pathApplies(use.prefix, path, caseModes.get(router.id) ?? router.caseSensitive ?? false)
          : undefined,
    }))
    const middleware = [...applies.flatMap(({ use, matches }) => (matches === true && !use.conditional ? use.args : [])), ...args.slice(0, -1)]
    const uncertain = conditional || applies.some(({ use, matches }) => matches === undefined || (matches && use.conditional))
    if (call.getSourceFile() !== sf) return
    routes.push({
      call,
      dialect: router.dialect,
      routerId: router.id,
      method,
      path,
      handler,
      middleware,
      ...(uncertain ? { registrationUncertainty: "registration or matching middleware depends on an unresolved control path or path matcher" } : {}),
    })
  }
  const register = async (call: ts.CallExpression, conditional: boolean): Promise<void> => {
    const member = callMember(prog, call.expression)
    if (member === undefined) return
    const router = await routerFor(prog, member.recv, pluginRouters)
    if (router === undefined) return
    const first = call.arguments[0]
    if (router.dialect === "hono" && member.name === "openapi" && first !== undefined && call.arguments[1] !== undefined) {
      const routeDef = unwrapExpr(ts, first)
      const resolvedDef = ts.isIdentifier(routeDef) ? constInitializer(prog, await declarationOf(prog, routeDef)) : routeDef
      const defExpr = resolvedDef !== undefined ? unwrapExpr(ts, resolvedDef) : undefined
      if (defExpr !== undefined && ts.isCallExpression(defExpr)) {
        const api = await moduleExportOf(prog, defExpr.expression)
        if (api?.module === "@hono/zod-openapi" && api.name === "createRoute") {
          const cfg = properties(prog, defExpr.arguments[0])
          const method = (await stringValue(prog, cfg?.get("method")))?.toLowerCase()
          const path = await stringValue(prog, cfg?.get("path"))
          const mwExpr = cfg?.get("middleware")
          const mwArgs = mwExpr !== undefined ? await handlerArgs(prog, [mwExpr]) : []
          const handler = await handlerArgs(prog, [call.arguments[1]])
          if (method !== undefined && ROUTE_METHODS.has(method)) route(call, router, method, path, [...mwArgs, ...handler], conditional)
        }
      }
      return
    }
    if (router.dialect === "express" && ["enable", "disable", "set"].includes(member.name) && (await stringValue(prog, first)) === "case sensitive routing") {
      const value = call.arguments[1]
      caseModes.set(
        router.id,
        conditional ? undefined : member.name === "set" ? (value === undefined ? undefined : await prog.isKnownConstantBool(value)) : member.name === "enable"
      )
      return
    }
    if (member.name === "use" && (router.dialect === "express" || router.dialect === "hono")) {
      const path = await stringValue(prog, first)
      const omitted = first !== undefined && ((await resolveSourceFn(prog, first)) !== undefined || (ts.isIdentifier(first) && (await declarationOf(prog, first)) === undefined))
      const hasPath = path !== undefined || (!omitted && first !== undefined && (ts.isRegularExpressionLiteral(first) || call.arguments.length > 1))
      const rawSlice = call.arguments.slice(hasPath ? 1 : 0)
      const middlewareSlice: ts.Expression[] = []
      for (const rawArg of rawSlice) {
        const arg = unwrapExpr(ts, rawArg)
        if (router.dialect === "hono" && ts.isCallExpression(arg)) {
          const api = await moduleExportOf(prog, arg.expression)
          if (api?.module === "@hono/trpc-server" && api.name === "trpcServer") {
            const routerExpr = properties(prog, arg.arguments[0])?.get("router")
            if (routerExpr !== undefined && call.getSourceFile() === sf) trpcMounts.push({ call, prefix: path, routerExpr })
            continue
          }
        }
        middlewareSlice.push(rawArg)
      }
      const args = await handlerArgs(prog, middlewareSlice)
      if (call.getSourceFile() === sf && router.dialect === "express" && args.some((a) => a.fn?.parameters.length === 4)) expressErrors.push({ routerId: router.id, call })
      const nonErrorHandlers = router.dialect === "express" ? args.filter((a) => a.fn?.parameters.length !== 4) : args
      if (nonErrorHandlers.length > 0) putUse(router, hasPath ? (router.dialect === "hono" && path === "*" ? "/" : path) : "/", nonErrorHandlers, conditional)
      return
    }
    if (router.dialect === "fastify" && member.name === "addHook" && ["onRequest", "preValidation", "preHandler"].includes((await stringValue(prog, first)) ?? "")) {
      putUse(router, "/", await handlerArgs(prog, call.arguments.slice(1)), conditional)
      return
    }
    if (router.dialect === "fastify" && member.name === "route") {
      const options = properties(prog, first)
      const methodExpr = options?.get("method")
      const handler = options?.get("handler")
      if (handler === undefined || methodExpr === undefined) return
      const methods = ts.isArrayLiteralExpression(methodExpr) ? methodExpr.elements : [methodExpr]
      const preHandlers = await flatMapAsync(["onRequest", "preValidation", "preHandler"], async (phase) => {
        const hook = options?.get(phase)
        return hook === undefined ? [] : await handlerArgs(prog, [hook])
      })
      for (const raw of methods) {
        const method = (await stringValue(prog, raw))?.toLowerCase()
        if (method !== undefined && ROUTE_METHODS.has(method))
          route(call, router, method, await stringValue(prog, options?.get("url")), [...preHandlers, ...(await handlerArgs(prog, [handler]))], conditional)
      }
      return
    }
    if (!ROUTE_METHODS.has(member.name)) return
    const offset = router.chainedPath === undefined ? 1 : 0
    let args = call.arguments.slice(offset)
    let fastifyHooks: readonly HandlerArg[] = []
    if (router.dialect === "fastify" && args.length >= 2) {
      const opts = properties(prog, args[0])
      if (opts === undefined) return
      fastifyHooks = await flatMapAsync(["onRequest", "preValidation", "preHandler"], async (key) => {
        const source = opts.get(key)
        return source === undefined ? [] : await handlerArgs(prog, [source])
      })
      args = args.slice(1)
    }
    route(call, router, member.name, router.chainedPath ?? (await stringValue(prog, first)), [...fastifyHooks, ...(await handlerArgs(prog, args))], conditional)
  }
  const visit = async (node: ts.Node, conditional: boolean, insidePlugin = false): Promise<void> => {
    if (ts.isClassLike(node)) return
    if (isFunction(ts, node)) {
      if (insidePlugin) return
      if (await isFastifyPluginFn(prog, node)) {
        const param = (node as ts.FunctionLikeDeclaration).parameters[0]
        const paramId = param !== undefined && ts.isIdentifier(param.name) ? await prog.symbolId(param.name) : undefined
        const body = (node as ts.FunctionLikeDeclaration).body
        if (paramId !== undefined && body !== undefined) {
          pluginRouters.set(paramId, { dialect: "fastify", id: siteOf(param!) })
          await visit(body, conditional, true)
        }
      }
      return
    }
    if (ts.isIfStatement(node)) {
      const fixed = await prog.isKnownConstantBool(node.expression)
      await visit(node.expression, conditional, insidePlugin)
      if (fixed !== false) await visit(node.thenStatement, conditional || fixed === undefined, insidePlugin)
      if (fixed !== true && node.elseStatement !== undefined) await visit(node.elseStatement, conditional || fixed === undefined, insidePlugin)
      return
    }
    const uncertain = conditional || ts.isIterationStatement(node, false) || ts.isTryStatement(node) || ts.isSwitchStatement(node) || ts.isConditionalExpression(node)
    await forEachChildAsync(node, async (child) => await visit(child, uncertain, insidePlugin))
    if (ts.isCallExpression(node)) await register(node, uncertain)
  }
  const files = new Set(prog.program.getSourceFiles().map((file) => file.fileName.replace(/^\//, "")))
  const done = new Set<ts.SourceFile>()
  const pending = new Set<ts.SourceFile>()
  let cyclic = false
  const initialize = async (file: ts.SourceFile): Promise<void> => {
    if (done.has(file)) return
    if (pending.has(file)) {
      cyclic = true
      return
    }
    pending.add(file)
    for (const stmt of file.statements) {
      if ((!ts.isImportDeclaration(stmt) || isTypeOnlyImport(stmt.importClause) === true) && (!ts.isExportDeclaration(stmt) || stmt.isTypeOnly)) continue
      if (stmt.moduleSpecifier === undefined || !ts.isStringLiteral(stmt.moduleSpecifier)) continue
      const resolved = resolveLocalTsImport(file.fileName.replace(/^\//, ""), stmt.moduleSpecifier.text, files)
      const dependency = resolved === undefined ? undefined : prog.getSourceFile(resolved)
      if (dependency !== undefined) await initialize(dependency)
    }
    pending.delete(file)
    done.add(file)
    await visit(file, cyclic)
  }
  await initialize(sf)
  return { routes, expressErrors, trpcMounts }
}
