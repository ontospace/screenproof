// Resolve tRPC built procedures by factory and method identity. Application procedure names
// carry no authentication meaning.
import { forEachChildAsync } from "../../lang/ts/async"
import type * as ts from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { constInitializer, declarationOf, moduleExportOf, resolveSourceFn } from "../server-flow/source"
import { isFunction, siteOf } from "../server-flow/types"
import type { RegisteredRoute } from "./registrations"

const SETUP_METHODS = new Set(["input", "output", "meta", "use"])

const trpcFactory = async (prog: DataflowProgram, expression: ts.Expression, seen = new Set<ts.Node>()): Promise<string | undefined> => {
  const { ts } = prog
  const node = unwrapExpr(ts, expression)
  if (seen.has(node) || seen.size >= 16) return undefined
  seen.add(node)
  const api = await moduleExportOf(prog, node)
  if (api?.module === "@trpc/server" && api.name === "initTRPC") return siteOf(node)
  if (ts.isIdentifier(node)) {
    const init = constInitializer(prog, await declarationOf(prog, node))
    return init === undefined ? undefined : await trpcFactory(prog, init, seen)
  }
  if (!ts.isCallExpression(node) || !ts.isPropertyAccessExpression(node.expression) || !["create", "context", "meta"].includes(node.expression.name.text)) return undefined
  const source = await trpcFactory(prog, node.expression.expression, seen)
  if (source === undefined) return undefined
  return node.expression.name.text === "create" ? siteOf(node) : source
}

type Procedure = { readonly router: string; readonly middleware: readonly RegisteredRoute["middleware"][number][] }

const procedureFor = async (prog: DataflowProgram, expression: ts.Expression, seen = new Set<ts.Node>()): Promise<Procedure | undefined> => {
  const { ts } = prog
  const node = unwrapExpr(ts, expression)
  if (seen.has(node) || seen.size >= 16) return undefined
  seen.add(node)
  if (ts.isIdentifier(node)) {
    const init = constInitializer(prog, await declarationOf(prog, node))
    return init === undefined ? undefined : await procedureFor(prog, init, seen)
  }
  if (ts.isPropertyAccessExpression(node) && node.name.text === "procedure") {
    const router = await trpcFactory(prog, node.expression)
    return router === undefined ? undefined : { router, middleware: [] }
  }
  if (!ts.isCallExpression(node) || !ts.isPropertyAccessExpression(node.expression) || !SETUP_METHODS.has(node.expression.name.text)) return undefined
  const receiver = await procedureFor(prog, node.expression.expression, seen)
  const first = node.arguments[0]
  if (receiver === undefined || node.expression.name.text !== "use" || first === undefined) return receiver
  let candidate = first
  if (
    ts.isCallExpression(first) &&
    ts.isPropertyAccessExpression(first.expression) &&
    first.expression.name.text === "middleware" &&
    (await trpcFactory(prog, first.expression.expression)) !== undefined &&
    first.arguments[0] !== undefined
  )
    candidate = first.arguments[0]
  const fn = await resolveSourceFn(prog, candidate)
  return { ...receiver, middleware: [...receiver.middleware, fn === undefined ? { expression: candidate } : { expression: candidate, fn }] }
}

const isTrpcRouterFactory = async (prog: DataflowProgram, expr: ts.Expression, seen = new Set<ts.Node>()): Promise<boolean> => {
  const { ts } = prog
  const node = unwrapExpr(ts, expr)
  if (seen.has(node) || seen.size >= 16) return false
  seen.add(node)
  if (ts.isIdentifier(node)) {
    const init = constInitializer(prog, await declarationOf(prog, node))
    return init !== undefined && (await isTrpcRouterFactory(prog, init, seen))
  }
  return ts.isPropertyAccessExpression(node) && node.name.text === "router" && (await trpcFactory(prog, node.expression)) !== undefined
}

export const collectTrpcRoutes = async (prog: DataflowProgram, sf: ts.SourceFile): Promise<readonly RegisteredRoute[]> => {
  const { ts } = prog
  const routes: RegisteredRoute[] = []
  const seenCalls = new Set<ts.CallExpression>()
  const visit = async (n: ts.Node, uncertain: boolean): Promise<void> => {
    if (isFunction(ts, n) || ts.isClassLike(n)) return
    const conditional = uncertain || ts.isIfStatement(n) || ts.isConditionalExpression(n) || ts.isIterationStatement(n, false)
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "mutation" && n.arguments[0] !== undefined && !seenCalls.has(n)) {
      const procedure = await procedureFor(prog, n.expression.expression)
      if (procedure !== undefined) {
        seenCalls.add(n)
        const expression = n.arguments[0]
        const fn = await resolveSourceFn(prog, expression)
        const owner = n.parent
        const name = ts.isVariableDeclaration(owner) || ts.isPropertyAssignment(owner) ? owner.name.getText() : "mutation"
        routes.push({
          call: n,
          dialect: "trpc",
          routerId: procedure.router,
          method: "post",
          path: `tRPC.${name}`,
          handler: fn === undefined ? { expression } : { expression, fn },
          middleware: procedure.middleware,
          ...(conditional ? { registrationUncertainty: "procedure construction is control-dependent" } : {}),
        })
      }
    }
    if (ts.isCallExpression(n) && (await isTrpcRouterFactory(prog, n.expression)) && n.arguments[0] !== undefined) {
      const arg = unwrapExpr(ts, n.arguments[0])
      if (ts.isObjectLiteralExpression(arg)) {
        for (const prop of arg.properties) {
          if (ts.isPropertyAssignment(prop)) await visit(prop.initializer, conditional)
        }
        return
      }
    }
    await forEachChildAsync(n, async (child) => await visit(child, conditional))
  }
  await visit(sf, false)
  return routes
}
