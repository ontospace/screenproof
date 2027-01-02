// A lazy Angular registration is reachable only through the export selected
// by the loader. Do not combine every RouterModule.forChild() in a project.
import { filterAsync } from "../lang/ts/async"
import type * as TS from "../lang/ts"
import { exported, importBinding, resolveFunction } from "../frameworks/expo/source-bindings"
import { getObjProp } from "./ast-helpers"
import type { Bindings } from "./routes-bindings"

const returned = async (ctx: Bindings, expression: TS.Expression): Promise<TS.Expression | undefined> => {
  const { ts } = ctx.program
  const fn = await resolveFunction(ctx.program, expression)
  if (!fn?.body) return undefined
  if (!ts.isBlock(fn.body)) return await ctx.value(fn.body)
  const first = fn.body.statements[0]
  return fn.body.statements.length === 1 && first && ts.isReturnStatement(first) && first.expression ? await ctx.value(first.expression) : undefined
}

/** A canMatch guard can also navigate or read changing state. Only reduce
 * a list of callbacks whose complete body returns a known Boolean. */
export const constantCanMatch = async (ctx: Bindings, expression: TS.Expression): Promise<boolean | undefined> => {
  const { ts } = ctx.program
  const guards = await ctx.value(expression)
  if (!ts.isArrayLiteralExpression(guards)) return undefined
  for (const callback of guards.elements) {
    const value = await returned(ctx, callback)
    if (value?.kind === ts.SyntaxKind.FalseKeyword) return false
    if (value?.kind !== ts.SyntaxKind.TrueKeyword) return undefined
  }
  return true
}

const moduleRoutes = async (ctx: Bindings, decl: TS.ClassDeclaration): Promise<TS.Expression | undefined> => {
  const { ts } = ctx.program
  for (const decorator of ts.getDecorators(decl) ?? []) {
    const call = decorator.expression
    if (!ts.isCallExpression(call) || !call.arguments[0]) continue
    const api = await importBinding(ctx.program, call.expression)
    if (api?.module !== "@angular/core" || api.names.join(".") !== "NgModule") continue
    const config = await ctx.value(call.arguments[0])
    if (!ts.isObjectLiteralExpression(config)) continue
    const imported = getObjProp(ts, config, "imports")
    const imports = imported && (await ctx.value(imported))
    if (!imports || !ts.isArrayLiteralExpression(imports)) continue
    const matches = await filterAsync(imports.elements, async (item) => ts.isCallExpression(item) && (await ctx.api(item.expression)) === "angular.RouterModule.forChild")
    const first = matches[0]
    if (first && ts.isCallExpression(first) && matches.length === 1) return first.arguments[0]
  }
  return undefined
}

/** Resolve () => import("...").then(module => module.TABLE) by binding. */
export const lazyRouteArray = async (ctx: Bindings, loader: TS.Expression): Promise<TS.Expression | undefined> => {
  const { ts } = ctx.program
  const value = await returned(ctx, loader)
  if (!value || !ts.isCallExpression(value)) return undefined
  let load = value
  let name = "default"
  const chain = value.expression
  if (ts.isPropertyAccessExpression(chain) && chain.name.text === "then" && ts.isCallExpression(chain.expression)) {
    load = chain.expression
    const selection = value.arguments[0]
    if (!selection) return undefined
    const callback = await resolveFunction(ctx.program, selection)
    const param = callback?.parameters[0]
    const result = await returned(ctx, selection)
    if (!param || !ts.isIdentifier(param.name) || !result || !ts.isPropertyAccessExpression(result)) return undefined
    if ((await ctx.program.symbolOf(result.expression))?.valueDeclaration !== param) return undefined
    name = result.name.text
  }
  const spec = load.arguments[0]
  if (load.expression.kind !== ts.SyntaxKind.ImportKeyword || !spec || !ts.isStringLiteralLike(spec)) return undefined
  const sf = ctx.program.resolveSourceFile(ctx.path(load), spec.text)
  const declaration = sf && (await exported(ctx.program, sf, name))
  if (!declaration) return undefined
  if (ts.isVariableDeclaration(declaration) && ts.isIdentifier(declaration.name)) return declaration.name
  if (ts.isExportAssignment(declaration)) return declaration.expression
  return ts.isClassDeclaration(declaration) ? await moduleRoutes(ctx, declaration) : undefined
}
