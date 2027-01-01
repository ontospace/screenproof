// A lazy Angular registration is reachable only through the export selected
// by the loader. Do not combine every RouterModule.forChild() in a project.
import type TS from "typescript"
import { exported, importBinding, resolveFunction } from "../frameworks/expo/source-bindings"
import { getObjProp } from "./ast-helpers"
import type { Bindings } from "./routes-bindings"

const returned = (ctx: Bindings, expression: TS.Expression): TS.Expression | undefined => {
  const { ts } = ctx.program
  const fn = resolveFunction(ctx.program, expression)
  if (!fn?.body) return undefined
  if (!ts.isBlock(fn.body)) return ctx.value(fn.body)
  const first = fn.body.statements[0]
  return fn.body.statements.length === 1 && first && ts.isReturnStatement(first) && first.expression ? ctx.value(first.expression) : undefined
}

/** A canMatch guard can also navigate or read changing state. Only reduce
 * a list of callbacks whose complete body returns a known Boolean. */
export const constantCanMatch = (ctx: Bindings, expression: TS.Expression): boolean | undefined => {
  const { ts } = ctx.program
  const guards = ctx.value(expression)
  if (!ts.isArrayLiteralExpression(guards)) return undefined
  for (const callback of guards.elements) {
    const value = returned(ctx, callback)
    if (value?.kind === ts.SyntaxKind.FalseKeyword) return false
    if (value?.kind !== ts.SyntaxKind.TrueKeyword) return undefined
  }
  return true
}

const moduleRoutes = (ctx: Bindings, decl: TS.ClassDeclaration): TS.Expression | undefined => {
  const { ts } = ctx.program
  for (const decorator of ts.getDecorators(decl) ?? []) {
    const call = decorator.expression
    if (!ts.isCallExpression(call) || !call.arguments[0]) continue
    const api = importBinding(ctx.program, call.expression)
    if (api?.module !== "@angular/core" || api.names.join(".") !== "NgModule") continue
    const config = ctx.value(call.arguments[0])
    if (!ts.isObjectLiteralExpression(config)) continue
    const imported = getObjProp(ts, config, "imports")
    const imports = imported && ctx.value(imported)
    if (!imports || !ts.isArrayLiteralExpression(imports)) continue
    const matches = imports.elements.filter((item) => ts.isCallExpression(item) && ctx.api(item.expression) === "angular.RouterModule.forChild")
    const first = matches[0]
    if (first && ts.isCallExpression(first) && matches.length === 1) return first.arguments[0]
  }
  return undefined
}

/** Resolve () => import("...").then(module => module.TABLE) by binding. */
export const lazyRouteArray = (ctx: Bindings, loader: TS.Expression): TS.Expression | undefined => {
  const { ts } = ctx.program
  const value = returned(ctx, loader)
  if (!value || !ts.isCallExpression(value)) return undefined
  let load = value
  let name = "default"
  const chain = value.expression
  if (ts.isPropertyAccessExpression(chain) && chain.name.text === "then" && ts.isCallExpression(chain.expression)) {
    load = chain.expression
    const selection = value.arguments[0]
    if (!selection) return undefined
    const callback = resolveFunction(ctx.program, selection)
    const param = callback?.parameters[0]
    const result = returned(ctx, selection)
    if (!param || !ts.isIdentifier(param.name) || !result || !ts.isPropertyAccessExpression(result)) return undefined
    if (ctx.program.symbolOf(result.expression)?.valueDeclaration !== param) return undefined
    name = result.name.text
  }
  const spec = load.arguments[0]
  if (load.expression.kind !== ts.SyntaxKind.ImportKeyword || !spec || !ts.isStringLiteralLike(spec)) return undefined
  const sf = ctx.program.resolveSourceFile(ctx.path(load), spec.text)
  const declaration = sf && exported(ctx.program, sf, name)
  if (!declaration) return undefined
  if (ts.isVariableDeclaration(declaration) && ts.isIdentifier(declaration.name)) return declaration.name
  if (ts.isExportAssignment(declaration)) return declaration.expression
  return ts.isClassDeclaration(declaration) ? moduleRoutes(ctx, declaration) : undefined
}
