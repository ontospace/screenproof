import { heritageExpression } from "../../lang/ts"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { Expression, FunctionLikeDeclaration, Identifier, Node, ObjectLiteralExpression, SourceFile, VariableDeclaration } from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"

const isUiModule = (name: string): boolean => name === "effect/ui" || name.startsWith("effect/ui/") || name === "@ontoapp/effect/ui"
export const isEffectModule = (name: string): boolean => name === "effect" || name.startsWith("effect/") || name.startsWith("@effect/") || isUiModule(name)

export interface EffectBindings {
  readonly program: DataflowProgram
  readonly hasImport: (file: SourceFile) => boolean
  readonly path: (expression: Expression | undefined) => Promise<string | undefined>
  readonly identity: (node: Node) => Promise<string | undefined>
  readonly bindingIdentity: (expression: Expression) => Promise<string | undefined>
  readonly constValue: (expression: Expression) => Promise<Expression>
  readonly declaredBeforeUse: (node: Identifier) => Promise<boolean>
  readonly functionOf: (expression: Expression) => Promise<FunctionLikeDeclaration | undefined>
  readonly tag: (expression: Expression | undefined) => Promise<string | undefined>
  readonly props: (expression: Expression | undefined) => Promise<ReadonlyMap<string, Expression | FunctionLikeDeclaration> | undefined>
  readonly key: (expression: Expression | undefined) => Promise<string | undefined>
}

export const createEffectBindings = (program: DataflowProgram): EffectBindings => {
  const { ts, checker } = program
  const moduleName = (node: Node): string | undefined => {
    for (let cur: Node | undefined = node; cur !== undefined; cur = cur.parent) {
      if (ts.isImportDeclaration(cur)) return ts.isStringLiteral(cur.moduleSpecifier) ? cur.moduleSpecifier.text : undefined
    }
    return undefined
  }
  const baseOfImport = (module: string, name?: string): string | undefined => {
    if (!isEffectModule(module)) return undefined
    if (module === "effect") return name ?? "effect::"
    if (module === "effect/ui" || module === "@ontoapp/effect/ui") return name !== undefined ? `UI.${name}` : "effect-ui::"
    const submodule = module.slice(module.lastIndexOf("/") + 1)
    const canonical = isUiModule(module) ? `UI.${submodule}` : module.startsWith("effect/") ? submodule : `${module}::`
    return name === undefined || name === "default" ? canonical : `${canonical}.${name}`
  }
  const declaration = async (node: Node): Promise<Node | undefined> => {
    const sym = await program.symbolOf(node)
    return sym?.valueDeclaration ?? sym?.declarations?.[0]
  }
  const constInitializer = (d: Node | undefined): Expression | undefined =>
    d !== undefined && ts.isVariableDeclaration(d) && ts.isVariableDeclarationList(d.parent) && (d.parent.flags & ts.NodeFlags.Const) !== 0 ? d.initializer : undefined
  const declaredBeforeUse = async (node: Identifier): Promise<boolean> => {
    const d = await declaration(node)
    return d === undefined || d.getSourceFile() !== node.getSourceFile() || !ts.isVariableDeclaration(d) || d.end <= node.pos
  }
  const importPathOf = (d: Node | undefined): string | undefined => {
    if (d === undefined) return undefined
    if (ts.isImportSpecifier(d) && !d.isTypeOnly && !isTypeOnlyImport(d.parent.parent)) {
      const module = moduleName(d)
      return module !== undefined ? baseOfImport(module, (d.propertyName ?? d.name).text) : undefined
    }
    if (ts.isNamespaceImport(d) || (ts.isImportClause(d) && !isTypeOnlyImport(d))) {
      if (ts.isNamespaceImport(d) && isTypeOnlyImport(d.parent)) return undefined
      const module = moduleName(d)
      return module !== undefined ? baseOfImport(module) : undefined
    }
    return undefined
  }
  const pathOf = async (expression: Expression | undefined, seen: Set<Node>): Promise<string | undefined> => {
    if (expression === undefined) return undefined
    const expr = unwrapExpr(ts, expression)
    if (seen.has(expr)) return undefined
    seen.add(expr)
    if (ts.isIdentifier(expr)) {
      if (!(await declaredBeforeUse(expr))) return undefined
      // Inspect the unaliased local symbol before `program.symbolOf` follows
      // workspace imports into `packages/effect/src/Effect.ts` (SourceFile).
      const localSym = await checker.getSymbolAtLocation(expr)
      const localDecl = localSym?.valueDeclaration ?? localSym?.declarations?.[0]
      const localPath = importPathOf(localDecl)
      if (localPath !== undefined) return localPath
      if (localDecl !== undefined && (ts.isImportSpecifier(localDecl) || ts.isNamespaceImport(localDecl) || ts.isImportClause(localDecl))) {
        const mod = moduleName(localDecl)
        if (mod !== undefined && isEffectModule(mod)) return undefined
      }
      const d = await declaration(expr)
      if (d === undefined) return undefined
      const resolvedPath = importPathOf(d)
      if (resolvedPath !== undefined) return resolvedPath
      if (ts.isBindingElement(d) && ts.isIdentifier(d.name!) && !d.dotDotDotToken && d.initializer === undefined && ts.isVariableDeclaration(d.parent.parent)) {
        const n = d.propertyName ?? d.name!
        const key = ts.isIdentifier(n) || ts.isStringLiteral(n) ? n.text : undefined
        const base = await pathOf(constInitializer(d.parent.parent), seen)
        return member(base, key)
      }
      return await pathOf(constInitializer(d), seen)
    }
    if (ts.isPropertyAccessExpression(expr) && expr.questionDotToken === undefined) {
      return member(await pathOf(expr.expression, seen), expr.name.text)
    }
    if (ts.isElementAccessExpression(expr) && expr.questionDotToken === undefined && ts.isStringLiteral(expr.argumentExpression)) {
      return member(await pathOf(expr.expression, seen), expr.argumentExpression.text)
    }
    return undefined
  }
  const member = (base: string | undefined, key: string | undefined): string | undefined => {
    if (base === undefined || key === undefined) return undefined
    if (base === "effect::") return key
    if (base === "effect-ui::") return `UI.${key}`
    return `${base}.${key}`
  }
  const path = async (expr: Expression | undefined): Promise<string | undefined> => await pathOf(expr, new Set())
  const constValue = async (expression: Expression): Promise<Expression> => {
    const seen = new Set<Expression>()
    let expr = unwrapExpr(ts, expression)
    while (ts.isIdentifier(expr) && (await declaredBeforeUse(expr)) && !seen.has(expr)) {
      seen.add(expr)
      const next = constInitializer(await declaration(expr))
      if (next === undefined) break
      expr = unwrapExpr(ts, next)
    }
    return expr
  }
  const bindingIdentity = async (expression: Expression): Promise<string | undefined> => {
    const seen = new Set<Expression>()
    let expr = unwrapExpr(ts, expression)
    while (ts.isIdentifier(expr) && (await declaredBeforeUse(expr)) && !seen.has(expr)) {
      seen.add(expr)
      const next = constInitializer(await declaration(expr))
      const value = next === undefined ? undefined : unwrapExpr(ts, next)
      if (value === undefined || !ts.isIdentifier(value)) return await program.symbolId(expr)
      expr = value
    }
    return undefined
  }
  const key = async (expression: Expression | undefined): Promise<string | undefined> => {
    if (expression === undefined) return undefined
    const v = await constValue(expression)
    return ts.isStringLiteralLike(v) ? v.text : undefined
  }
  const ctorKey = async (expr: Expression): Promise<string | undefined> => {
    const call = unwrapExpr(ts, expr)
    if (!ts.isCallExpression(call)) return undefined
    const inner = unwrapExpr(ts, call.expression)
    const p = ts.isCallExpression(inner) ? await path(inner.expression) : await path(inner)
    if (p !== "Context.Tag" && p !== "Context.GenericTag" && p !== "Context.Service") return undefined
    return await key(call.arguments[0])
  }
  const tag = async (expr: Expression | undefined): Promise<string | undefined> => {
    if (expr === undefined) return undefined
    const v = await constValue(expr)
    if (ts.isCallExpression(v)) return await ctorKey(v)
    if (!ts.isIdentifier(v) && !ts.isPropertyAccessExpression(v)) return undefined
    const d = await declaration(v)
    if (d !== undefined && (ts.isClassDeclaration(d) || ts.isClassExpression(d))) {
      for (const h of d.heritageClauses ?? []) {
        if (h.token !== ts.SyntaxKind.ExtendsKeyword) continue
        for (const t of h.types) {
          const k = await ctorKey(heritageExpression(t) as Expression)
          if (k !== undefined) return k
        }
      }
    }
    return undefined
  }
  const functionOf = async (expression: Expression): Promise<FunctionLikeDeclaration | undefined> => {
    const v = await constValue(expression)
    if (ts.isFunctionExpression(v) || ts.isArrowFunction(v)) return v
    const d = await declaration(v)
    return d !== undefined && ts.isFunctionDeclaration(d) && d.body !== undefined ? d : undefined
  }
  const props = async (expression: Expression | undefined): Promise<ReadonlyMap<string, Expression | FunctionLikeDeclaration> | undefined> => {
    if (expression === undefined) return undefined
    const obj = unwrapExpr(ts, expression)
    if (!ts.isObjectLiteralExpression(obj)) return undefined
    const entries = new Map<string, Expression | FunctionLikeDeclaration>()
    for (const p of (obj as ObjectLiteralExpression).properties) {
      if (ts.isSpreadAssignment(p) || ts.isGetAccessorDeclaration(p) || ts.isSetAccessorDeclaration(p)) return undefined
      const n = p.name
      const k = ts.isIdentifier(n) || ts.isStringLiteral(n) || ts.isNumericLiteral(n) ? n.text : undefined
      if (k === undefined || k === "__proto__") return undefined
      if (ts.isPropertyAssignment(p)) entries.set(k, p.initializer)
      else if (ts.isShorthandPropertyAssignment(p)) {
        const value = await checker.getShorthandAssignmentValueSymbol(p)
        const d = value?.valueDeclaration
        const v = constInitializer(d as VariableDeclaration | undefined)
        if (v === undefined) return undefined
        entries.set(k, v)
      } else if (ts.isMethodDeclaration(p)) entries.set(k, p)
    }
    return entries
  }
  const hasImport = (file: SourceFile): boolean =>
    file.statements.some((s) => ts.isImportDeclaration(s) && !isTypeOnlyImport(s.importClause) && ts.isStringLiteral(s.moduleSpecifier) && isEffectModule(s.moduleSpecifier.text))
  return { program, hasImport, path, identity: program.symbolId, bindingIdentity, constValue, declaredBeforeUse, functionOf, tag, props, key }
}

export const expressionProp = (bindings: EffectBindings, props: ReadonlyMap<string, Expression | FunctionLikeDeclaration> | undefined, key: string): Expression | undefined => {
  const v = props?.get(key)
  return v !== undefined && !bindings.program.ts.isMethodDeclaration(v) ? (v as Expression) : undefined
}
