import type { Expression, FunctionLikeDeclaration, Identifier, Node, ObjectLiteralExpression, SourceFile, VariableDeclaration } from "typescript"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"

const isUiModule = (name: string): boolean => name === "effect/ui" || name.startsWith("effect/ui/") || name === "@ontoapp/effect/ui"
export const isEffectModule = (name: string): boolean => name === "effect" || name.startsWith("effect/") || name.startsWith("@effect/") || isUiModule(name)

export interface EffectBindings {
  readonly program: DataflowProgram
  readonly hasImport: (file: SourceFile) => boolean
  readonly path: (expression: Expression | undefined) => string | undefined
  readonly identity: (node: Node) => string | undefined
  readonly bindingIdentity: (expression: Expression) => string | undefined
  readonly constValue: (expression: Expression) => Expression
  readonly declaredBeforeUse: (node: Identifier) => boolean
  readonly functionOf: (expression: Expression) => FunctionLikeDeclaration | undefined
  readonly tag: (expression: Expression | undefined) => string | undefined
  readonly props: (expression: Expression | undefined) => ReadonlyMap<string, Expression | FunctionLikeDeclaration> | undefined
  readonly key: (expression: Expression | undefined) => string | undefined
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
  const declaration = (node: Node): Node | undefined => {
    const sym = program.symbolOf(node)
    return sym?.valueDeclaration ?? sym?.declarations?.[0]
  }
  const constInitializer = (d: Node | undefined): Expression | undefined =>
    d !== undefined && ts.isVariableDeclaration(d) && ts.isVariableDeclarationList(d.parent) && (d.parent.flags & ts.NodeFlags.Const) !== 0 ? d.initializer : undefined
  const declaredBeforeUse = (node: Identifier): boolean => {
    const d = declaration(node)
    return d === undefined || d.getSourceFile() !== node.getSourceFile() || !ts.isVariableDeclaration(d) || d.end <= node.pos
  }
  const pathOf = (expression: Expression | undefined, seen: Set<Node>): string | undefined => {
    if (expression === undefined) return undefined
    const expr = unwrapExpr(ts, expression)
    if (seen.has(expr)) return undefined
    seen.add(expr)
    if (ts.isIdentifier(expr)) {
      const d = declaration(expr)
      if (d === undefined || !declaredBeforeUse(expr)) return undefined
      if (ts.isImportSpecifier(d) && !d.isTypeOnly && !d.parent.parent.isTypeOnly) {
        const module = moduleName(d)
        return module !== undefined ? baseOfImport(module, (d.propertyName ?? d.name).text) : undefined
      }
      if (ts.isNamespaceImport(d) || (ts.isImportClause(d) && !d.isTypeOnly)) {
        if (ts.isNamespaceImport(d) && d.parent.isTypeOnly) return undefined
        const module = moduleName(d)
        return module !== undefined ? baseOfImport(module) : undefined
      }
      if (ts.isBindingElement(d) && ts.isIdentifier(d.name) && !d.dotDotDotToken && d.initializer === undefined && ts.isVariableDeclaration(d.parent.parent)) {
        const n = d.propertyName ?? d.name
        const key = ts.isIdentifier(n) || ts.isStringLiteral(n) ? n.text : undefined
        const base = pathOf(constInitializer(d.parent.parent), seen)
        return member(base, key)
      }
      return pathOf(constInitializer(d), seen)
    }
    if (ts.isPropertyAccessExpression(expr) && expr.questionDotToken === undefined) {
      return member(pathOf(expr.expression, seen), expr.name.text)
    }
    if (ts.isElementAccessExpression(expr) && expr.questionDotToken === undefined && ts.isStringLiteral(expr.argumentExpression)) {
      return member(pathOf(expr.expression, seen), expr.argumentExpression.text)
    }
    return undefined
  }
  const member = (base: string | undefined, key: string | undefined): string | undefined => {
    if (base === undefined || key === undefined) return undefined
    if (base === "effect::") return key
    if (base === "effect-ui::") return `UI.${key}`
    return `${base}.${key}`
  }
  const path = (expr: Expression | undefined): string | undefined => pathOf(expr, new Set())
  const constValue = (expression: Expression): Expression => {
    const seen = new Set<Expression>()
    let expr = unwrapExpr(ts, expression)
    while (ts.isIdentifier(expr) && declaredBeforeUse(expr) && !seen.has(expr)) {
      seen.add(expr)
      const next = constInitializer(declaration(expr))
      if (next === undefined) break
      expr = unwrapExpr(ts, next)
    }
    return expr
  }
  const bindingIdentity = (expression: Expression): string | undefined => {
    const seen = new Set<Expression>()
    let expr = unwrapExpr(ts, expression)
    while (ts.isIdentifier(expr) && declaredBeforeUse(expr) && !seen.has(expr)) {
      seen.add(expr)
      const next = constInitializer(declaration(expr))
      const value = next === undefined ? undefined : unwrapExpr(ts, next)
      if (value === undefined || !ts.isIdentifier(value)) return program.symbolId(expr)
      expr = value
    }
    return undefined
  }
  const key = (expression: Expression | undefined): string | undefined => {
    if (expression === undefined) return undefined
    const v = constValue(expression)
    return ts.isStringLiteralLike(v) ? v.text : undefined
  }
  const ctorKey = (expr: Expression): string | undefined => {
    const call = unwrapExpr(ts, expr)
    if (!ts.isCallExpression(call)) return undefined
    const inner = unwrapExpr(ts, call.expression)
    const p = ts.isCallExpression(inner) ? path(inner.expression) : path(inner)
    if (p !== "Context.Tag" && p !== "Context.GenericTag" && p !== "Context.Service") return undefined
    return key(call.arguments[0])
  }
  const tag = (expr: Expression | undefined): string | undefined => {
    if (expr === undefined) return undefined
    const v = constValue(expr)
    if (ts.isCallExpression(v)) return ctorKey(v)
    if (!ts.isIdentifier(v) && !ts.isPropertyAccessExpression(v)) return undefined
    const d = declaration(v)
    if (d !== undefined && (ts.isClassDeclaration(d) || ts.isClassExpression(d))) {
      for (const h of d.heritageClauses ?? []) {
        if (h.token !== ts.SyntaxKind.ExtendsKeyword) continue
        for (const t of h.types) {
          const k = ctorKey(t.expression)
          if (k !== undefined) return k
        }
      }
    }
    return undefined
  }
  const functionOf = (expression: Expression): FunctionLikeDeclaration | undefined => {
    const v = constValue(expression)
    if (ts.isFunctionExpression(v) || ts.isArrowFunction(v)) return v
    const d = declaration(v)
    return d !== undefined && ts.isFunctionDeclaration(d) && d.body !== undefined ? d : undefined
  }
  const props = (expression: Expression | undefined): ReadonlyMap<string, Expression | FunctionLikeDeclaration> | undefined => {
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
        const value = checker.getShorthandAssignmentValueSymbol(p)
        const d = value?.valueDeclaration
        const v = constInitializer(d as VariableDeclaration | undefined)
        if (v === undefined) return undefined
        entries.set(k, v)
      } else if (ts.isMethodDeclaration(p)) entries.set(k, p)
    }
    return entries
  }
  const hasImport = (file: SourceFile): boolean =>
    file.statements.some((s) => ts.isImportDeclaration(s) && !s.importClause?.isTypeOnly && ts.isStringLiteral(s.moduleSpecifier) && isEffectModule(s.moduleSpecifier.text))
  return { program, hasImport, path, identity: program.symbolId, bindingIdentity, constValue, declaredBeforeUse, functionOf, tag, props, key }
}

export const expressionProp = (bindings: EffectBindings, props: ReadonlyMap<string, Expression | FunctionLikeDeclaration> | undefined, key: string): Expression | undefined => {
  const v = props?.get(key)
  return v !== undefined && !bindings.program.ts.isMethodDeclaration(v) ? (v as Expression) : undefined
}
