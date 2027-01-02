import { isTypeOnlyImport } from "../lang/ts/compat"
import type * as ts from "../lang/ts"
import { resolveLocalTsImport, unwrapExpr } from "../verify/ast-utils"
import type { DataflowProgram } from "../verify/ts-dataflow/index"

/** Match an imported value, independently of its spelling at the call site. */
export interface ImportBinding {
  readonly from: string
  readonly name: string
}

export const constant = async (p: DataflowProgram, node: ts.Node): Promise<ts.Expression | undefined> => {
  const decl = (await p.checker.getSymbolAtLocation(node))?.valueDeclaration
  if (!decl || !p.ts.isVariableDeclaration(decl) || !p.ts.isVariableDeclarationList(decl.parent) || !(decl.parent.flags & p.ts.NodeFlags.Const)) return undefined
  return decl.initializer
}

const pathOf = (sf: ts.SourceFile): string => sf.fileName.replace(/^\//, "")

/** Follow module and const bindings. Never identify a value by the last
 * identifier in a member chain, or by the text of its containing file. */
export const createBindingResolver = (p: DataflowProgram) => {
  const { ts, checker } = p
  const paths = new Set(p.program.getSourceFiles().map(pathOf))
  const cache = new WeakMap<ts.Expression, ImportBinding | null>()
  const viaImport = async (sf: ts.SourceFile, from: string, name: string, depth: number): Promise<ImportBinding | undefined> => {
    if (depth > 48) return undefined
    const rel = resolveLocalTsImport(pathOf(sf), from, paths)
    if (!rel || name === "*") return { from, name }
    const target = p.getSourceFile(rel)
    if (!target) return undefined
    for (const s of target.statements) {
      if (!ts.isExportDeclaration(s) || s.isTypeOnly || !s.exportClause || !ts.isNamedExports(s.exportClause)) continue
      const item = s.exportClause.elements.find((e) => !e.isTypeOnly && e.name.text === name)
      if (!item) continue
      if (s.moduleSpecifier && ts.isStringLiteral(s.moduleSpecifier)) return await viaImport(target, s.moduleSpecifier.text, (item.propertyName ?? item.name).text, depth + 1)
      const sym = await checker.getExportSpecifierLocalTargetSymbol(item)
      return await symbolBinding(sym, depth + 1)
    }
    return { from, name }
  }
  const symbolBinding = async (symbol: ts.Symbol | undefined, depth: number): Promise<ImportBinding | undefined> => {
    if (depth > 48 || !symbol || symbol.declarations?.length !== 1) return undefined
    const d = symbol.declarations[0]!
    if (ts.isImportSpecifier(d) || ts.isNamespaceImport(d) || ts.isImportClause(d)) {
      const clause = ts.isImportSpecifier(d) ? d.parent.parent : ts.isNamespaceImport(d) ? d.parent : d
      if (isTypeOnlyImport(clause) || (ts.isImportSpecifier(d) && d.isTypeOnly) || !ts.isImportDeclaration(clause.parent)) return undefined
      const m = clause.parent.moduleSpecifier
      const name = ts.isImportSpecifier(d) ? (d.propertyName ?? d.name).text : ts.isNamespaceImport(d) ? "*" : "default"
      if (ts.isStringLiteral(m)) return await viaImport(d.getSourceFile(), m.text, name, depth + 1)
    }
    if (ts.isVariableDeclaration(d) && ts.isVariableDeclarationList(d.parent) && d.parent.flags & ts.NodeFlags.Const && d.initializer)
      return await resolve(d.initializer, depth + 1)
    if (ts.isBindingElement(d) && ts.isObjectBindingPattern(d.parent) && !d.dotDotDotToken && !d.initializer) {
      const v = d.parent.parent
      const key = d.propertyName ?? d.name!
      if (
        ts.isVariableDeclaration(v) &&
        ts.isVariableDeclarationList(v.parent) &&
        v.parent.flags & ts.NodeFlags.Const &&
        v.initializer &&
        (ts.isIdentifier(key) || ts.isStringLiteral(key))
      ) {
        const base = await resolve(v.initializer, depth + 1)
        if (base?.name === "*") return await viaImport(v.getSourceFile(), base.from, key.text, depth + 1)
      }
    }
    return undefined
  }
  const resolve = async (raw: ts.Expression, depth = 0): Promise<ImportBinding | undefined> => {
    if (depth > 48) return undefined
    const e = unwrapExpr(ts, raw)
    if (cache.has(e)) return cache.get(e) ?? undefined
    cache.set(e, null) // break circular aliases
    let value: ImportBinding | undefined
    if (ts.isIdentifier(e)) value = await symbolBinding(await checker.getSymbolAtLocation(e), depth + 1)
    if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
      const base = await resolve(e.expression, depth + 1)
      const field = ts.isPropertyAccessExpression(e) ? e.name.text : ts.isStringLiteralLike(e.argumentExpression) ? e.argumentExpression.text : undefined
      if (field && base?.name === "*") value = await viaImport(e.getSourceFile(), base.from, field, depth + 1)
    }
    cache.set(e, value ?? null)
    return value
  }
  return async (expression: ts.Expression): Promise<ImportBinding | undefined> => await resolve(expression)
}
