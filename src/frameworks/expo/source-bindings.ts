import { createRequire } from "node:module"
import type TS from "typescript"
import { unwrapExpr } from "../../verify/ast-utils"
import { type DataflowProgram } from "../../verify/ts-dataflow"
import { external, functionNode, type Datum, type FunctionNode } from "./source-values"

let compiler: typeof TS | null | undefined

export const loadSourceCompiler = (): typeof TS | undefined => {
  if (compiler === undefined) {
    try {
      compiler = createRequire(import.meta.url)("typescript") as typeof TS
    } catch {
      compiler = null
    }
  }
  return compiler ?? undefined
}

const moduleSpecifier = (ts: typeof TS, node: TS.Node): string | undefined => {
  let cursor: TS.Node | undefined = node
  while (cursor !== undefined) {
    if (ts.isImportDeclaration(cursor) || ts.isExportDeclaration(cursor)) {
      const spec = cursor.moduleSpecifier
      return spec && ts.isStringLiteral(spec) && !spec.text.startsWith(".") && !spec.text.startsWith("/") ? spec.text : undefined
    }
    cursor = cursor.parent
  }
  return undefined
}

export const importBinding = (program: DataflowProgram, node: TS.Node): Extract<Datum, { kind: "api" }> | undefined => {
  const { ts } = program
  const raw = program.checker.getSymbolAtLocation(node)
  const visited = new Set<TS.Symbol>()
  const visit = (symbol: TS.Symbol | undefined): Extract<Datum, { kind: "api" }> | undefined => {
    if (symbol === undefined || visited.has(symbol)) return undefined
    visited.add(symbol)
    for (const decl of symbol.declarations ?? []) {
      const spec = moduleSpecifier(ts, decl)
      if (spec !== undefined) {
        if (ts.isImportSpecifier(decl) || ts.isExportSpecifier(decl)) return external(spec, (decl.propertyName ?? decl.name).text)
        if (ts.isNamespaceImport(decl)) return external(spec)
        if (ts.isImportClause(decl)) return external(spec, "default")
      }
      if (ts.isImportSpecifier(decl) || ts.isExportSpecifier(decl) || ts.isImportClause(decl)) {
        const declaration = ts.isImportClause(decl) ? decl.parent : decl.parent.parent.parent
        if ((ts.isImportDeclaration(declaration) || ts.isExportDeclaration(declaration)) && declaration.moduleSpecifier !== undefined) {
          const parent = program.checker.getSymbolAtLocation(declaration.moduleSpecifier)
          const original = ts.isImportClause(decl) ? "default" : (decl.propertyName ?? decl.name).text
          if (parent !== undefined) {
            const found = visit(program.checker.getExportsOfModule(parent).find((item) => item.name === original))
            if (found !== undefined) return found
          }
        }
      }
    }
    if ((symbol.flags & ts.SymbolFlags.Alias) === 0) return undefined
    return visit(program.checker.getAliasedSymbol(symbol))
  }
  return visit(raw)
}

export const sourceImports = (ts: typeof TS, sf: TS.SourceFile): ReadonlySet<string> =>
  new Set(
    sf.statements.flatMap((decl) => {
      if (!ts.isImportDeclaration(decl) && !ts.isExportDeclaration(decl)) return []
      return decl.moduleSpecifier && ts.isStringLiteral(decl.moduleSpecifier) ? [decl.moduleSpecifier.text] : []
    })
  )

export const exported = (program: DataflowProgram, file: TS.SourceFile, name: string): TS.Declaration | undefined => {
  const sym = program.checker.getSymbolAtLocation(file)
  if (sym === undefined) return undefined
  let candidate = program.checker.getExportsOfModule(sym).find((value) => value.name === name)
  if (candidate !== undefined && (candidate.flags & program.ts.SymbolFlags.Alias) !== 0) candidate = program.checker.getAliasedSymbol(candidate)
  return candidate?.valueDeclaration ?? candidate?.declarations?.[0]
}

export const declarationValue = (program: DataflowProgram, decl: TS.Declaration | undefined): TS.Expression | FunctionNode | undefined => {
  if (decl === undefined) return undefined
  const { ts } = program
  if (functionNode(ts, decl)) return decl
  if (ts.isVariableDeclaration(decl)) return decl.initializer
  if (ts.isExportAssignment(decl)) return decl.expression
  return undefined
}

export const resolveFunction = (program: DataflowProgram, expression: TS.Expression | FunctionNode | undefined, seen = new Set<TS.Node>()): FunctionNode | undefined => {
  if (expression === undefined || seen.has(expression)) return undefined
  seen.add(expression)
  const { ts } = program
  if (functionNode(ts, expression)) return expression
  const u = unwrapExpr(ts, expression)
  if (functionNode(ts, u)) return u
  const sym = program.symbolOf(u)
  return resolveFunction(program, declarationValue(program, sym?.valueDeclaration ?? sym?.declarations?.[0]), seen)
}

export const staticProperty = (ts: typeof TS, key: TS.PropertyName): string | undefined => {
  if (ts.isIdentifier(key) || ts.isStringLiteralLike(key) || ts.isNumericLiteral(key)) return key.text
  if (!ts.isComputedPropertyName(key)) return undefined
  const e = unwrapExpr(ts, key.expression)
  return ts.isStringLiteralLike(e) || ts.isNumericLiteral(e) ? e.text : undefined
}
