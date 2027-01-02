import { forEachChildAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import { getScriptKind, type TsSourceFile } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import { requiredFiles } from "./float-commonjs"
import type { ImportDeclaration, Symbol as TsSymbol } from "../../lang/ts"

// The checker retains declarations needed for structural typing. The
// module loader must follow only imports that survive TypeScript emission.
// A plain import used as a parameter type can otherwise run an initializer
// or publish a class that is absent from the JavaScript program.
const typeImports = async (prog: DataflowProgram, sf: TsSourceFile): Promise<ReadonlySet<ImportDeclaration>> => {
  const { ts, checker } = prog
  const erased = new Set<ImportDeclaration>()
  const options = prog.program.getCompilerOptions()
  if (sf.isDeclarationFile || getScriptKind(ts, sf.fileName) !== ts.ScriptKind.TS || options.verbatimModuleSyntax || options.emitDecoratorMetadata) return erased
  const imports = new Map<TsSymbol, ImportDeclaration>()
  const names = new Set<string>()
  for (const node of sf.statements) {
    if (!ts.isImportDeclaration(node) || !node.importClause || isTypeOnlyImport(node.importClause)) continue
    const { name, namedBindings } = node.importClause
    const ids = name ? [name] : []
    if (namedBindings) {
      if (ts.isNamespaceImport(namedBindings)) ids.push(namedBindings.name)
      else for (const item of namedBindings.elements) if (!item.isTypeOnly) ids.push(item.name)
    }
    if (!ids.length) continue
    erased.add(node)
    for (const id of ids) {
      names.add(id.text)
      const symbol = await checker.getSymbolAtLocation(id)
      if (symbol && symbol.flags & ts.SymbolFlags.Alias) imports.set(symbol, node)
      else erased.delete(node)
    }
  }
  if (!erased.size) return erased
  const types = new Set<TsSymbol>()
  const visit = async (node: import("../../lang/ts").Node, inType = false): Promise<void> => {
    if (!erased.size || ts.isImportDeclaration(node)) return
    if (ts.isIdentifier(node) && names.has(node.text)) {
      const symbol = ts.isShorthandPropertyAssignment(node.parent)
        ? await checker.getShorthandAssignmentValueSymbol(node.parent)
        : ts.isExportSpecifier(node.parent)
          ? await checker.getExportSpecifierLocalTargetSymbol(node.parent)
          : await checker.getSymbolAtLocation(node)
      const dep = symbol && imports.get(symbol)
      if (dep && symbol) {
        if (inType) types.add(symbol)
        else erased.delete(dep)
      }
    }
    const type = inType || (ts.isTypeNode(node) && (!ts.isExpressionWithTypeArguments(node) || ts.isPartOfTypeNode(node)))
    await forEachChildAsync(node, async (child) => await visit(child, type))
  }
  await visit(sf)
  // Retain unresolved and unused clauses as well as side-effect imports.
  for (const [sym, stmt] of imports) if (!types.has(sym)) erased.delete(stmt)
  return erased
}

/** A source file is an entry point to its own dependency graph. Unrelated
 * scripts neither supply branch conditions nor prevent module execution. */
export const entryGraphs = (prog: DataflowProgram, files: readonly TsSourceFile[]) => {
  const { ts } = prog
  const known = new Set(files)
  const edges = new Map<TsSourceFile, TsSourceFile[]>()
  const dependencies = async (sf: TsSourceFile) => {
    const cached = edges.get(sf)
    if (cached) return cached
    const imports = requiredFiles(prog, sf).filter((dependency) => known.has(dependency))
    const erased = await typeImports(prog, sf)
    for (const stmt of sf.statements) {
      if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) continue
      if (ts.isImportDeclaration(stmt) ? isTypeOnlyImport(stmt.importClause) || erased.has(stmt) : stmt.isTypeOnly) continue
      if (!stmt.moduleSpecifier) continue
      const sym = await prog.symbolOf(stmt.moduleSpecifier)
      const dependency = (sym?.valueDeclaration ?? sym?.declarations?.[0])?.getSourceFile()
      if (dependency && known.has(dependency)) imports.push(dependency)
    }
    edges.set(sf, imports)
    return imports
  }
  return async (entry: TsSourceFile): Promise<TsSourceFile[]> => {
    const linked: TsSourceFile[] = []
    const visited = new Set<TsSourceFile>()
    const visit = async (file: TsSourceFile): Promise<void> => {
      if (visited.has(file)) return
      visited.add(file)
      for (const dep of await dependencies(file)) await visit(dep)
      linked.push(file)
    }
    await visit(entry)
    return linked
  }
}
