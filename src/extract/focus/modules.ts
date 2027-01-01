import type { Node, SourceFile } from "typescript"
import { bind } from "./bindings"
import { executeStatements } from "./execute"
import { Environment, FocusUnsupported, type Runtime } from "./runtime"

/** Initialize the concrete local module instance before the first React mount. */
export const initializeFocusModules = (rt: Runtime, source: SourceFile, entry: Node): void => {
  const { ts, checker } = rt.program
  const active = new Set<SourceFile>()
  const initialized = new Set<SourceFile>()
  const visit = (file: SourceFile): void => {
    if (initialized.has(file)) return
    if (active.has(file)) throw new FocusUnsupported(file, "Local module initialization is cyclic on this focus path.")
    active.add(file)
    const linked = file.statements.flatMap((stmt) => {
      if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) return []
      if (ts.isImportDeclaration(stmt)) {
        const clause = stmt.importClause
        const bindings = clause?.namedBindings
        if (
          clause?.isTypeOnly ||
          (clause && !clause.name && bindings && ts.isNamedImports(bindings) && bindings.elements.length > 0 && bindings.elements.every((entry) => entry.isTypeOnly))
        )
          return []
      } else if (stmt.isTypeOnly) return []
      const path = stmt.moduleSpecifier
      if (!path || !ts.isStringLiteral(path)) return []
      const module = checker.getSymbolAtLocation(path)?.declarations?.find(ts.isSourceFile)
      if (!module && ts.isImportDeclaration(stmt) && !stmt.importClause && !/\.(?:css|scss|sass|less)$/.test(path.text)) {
        throw new FocusUnsupported(stmt, "A side-effect-only import may register unmodeled focus behavior.")
      }
      return module ? [module] : []
    })
    for (const module of linked) visit(module)
    const env = new Environment()
    for (const stmt of file.statements) {
      if (stmt === entry && ts.isExpressionStatement(stmt)) continue
      if (ts.isImportDeclaration(stmt) || ts.isExportDeclaration(stmt) || ts.isExportAssignment(stmt)) continue
      if (ts.isVariableStatement(stmt)) {
        for (const declaration of stmt.declarationList.declarations) {
          if (!declaration.initializer) bind(rt, declaration.name, undefined, env)
          else bind(rt, declaration.name, rt.evaluate(declaration.initializer, env), env)
          for (const [symbol, value] of env.values) rt.globals.set(symbol, value)
          env.values.clear()
        }
        continue
      }
      if (executeStatements(rt, [stmt], env)) throw new FocusUnsupported(stmt, "Unexpected module exit during dialog initialization.")
    }
    active.delete(file)
    initialized.add(file)
  }
  visit(source)
}
