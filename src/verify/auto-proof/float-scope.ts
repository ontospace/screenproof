import type { TsSourceFile } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"

/** A source file is an entry point to its own dependency graph. Unrelated
 * scripts neither supply branch conditions nor prevent module execution. */
export const entryGraphs = (prog: DataflowProgram, files: readonly TsSourceFile[]) => {
  const { ts } = prog
  const known = new Set(files)
  const edges = new Map<TsSourceFile, TsSourceFile[]>()
  for (const sf of files) {
    const imports: TsSourceFile[] = []
    for (const stmt of sf.statements) {
      if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) continue
      if (ts.isImportDeclaration(stmt) ? stmt.importClause?.isTypeOnly : stmt.isTypeOnly) continue
      if (!stmt.moduleSpecifier) continue
      const sym = prog.symbolOf(stmt.moduleSpecifier)
      const dependency = (sym?.valueDeclaration ?? sym?.declarations?.[0])?.getSourceFile()
      if (dependency && known.has(dependency)) imports.push(dependency)
    }
    edges.set(sf, imports)
  }
  return (entry: TsSourceFile): TsSourceFile[] => {
    const linked: TsSourceFile[] = []
    const visited = new Set<TsSourceFile>()
    const visit = (file: TsSourceFile): void => {
      if (visited.has(file)) return
      visited.add(file)
      for (const dep of edges.get(file) ?? []) visit(dep)
      linked.push(file)
    }
    visit(entry)
    return linked
  }
}
