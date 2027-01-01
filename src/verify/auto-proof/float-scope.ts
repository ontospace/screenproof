import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { TsSourceFile } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import { requiredFiles } from "./float-commonjs"

/** A source file is an entry point to its own dependency graph. Unrelated
 * scripts neither supply branch conditions nor prevent module execution. */
export const entryGraphs = async (prog: DataflowProgram, files: readonly TsSourceFile[]) => {
  const { ts } = prog
  const known = new Set(files)
  const edges = new Map<TsSourceFile, TsSourceFile[]>()
  for (const sf of files) {
    const imports = requiredFiles(prog, sf).filter((dependency) => known.has(dependency))
    for (const stmt of sf.statements) {
      if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) continue
      if (ts.isImportDeclaration(stmt) ? isTypeOnlyImport(stmt.importClause) : stmt.isTypeOnly) continue
      if (!stmt.moduleSpecifier) continue
      const sym = await prog.symbolOf(stmt.moduleSpecifier)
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
