// A failed render can withhold a claim at any component it could mount,
// including children it did not reach. Follow module dependencies from the
// actual host entry, including re-exports and lazy imports. Unknown dynamic
// imports and global scripts require a project-wide limit.
import { forEachChildAsync } from "../../../lang/ts/async"
import type { TsNode, TsSourceFile } from "../../ast-utils"
import { sourceModule } from "../../react/imports"
import type { DataflowProgram } from "../../ts-dataflow"

type Imports = ReadonlySet<TsSourceFile> | undefined
const directory = new WeakMap<DataflowProgram, Map<TsSourceFile, Imports>>()

const edges = async (program: DataflowProgram, file: TsSourceFile): Promise<Imports> => {
  const dependencies = directory.get(program) ?? new Map<TsSourceFile, Imports>()
  directory.set(program, dependencies)
  if (dependencies.has(file)) return dependencies.get(file)
  const { ts } = program
  if (!ts.isExternalModule(file)) return undefined
  const files = new Set<TsSourceFile>()
  let unknown = false
  const visit = async (n: TsNode): Promise<void> => {
    if (unknown || ts.isTypeNode(n)) return
    const load = ts.isCallExpression(n) && (n.expression.kind === ts.SyntaxKind.ImportKeyword || (ts.isIdentifier(n.expression) && n.expression.text === "require"))
    const source = load ? n.arguments[0] : ts.isImportDeclaration(n) || ts.isExportDeclaration(n) ? n.moduleSpecifier : ts.isExternalModuleReference(n) ? n.expression : undefined
    if (source && ts.isStringLiteralLike(source)) {
      const symbol = await program.symbolOf(source)
      const target = sourceModule(program, file.fileName, source.text) ?? symbol?.valueDeclaration?.getSourceFile() ?? symbol?.declarations?.[0]?.getSourceFile()
      if (target && !target.isDeclarationFile) files.add(target)
    } else if (load) unknown = true
    await forEachChildAsync(n, visit)
  }
  await visit(file)
  const result = unknown ? undefined : files
  dependencies.set(file, result)
  return result
}

const scopes = new WeakMap<DataflowProgram, Map<TsSourceFile, Imports>>()
export const entryScope = async (program: DataflowProgram, file: TsSourceFile): Promise<Imports> => {
  const cache = scopes.get(program) ?? new Map<TsSourceFile, Imports>()
  scopes.set(program, cache)
  if (cache.has(file)) return cache.get(file)
  const files = new Set([file])
  for (const next of files) {
    const references = await edges(program, next)
    if (!references) {
      cache.set(file, undefined)
      return
    }
    for (const other of references) files.add(other)
  }
  cache.set(file, files)
  return files
}
