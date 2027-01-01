import { isTypeOnlyImport } from "../lang/ts/compat"
import type { ProjectSnapshot } from "../kernel/types"
import { isCodeRel, isCssRel, resolveLocalTsImport, type TsModule, type TsSourceFile } from "./ast-utils"

interface ModuleSource {
  readonly fileName: string
  readonly source: string
  readonly sourceFile: TsSourceFile
}

interface Inputs {
  readonly peerModules: readonly ModuleSource[]
  readonly styles?: string
  readonly missingStyles: readonly string[]
}

// A shard owns entry points, not a separate module universe. Resolve dependencies against
// the scanned file set. Never let a source import trigger a read outside that set.
export const resolveDeepInputs = (
  ts: TsModule,
  project: ProjectSnapshot,
  allPaths: readonly string[],
  getAst: (file: string, code: string) => TsSourceFile | Promise<TsSourceFile>
): ((entry: string) => Promise<Inputs>) => {
  const available = new Set(allPaths)
  const modules = new Map<string, ModuleSource>()
  const resolved = new Map<string, Inputs>()
  const imports = new Map<string, readonly string[]>()
  const dependencies = (fileName: string, sourceFile: TsSourceFile): readonly string[] => {
    const hit = imports.get(fileName)
    if (hit) return hit
    const links: string[] = []
    for (const node of sourceFile.statements) {
      if (ts.isImportDeclaration(node) && !isTypeOnlyImport(node.importClause) && ts.isStringLiteralLike(node.moduleSpecifier)) {
        links.push(node.moduleSpecifier.text)
      }
      if (ts.isExportDeclaration(node) && !node.isTypeOnly && node.moduleSpecifier && ts.isStringLiteralLike(node.moduleSpecifier)) {
        links.push(node.moduleSpecifier.text)
      }
    }
    imports.set(fileName, links)
    return links
  }

  return async (entry) => {
    const cached = resolved.get(entry)
    if (cached) return cached
    const seen = new Set<string>()
    const work: { path: string; finish?: ModuleSource }[] = [{ path: entry }]
    const peers: ModuleSource[] = []
    const styles: string[] = []
    const missingStyles: string[] = []
    while (work.length > 0) {
      const { path: fileName, finish } = work.pop()!
      if (finish) {
        peers.push(finish)
        continue
      }
      if (seen.has(fileName)) continue
      seen.add(fileName)
      const source = modules.get(fileName)?.source ?? project.readFile(fileName)
      if (source === undefined) {
        if (isCssRel(fileName)) missingStyles.push(fileName)
        continue
      }
      if (isCssRel(fileName)) {
        styles.push(source)
        continue
      }
      if (!isCodeRel(fileName) || fileName.endsWith(".d.ts")) continue
      const mod = modules.get(fileName) ?? { fileName, source, sourceFile: await getAst(fileName, source) }
      modules.set(fileName, mod)
      if (fileName !== entry) work.push({ path: fileName, finish: mod })
      const links = dependencies(fileName, mod.sourceFile)
      for (let i = links.length - 1; i >= 0; i -= 1) {
        const specifier = links[i]!
        const path = resolveLocalTsImport(fileName, specifier, available)
        if (path !== undefined) work.push({ path })
        else if (isCssRel(specifier)) missingStyles.push(specifier)
      }
    }
    // browserProgram consumes peers in reverse order. DFS postorder executes
    // each dependency before both of its parents, preserving sibling order.
    const result = { peerModules: peers.reverse(), ...(styles.length ? { styles: styles.join("\n") } : {}), missingStyles }
    resolved.set(entry, result)
    return result
  }
}

export const workerSourceResolver = (project: ProjectSnapshot, paths: readonly string[]) => {
  const included = new Set(paths)
  return (entry: string) =>
    (specifier: string, importer = entry): { fileName: string; source: string } | undefined => {
      if (!included.has(importer) || !specifier.startsWith(".")) return undefined
      const fileName = resolveLocalTsImport(importer, specifier, included)
      if (!fileName || !isCodeRel(fileName) || fileName.endsWith(".d.ts")) return undefined
      const source = project.readFile(fileName)
      return source === undefined ? undefined : { fileName, source }
    }
}
