import { getCachedAst, resolveLocalTsImport, type SharedAstCache, type TsModule, type TsSourceFile } from "./ast-utils"
import type { DataflowFile } from "./ts-dataflow/index"
import { normRelPath, importSpecifiersIn } from "./auth-guard-analysis"

type ProjectFileWithAst = DataflowFile & { readonly sourceFile?: TsSourceFile }

/** Transitively resolve imported local files via resolved `file.imports` edges, falling back to relative resolution (bounded BFS). */
export const collectImportedProjectFiles = async (
  ts: TsModule,
  entryPath: string,
  entryCode: string,
  projectFiles: readonly ProjectFileWithAst[] | undefined,
  maxHops = 4,
  astCache?: SharedAstCache
): Promise<readonly ProjectFileWithAst[]> => {
  const entryNorm = normRelPath(entryPath)
  if (!projectFiles || projectFiles.length === 0) return [{ path: entryPath, code: entryCode }]
  const byRel = new Map<string, ProjectFileWithAst>(projectFiles.map((f) => [normRelPath(f.path), f]))
  const existingEntry = byRel.get(entryNorm)
  const entryFile: ProjectFileWithAst = {
    path: entryPath,
    code: entryCode,
    ...(existingEntry?.imports !== undefined ? { imports: existingEntry.imports } : {}),
    ...(existingEntry?.sourceFile?.text === entryCode ? { sourceFile: existingEntry.sourceFile } : {}),
  }
  byRel.set(entryNorm, entryFile)
  const relSet = new Set(byRel.keys())
  const visited = new Set<string>([entryNorm])
  const out: ProjectFileWithAst[] = [entryFile]
  const queue: { readonly rel: string; readonly file: ProjectFileWithAst; readonly depth: number }[] = [{ rel: entryNorm, file: entryFile, depth: 0 }]
  while (queue.length > 0) {
    const cur = queue.shift()!
    if (cur.depth >= maxHops) continue
    const sf = cur.file.sourceFile?.text === cur.file.code ? cur.file.sourceFile : await getCachedAst(ts, astCache, cur.rel, cur.file.code)
    for (const spec of importSpecifiersIn(ts, sf)) {
      const mapped = cur.file.imports?.get(spec)
      const hit = mapped !== undefined ? normRelPath(mapped) : resolveLocalTsImport(cur.rel, spec, relSet)
      const f = hit !== undefined && !visited.has(hit) ? byRel.get(hit) : undefined
      if (hit === undefined || f === undefined) continue
      visited.add(hit)
      out.push(f)
      queue.push({ rel: hit, file: f, depth: cur.depth + 1 })
    }
  }
  return out
}
