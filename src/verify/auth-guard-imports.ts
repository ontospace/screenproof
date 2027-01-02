import { parseSource } from "../lang/ts/client"
import { resolveLocalTsImport, type TsModule } from "./ast-utils"
import type { DataflowFile } from "./ts-dataflow/index"
import { normRelPath, importSpecifiersIn } from "./auth-guard-analysis"

/** Transitively resolve imported local files via resolved `file.imports` edges, falling back to relative resolution (bounded BFS). */
export const collectImportedProjectFiles = async (
  ts: TsModule,
  entryPath: string,
  entryCode: string,
  projectFiles: readonly DataflowFile[] | undefined,
  maxHops = 4
): Promise<readonly DataflowFile[]> => {
  const entryNorm = normRelPath(entryPath)
  if (!projectFiles || projectFiles.length === 0) return [{ path: entryPath, code: entryCode }]
  const byRel = new Map<string, DataflowFile>(projectFiles.map((f) => [normRelPath(f.path), f]))
  const existingEntry = byRel.get(entryNorm)
  const entryFile: DataflowFile = existingEntry?.imports !== undefined ? { path: entryPath, code: entryCode, imports: existingEntry.imports } : { path: entryPath, code: entryCode }
  byRel.set(entryNorm, entryFile)
  const relSet = new Set(byRel.keys())
  const visited = new Set<string>([entryNorm])
  const out: DataflowFile[] = [entryFile]
  const queue: { readonly rel: string; readonly file: DataflowFile; readonly depth: number }[] = [{ rel: entryNorm, file: entryFile, depth: 0 }]
  while (queue.length > 0) {
    const cur = queue.shift()!
    if (cur.depth >= maxHops) continue
    const sf = await parseSource(cur.rel, cur.file.code)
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
