import { parseSource } from "../lang/ts/client"
import { resolveLocalTsImport, type TsModule } from "./ast-utils"
import type { DataflowFile } from "./ts-dataflow/index"
import { normRelPath, importSpecifiersIn } from "./auth-guard-analysis"

/** Transitively resolve relative value-imported local files for cross-file auth analysis (bounded BFS). */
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
  byRel.set(entryNorm, { path: entryPath, code: entryCode })
  const relSet = new Set(byRel.keys())
  const visited = new Set<string>([entryNorm])
  const out: DataflowFile[] = [{ path: entryPath, code: entryCode }]
  const queue: { readonly rel: string; readonly code: string; readonly depth: number }[] = [{ rel: entryNorm, code: entryCode, depth: 0 }]
  while (queue.length > 0) {
    const cur = queue.shift()!
    if (cur.depth >= maxHops) continue
    const sf = await parseSource(cur.rel, cur.code)
    for (const spec of importSpecifiersIn(ts, sf)) {
      const hit = resolveLocalTsImport(cur.rel, spec, relSet)
      const f = hit !== undefined && !visited.has(hit) ? byRel.get(hit) : undefined
      if (hit === undefined || f === undefined) continue
      visited.add(hit)
      out.push(f)
      queue.push({ rel: hit, code: f.code, depth: cur.depth + 1 })
    }
  }
  return out
}
