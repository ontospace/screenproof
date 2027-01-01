import type { FocusEdge, FocusGraph, FocusNode } from "../check/focus/types"
import type { FocusLifecycleModel } from "../check/focus/lifecycle"
import { computeDigest } from "../receipt"
import { loadTypeScript, type TsModule } from "../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowFile } from "../verify/ts-dataflow"
import { exploreFocus } from "./focus/explore"
import { focusEntries } from "./focus/roots"

/** Source location and finite focus graph for one dialog site in one render entry. */
export interface ExtractedFocusGraph {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly column: number
  readonly graph: FocusGraph
}

export interface ExtractFocusOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: import("../lang/ts").SourceFile
  readonly ts?: TsModule
  readonly projectFiles?: readonly DataflowFile[]
  readonly maxStates?: number
  readonly timeoutMs?: number
  readonly signal?: AbortSignal
}

export interface ExtractProjectFocusOptions {
  readonly files: readonly DataflowFile[]
  readonly selectedFiles: ReadonlySet<string>
  readonly ts: TsModule
  readonly maxStates?: number
  readonly timeoutMs?: number
  readonly signal?: AbortSignal
}

const graphFrom = (model: FocusLifecycleModel): FocusGraph => {
  const name = (id: number): string => `focus-state:${id}`
  const initial = model.initial.find((step) => step.to !== undefined)?.to
  const nodes: FocusNode[] = model.states.map((state) => ({ id: name(state.id), kind: "control" }))
  const edges: FocusEdge[] = model.steps.flatMap((step): FocusEdge[] => {
    if (step.to === undefined) return []
    const kind =
      step.action === "tab" || step.action === "shift-tab" || step.action === "escape"
        ? step.action
        : step.action === "request-close" || step.action === "activate"
          ? "close"
          : "programmatic"
    return [{ from: name(step.from), to: name(step.to), kind }]
  })
  return { initialFocusId: initial === undefined ? "" : name(initial), nodes, edges, lifecycle: model }
}

export const extractProjectFocusGraphs = async (options: ExtractProjectFocusOptions): Promise<readonly ExtractedFocusGraph[]> => {
  const { ts, files } = options
  if (options.selectedFiles.size === 0) return []
  const program = await getOrCreateDataflowProgram(ts, files)
  const fileNames = new Map<string, string>(
    files.flatMap((file) => {
      const source = program.getSourceFile(file.path)
      return source ? [[source.fileName, file.path] as const] : []
    })
  )
  const selected = new Set([...fileNames].filter(([, path]) => options.selectedFiles.has(path)).map(([name]) => name))
  const sourceFiles = [...fileNames.keys()].flatMap((name) => {
    const file = program.getSourceFile(name)
    return file ? [file] : []
  })
  const entries = await focusEntries(program, sourceFiles, selected)
  if (entries.length === 0) return []
  const sourceDigest = computeDigest(JSON.stringify([...files].sort((a, b) => a.path.localeCompare(b.path))))
  const maxStates = options.maxStates === undefined ? 1024 : Number.isSafeInteger(options.maxStates) && options.maxStates >= 0 ? options.maxStates : 0
  const timeoutMs = options.timeoutMs ?? 5_000
  const deadline = Date.now() + timeoutMs
  const result: ExtractedFocusGraph[] = []
  for (const entry of entries) {
    const lowered = await exploreFocus(entry.renderers, { maxStates, deadline, signal: options.signal })
    const sites = new Map(lowered.sites)
    if ([...lowered.initial, ...lowered.steps].some((step) => step.reason !== undefined)) {
      // A failed render can obscure a candidate's reachability. Preserve that incomplete obligation.
      for (const [id, site] of entry.sites) if (!sites.has(id)) sites.set(id, site)
    }
    for (const site of sites.values()) {
      const file = fileNames.get(`/${site.file}`) ?? site.file
      if (!options.selectedFiles.has(file) && !selected.has(entry.at.getSourceFile().fileName)) continue
      const model: FocusLifecycleModel = { site: site.id, sourceDigest, maxStates, timeoutMs, initial: lowered.initial, states: lowered.states, steps: lowered.steps }
      result.push({ name: `${file}:${site.line}:${site.column}`, file, line: site.line, column: site.column, graph: graphFrom(model) })
    }
  }
  return result
}

/** Lower JSX rendered by the selected source and its local component dependencies. */
export const extractFocusGraphs = async (options: ExtractFocusOptions): Promise<readonly ExtractedFocusGraph[]> => {
  const ts = await loadTypeScript(options.ts)
  const code = options.sourceFile?.text ?? options.source
  if (!ts || code === undefined) return []
  const files = [...(options.projectFiles ?? []).filter(({ path }) => path !== options.filePath), { path: options.filePath, code }]
  return await extractProjectFocusGraphs({ ...options, ts, files, selectedFiles: new Set([options.filePath]) })
}
