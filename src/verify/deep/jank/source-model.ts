import type { TsModule } from "../../ast-utils"
import { createDataflowProgram, type DataflowFile, type DataflowProgram } from "../../ts-dataflow"
import { scheduleRuns, type Schedule } from "./browser-schedule"
import { executeRoots } from "./execution"
import { sliceProgram, type StatementSlice } from "./program-slice"
import { newExecution } from "./execution-context"

export interface BrowserProgram {
  readonly program: DataflowProgram
  readonly slice: StatementSlice
  readonly files: readonly import("../../../lang/ts").SourceFile[]
  readonly rootFiles: readonly import("../../../lang/ts").SourceFile[]
  readonly hasCandidates: boolean
  readonly hasHotCandidates: boolean
  readonly paths: ReadonlyMap<string, string>
}
export const browserProgram = async (ts: TsModule, files: readonly DataflowFile[], primaryOnly = false, shared?: DataflowProgram): Promise<BrowserProgram> => {
  const program = shared ?? (await createDataflowProgram(ts, files))
  const paths = new Map<string, string>()
  const documents = [...files].reverse().flatMap(({ path }) => {
    const source = program.getSourceFile(path)
    if (!source) return []
    paths.set(source.fileName, path)
    return [source]
  })
  const rootFiles = primaryOnly ? documents.slice(-1) : documents
  const slice = await sliceProgram(program, documents, rootFiles)
  return { program, slice, files: documents, rootFiles, paths, hasCandidates: slice.browser, hasHotCandidates: slice.hot }
}
const runs = new WeakMap<BrowserProgram, Map<number, Schedule>>()

export const runBrowserProgram = async (model: BrowserProgram, items: number, signal?: AbortSignal, maxSteps?: number): Promise<Schedule> => {
  const cache = signal?.aborted !== true && maxSteps === undefined && items <= 3 ? (runs.get(model) ?? new Map<number, Schedule>()) : undefined
  const hit = cache?.get(items)
  if (hit) return hit
  const ctx = newExecution(model.program, items, signal, maxSteps)
  const schedule = await scheduleRuns(ctx, await executeRoots(ctx, model.files, model.rootFiles, model.slice.selected))
  if (cache && !signal?.aborted) {
    cache.set(items, schedule)
    runs.set(model, cache)
  }
  return schedule
}
