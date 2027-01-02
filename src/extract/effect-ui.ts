import type { SourceFile } from "../lang/ts"
import type { EffectUiSpec } from "../effect/ui-types"
import { createEffectBindings } from "../frameworks/effect/bindings"
import { extractFilePipelines } from "../frameworks/effect/extract"
import { runEffectModel } from "../frameworks/effect/machine"
import { createDataflowProgram } from "../verify/ts-dataflow"
import { loadTypeScript, type TsModule } from "../verify/ast-utils"

/** A concrete Effect runtime witness extracted from the supplied TypeScript program. */
export interface EffectHazard {
  readonly code: "missing-layer-dependency" | "unguarded-stream"
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly name: string
  readonly message: string
  readonly trace?: readonly string[]
}

export interface ExtractedEffectUi {
  readonly file: string
  readonly importsEffect: boolean
  readonly spec?: EffectUiSpec
  readonly hazards: readonly EffectHazard[]
  readonly subjectLines?: Readonly<Record<string, number>>
  /** Reasons an operator, codec, or closure could not be modeled. */
  readonly incomplete?: readonly string[]
}

export interface ExtractEffectUiOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: SourceFile
  readonly ts?: TsModule
}

/**
 * Extract and check executable Effect operators in a standalone source file.
 * The descriptor adapter accepts explicit EffectUiSpec models separately from
 * source analysis. In particular, service names and source text cannot supply
 * missing statechart, retry, admission, or round-trip evidence.
 */
export const extractEffectUi = async (options: ExtractEffectUiOptions): Promise<ExtractedEffectUi> => {
  const empty = { file: options.filePath, importsEffect: false, hazards: [] }
  const source = options.sourceFile?.getFullText() ?? options.source
  const ts = await loadTypeScript(options.ts)
  if (source === undefined || ts === undefined) return empty
  const program = await createDataflowProgram(ts, [{ path: options.filePath, code: source }])
  const file = program.getSourceFile(options.filePath)
  if (file === undefined) return empty
  const bindings = createEffectBindings(program)
  if (!bindings.hasImport(file)) return empty
  const hazards: EffectHazard[] = []
  const subjectLines: Record<string, number> = {}
  const incomplete = new Set<string>()
  for (const pipeline of await extractFilePipelines(bindings, file, options.filePath)) {
    subjectLines[pipeline.id] = pipeline.line
    const outcome = runEffectModel(pipeline)
    for (const reason of outcome.incomplete) incomplete.add(`${pipeline.id}: ${reason}`)
    for (const failure of outcome.counterexamples) {
      const code =
        failure.check === "services-provided"
          ? "missing-layer-dependency"
          : outcome.checks.includes("stream-guard") && (failure.check === "errors-handled" || failure.check === "resource-release")
            ? "unguarded-stream"
            : undefined
      if (code !== undefined)
        hazards.push({
          code,
          severity: code === "missing-layer-dependency" ? "error" : "warning",
          file: failure.file ?? options.filePath,
          line: failure.line,
          name: failure.subject ?? pipeline.id,
          message: failure.message,
          trace: failure.trace,
        })
    }
  }
  return { file: options.filePath, importsEffect: true, hazards, subjectLines, ...(incomplete.size > 0 ? { incomplete: [...incomplete] } : {}) }
}
