import { analysisFailure } from "../kernel/analysis-isolation"
import type { AnalysisInput, AnalysisReport } from "../kernel/analysis"
import { sourceIndex } from "../kernel/sources"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { CompilerAbortedError } from "../lang/ts"
import { loadTypeScript } from "../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowFile, type DataflowProgram } from "../verify/ts-dataflow"

export interface SourceObligations {
  readonly program: DataflowProgram
  readonly projectFiles: readonly DataflowFile[]
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly boundary: Map<string, TrustBoundaryItem>
}

export const verifySources = async (
  input: AnalysisInput,
  code: string,
  visit: (source: DataflowFile, obligations: SourceObligations) => Promise<void>
): Promise<AnalysisReport> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const boundary = new Map<string, TrustBoundaryItem>()
  const incomplete = (location: string, message: string) => findings.push({ code, location, message, severity: "inconclusive", level: "unverified" })
  const ts = await loadTypeScript()
  const coveredRuleIds = new Set<string>()
  if (!ts) incomplete(input.project.rootDir, "TypeScript is required for source analysis.")
  else {
    const { codeFiles: projectFiles, missing } = sourceIndex(input)
    for (const location of missing) incomplete(location, "Source unavailable during lowering.")
    if (input.signal?.aborted) {
      incomplete(input.project.rootDir, "Analysis was cancelled before lowering.")
      return { findings, proved, coveredRuleIds, trustBoundary: [...boundary.values()] }
    }
    let program: DataflowProgram
    try {
      program = await getOrCreateDataflowProgram(ts, projectFiles, {
        ...(input.signal ? { signal: input.signal } : {}),
        ...(input.astCache ? { astCache: input.astCache } : {}),
      })
    } catch (error) {
      if (!(error instanceof CompilerAbortedError)) throw error
      incomplete(input.project.rootDir, "Analysis was cancelled during dataflow program lowering.")
      return { findings, proved, coveredRuleIds, trustBoundary: [...boundary.values()] }
    }
    for (const file of projectFiles) {
      if (input.onlyFiles && !input.onlyFiles.has(file.path)) continue
      if (input.signal?.aborted) {
        incomplete(file.path, "Analysis was cancelled before all source obligations were checked.")
        break
      }
      if (program.getSourceFile(file.path)?.text !== file.code) {
        incomplete(file.path, "The compiler snapshot does not contain this version of the source.")
        continue
      }
      // Commit a file's evidence only after its visitor finishes.
      const pending: SourceObligations = { program, projectFiles, findings: [], proved: [], boundary: new Map() }
      try {
        await visit(file, pending)
      } catch (error) {
        findings.push(analysisFailure(code, file.path, error))
        continue
      }
      for (const finding of pending.findings) findings.push(finding)
      for (const claim of pending.proved) proved.push(claim)
      for (const [key, item] of pending.boundary) boundary.set(key, item)
    }
    coveredRuleIds.add(code)
  }
  return { findings, proved, coveredRuleIds, trustBoundary: [...boundary.values()] }
}
