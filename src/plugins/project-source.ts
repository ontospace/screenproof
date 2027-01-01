import type { AnalysisInput, AnalysisReport } from "../kernel/analysis"
import { sourceIndex } from "../kernel/sources"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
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
    const program = getOrCreateDataflowProgram(ts, projectFiles)
    const obligations = { program, projectFiles, findings, proved, boundary }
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
      await visit(file, obligations)
    }
    coveredRuleIds.add(code)
  }
  return { findings, proved, coveredRuleIds, trustBoundary: [...boundary.values()] }
}
