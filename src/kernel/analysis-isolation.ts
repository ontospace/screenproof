import type { Analysis, AnalysisInput, AnalysisReport } from "./analysis"
import type { ReceiptFinding } from "../receipt"

export const analysisFailure = (code: string, location: string, error: unknown): ReceiptFinding => {
  const reason = error instanceof Error ? error.message : typeof error === "string" ? error : "Unexpected analysis failure"
  return {
    code,
    location,
    severity: "inconclusive",
    level: "unverified",
    message: `Analysis failed for ${location}. ${reason.slice(0, 700)}`,
    meta: { analysisFailure: true },
  }
}

// Only the compiler's file-scoped phase supports partitioning. Preserve the
// original project and dependency graph. A retry narrows the root files only.
// A project analysis or a user plugin may have effects and is never rerun.
export const recoverAnalysis = async (analysis: Analysis, input: AnalysisInput, error: unknown, partitionable: boolean): Promise<AnalysisReport[]> => {
  const reports: AnalysisReport[] = []
  const files = input.project.files.filter((f) => !input.onlyFiles || input.onlyFiles.has(f))
  const failed = (paths: readonly string[], cause: unknown) => {
    const location = paths.length === 1 ? paths[0]! : input.project.rootDir
    reports.push({
      findings: [...input.enabledRuleIds].map((id) => analysisFailure(id, location, cause)),
      proved: [],
      trustBoundary: [],
      coveredRuleIds: new Set(input.enabledRuleIds),
    })
  }
  const isolate = async (paths: readonly string[], cause: unknown): Promise<void> => {
    if (!partitionable || analysis.phase !== "source" || paths.length < 2 || input.signal?.aborted) {
      failed(paths, cause)
      return
    }
    const mid = Math.ceil(paths.length / 2)
    let reproduced = false
    for (const group of [paths.slice(0, mid), paths.slice(mid)]) {
      if (input.signal?.aborted) {
        failed(group, "Analysis cancelled during recovery.")
        return
      }
      try {
        const onlyFiles = new Set(group)
        const part = await analysis.run({ ...input, enabledRuleIds: new Set(input.enabledRuleIds), onlyFiles })
        // A result for part of a failed batch cannot certify the whole batch.
        reports.push({ ...part, proved: part.proved.filter((c) => c.file !== undefined && onlyFiles.has(c.file)) })
      } catch (err) {
        reproduced = true
        await isolate(group, err)
      }
    }
    // An interaction can fail only when the files are considered together.
    if (!reproduced) failed(paths, cause)
  }
  await isolate(files, error)
  return reports
}
