import type { EngineReceipt } from "../receipt"
import type { BayleafMemberOutcome } from "../verify/bayleaf"
import type { ContractFinding, TranslatedCounterexample, TsDafnyVerifyResult } from "../verify/ts-dafny/types"
import type { ContractCoverageIssue } from "./contracts-coverage"
import type { ContractShard } from "./contracts-targets"

export interface ContractFileResult {
  readonly filePath: string
  readonly manifestLine?: number
  readonly selected: boolean
  readonly status: TsDafnyVerifyResult["status"] | "invalid" | "cancelled"
  readonly level?: "smt-proved"
  readonly sourceDigest?: string
  readonly isolateAssertions: boolean
  readonly timeoutMs: number
  readonly durationMs: number
  readonly verifiedCount: number
  readonly failedCount: number
  readonly verifiedFunctions?: readonly string[]
  readonly exceptionalCompletions?: TsDafnyVerifyResult["exceptionalCompletions"]
  readonly backendUsed?: TsDafnyVerifyResult["backendUsed"]
  readonly cached?: boolean
  readonly reason?: string
  readonly receipt?: EngineReceipt
  readonly findings: readonly ContractFinding[]
  readonly counterexamples: readonly TranslatedCounterexample[]
  readonly members: readonly Pick<BayleafMemberOutcome, "name" | "kind" | "outcome">[]
}

export interface ContractsReport {
  readonly seed?: number
  readonly passed: boolean
  readonly exitCode: number
  readonly manifest?: string
  readonly shard: ContractShard
  readonly jobs: number
  readonly targetCount: number
  readonly selectedCount: number
  readonly files: readonly ContractFileResult[]
  readonly coverageIssues: readonly ContractCoverageIssue[]
  readonly reason?: string
}

const renderFile = (file: ContractFileResult): readonly string[] => {
  const counts = `${file.verifiedCount} verified, ${file.failedCount} failed`
  const receipt = file.receipt === undefined ? "" : ` · ${file.receipt.engine} ${file.receipt.queryDigest}`
  const reason = file.reason === undefined ? "" : ` · ${file.reason}`
  const flags = `${file.cached ? " · cached" : ""}${file.isolateAssertions ? " · isolated assertions" : ""}`
  return [
    `${file.filePath} [${file.status}] ${counts}${flags}${receipt}${reason}`,
    ...(file.exceptionalCompletions ?? []).map((scope) =>
      scope.throwsIff !== undefined
        ? `  ${scope.functionName} (line ${scope.line}) throws if and only if (${scope.throwsIff}). On return it must satisfy ${scope.ensures}`
        : `  ${scope.functionName} (line ${scope.line}) may throw only if (${scope.mayThrow}). It must return when the premise holds in ensures ${scope.ensures}`
    ),
    ...file.findings.map((finding) => `  ${finding.filePath}:${finding.line}:${finding.column} ${finding.ruleId} ${finding.message}`),
    ...file.counterexamples.map(
      (witness) => `  Witness ${witness.functionName ?? file.filePath}${witness.bindings === undefined ? ` · ${witness.message}` : ` · ${witness.bindings}`}`
    ),
  ]
}

export const writeContractsReport = async (report: ContractsReport, json: boolean): Promise<void> => {
  const verifiedFiles = report.files.filter((file) => file.status === "verified").length
  const failedFiles = report.files.filter((file) => file.status === "sat" || file.status === "error" || file.status === "invalid").length
  const incompleteFiles = report.files.length - verifiedFiles - failedFiles
  const counts = {
    verifiedFiles,
    failedFiles,
    incompleteFiles,
    verifiedFunctions: report.files.reduce((sum, file) => sum + file.verifiedCount, 0),
    failedChecks: report.files.reduce((sum, file) => sum + file.failedCount, 0),
  }
  const lines = [
    ...report.files.flatMap(renderFile),
    ...report.coverageIssues.map((issue) => `${issue.filePath}${issue.line === undefined ? "" : `:${issue.line}:${issue.column ?? 1}`} [${issue.code}] ${issue.message}`),
    ...(report.reason === undefined ? [] : [report.reason]),
    `Contracts ${report.passed ? "passed" : "did not pass"} · ${verifiedFiles} files verified, ${failedFiles} failed, ${incompleteFiles} incomplete · ${report.selectedCount}/${report.targetCount} selected`,
  ]
  const output = json ? JSON.stringify({ ...report, counts }, null, 2) : lines.join("\n")
  await new Promise<void>((resolve, reject) => {
    process.stdout.write(`${output}\n`, (error) => (error ? reject(error) : resolve()))
  })
}
