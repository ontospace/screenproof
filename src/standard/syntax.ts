import { analysisFailure } from "../kernel/analysis-isolation"
import { CompilerAbortedError, CompilerLostError, syntaxErrorsOf } from "../lang/ts"
import type { AnalysisInput, AnalysisReport } from "../kernel/analysis"
import type { ReceiptFinding } from "../receipt"
import { getCachedAst, loadTypeScript } from "../verify/ast-utils"
import { auditBundleSecurity, auditJsxDirectory, type AuditIssue } from "../verify/jsx-audit"
import { SOURCE_RULES } from "../verify/jsx-audit/types"
import { batch, packs, rules } from "./define"

const parseDiagnostics = async (
  { project, astCache, onlyFiles, signal }: Pick<AnalysisInput, "project" | "astCache" | "onlyFiles" | "signal">,
  findings: ReceiptFinding[]
): Promise<void> => {
  const ts = await loadTypeScript()
  if (!ts) {
    findings.push({ severity: "inconclusive", code: "core/parse-error", location: project.rootDir, message: "The TypeScript parser is unavailable.", level: "unverified" })
    return
  }
  for (const file of project.files) {
    if (signal?.aborted) {
      findings.push({
        severity: "inconclusive",
        code: "core/parse-error",
        location: project.rootDir,
        message: "Parse check was cancelled before all files were scanned.",
        level: "unverified",
      })
      return
    }
    if (!/\.[cm]?[jt]sx?$/.test(file) || (onlyFiles && !onlyFiles.has(file))) continue
    const source = project.readFile(file)
    if (source === undefined) {
      findings.push({ severity: "inconclusive", code: "core/parse-error", location: file, message: "Cannot read source in project snapshot.", level: "unverified" })
      continue
    }
    const sf = await getCachedAst(ts, astCache, file, source)
    if (signal?.aborted) {
      findings.push({
        severity: "inconclusive",
        code: "core/parse-error",
        location: project.rootDir,
        message: "Parse check was cancelled before all files were scanned.",
        level: "unverified",
      })
      return
    }
    const first = syntaxErrorsOf(sf)[0]
    if (!first) continue
    const { line, character } = sf.getLineAndCharacterOfPosition(first.pos)
    findings.push({
      severity: "inconclusive",
      code: "core/parse-error",
      location: `${file}:${line + 1}`,
      column: character + 1,
      message: first.text,
      level: "unverified",
    })
  }
}

const toFinding = (issue: AuditIssue): ReceiptFinding => ({
  severity: issue.severity,
  code: issue.code,
  location: issue.line === undefined ? issue.file : `${issue.file}:${issue.line}`,
  ...(issue.column === undefined ? {} : { column: issue.column }),
  message: issue.message,
  level: issue.level ?? "unverified",
  ...(issue.counterexample === undefined ? {} : { counterexample: issue.counterexample }),
})

const definitions = [...packs("jsx-audit"), ...rules("core/parse-error")]

const syntaxPass = async (input: AnalysisInput): Promise<AnalysisReport> => {
  const { project, enabledRuleIds, assets, onlyFiles } = input
  const findings: ReceiptFinding[] = []
  const astCache = input.astCache ?? new Map<string, import("../lang/ts").SourceFile>()
  if (enabledRuleIds.has("core/parse-error")) await parseDiagnostics({ ...input, astCache }, findings)
  const sourceRules = input.capHit ? new Set([...enabledRuleIds].filter((id) => id !== "dead-component")) : enabledRuleIds
  const source = SOURCE_RULES.some((rule) => sourceRules.has(rule))
    ? await auditJsxDirectory(project.rootDir, {
        ...input.jsx,
        ...(input.entry === undefined ? {} : { entry: input.entry }),
        ...(input.signal === undefined ? {} : { signal: input.signal }),
        ...(input.skipSmt === undefined ? {} : { skipSmt: input.skipSmt }),
        ...(input.timeoutMs === undefined ? {} : { timeoutMs: input.timeoutMs }),
        ...(input.maxStates === undefined ? {} : { maxStates: input.maxStates }),
        astCache,
        files: project.files,
        readFile: project.readFile,
        enabledRuleIds: sourceRules,
      })
    : undefined
  const built = assets === undefined ? undefined : await auditBundleSecurity(assets, enabledRuleIds)
  const reports = [source, built].flatMap((report) => (report ? [report] : []))
  if (input.capHit) {
    for (const code of SOURCE_RULES) {
      if (
        !enabledRuleIds.has(code) ||
        (code === "branch-budget" && input.jsx?.maxTsxBranches === undefined) ||
        (code === "forbidden-import" && !input.jsx?.forbiddenImports?.length)
      )
        continue
      findings.push({ severity: "inconclusive", code, location: project.rootDir, level: "unverified", message: `JSX project input was truncated by ${input.capHit}.` })
    }
  }
  const issues = reports.flatMap((report) => report.issues)
  findings.push(...issues.filter((issue) => !onlyFiles || onlyFiles.has(issue.file)).map(toFinding))
  const incomplete = new Set([
    ...issues.filter(({ severity }) => severity === "inconclusive").map(({ code }) => code),
    ...findings.filter(({ severity }) => severity === "inconclusive").map(({ code }) => code),
  ])
  const proved = reports
    .flatMap((report) => report.proved)
    .filter((claim) => claim.ruleId !== undefined && !incomplete.has(claim.ruleId) && (!onlyFiles || (claim.file !== undefined && onlyFiles.has(claim.file))))
  const coveredRuleIds = new Set<string>(reports.flatMap((report) => report.coveredRuleIds).filter((code) => !incomplete.has(code)))
  return { findings, proved, trustBoundary: reports.flatMap((report) => report.trustBoundary), coveredRuleIds }
}

export const syntax = Object.assign(batch("syntax", definitions, "syntax", syntaxPass), {
  inspect: async (input: Omit<AnalysisInput, "enabledRuleIds"> & { readonly enabledRuleIds?: ReadonlySet<string> }): Promise<AnalysisReport> => {
    const enabledRuleIds = input.enabledRuleIds ?? new Set(definitions.map(({ id }) => id))
    try {
      return await syntaxPass({ ...input, enabledRuleIds })
    } catch (error) {
      if (!(error instanceof CompilerLostError) && !(error instanceof CompilerAbortedError)) throw error
      const cancelled = error instanceof CompilerAbortedError || input.signal?.aborted === true
      const lost = definitions
        .filter(({ id }) => enabledRuleIds.has(id))
        .map(({ id }) =>
          cancelled
            ? {
                code: id,
                location: input.project.rootDir,
                severity: "inconclusive" as const,
                level: "unverified" as const,
                message: "Analysis was cancelled before completion.",
                meta: { analysisFailure: true },
              }
            : analysisFailure(id, input.project.rootDir, error)
        )
      return { findings: lost, proved: [], trustBoundary: [], coveredRuleIds: new Set() }
    }
  },
  inspectAssets: auditBundleSecurity,
})
