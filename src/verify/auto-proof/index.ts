// Orchestrator for the zero-annotation automatic proof engine returning FormalAuditResult shape.
import { dirname, join, normalize } from "node:path"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import { getCachedAst, isCodeRel, loadTypeScript } from "../ast-utils"
import { createVcCache } from "../cache"
import { checkFileSafety } from "./safety-checks"
import { analyzeLoopsInFile, analyzeRecursionInFile, inferFunctionSummaries } from "./synth"
import { AUTO_PROOF_RULE_IDS, type AutoProofFile, type AutoProofOptions, type AutoProofResult, type FunctionSummary } from "./types"

export { AUTO_PROOF_RULE_IDS, MAX_SAFE_INT, MIN_SAFE_INT } from "./types"
export type {
  AutoProofFile,
  AutoProofOptions,
  AutoProofResult,
  AutoProofRuleId,
  CallSummary,
  FunctionSummary,
  LoopInvariant,
  NumericInterval,
  RecursionIssue,
  RecursionProof,
} from "./types"
export { analyzeLoopsInFile, analyzeRecursionInFile, inferFunctionSummaries } from "./synth"

const summaryKey = (filePath: string, name: string): string => `${filePath}::${name}`

const resolveImportPath = (fromFile: string, specifier: string, knownFiles: ReadonlySet<string>): string | undefined => {
  if (!specifier.startsWith(".")) return undefined
  const base = normalize(join(dirname(fromFile), specifier)).replaceAll("\\", "/")
  const candidates = [base, `${base}.ts`, `${base}.tsx`, `${base}.js`, `${base}.jsx`, `${base}/index.ts`, `${base}/index.tsx`, `${base}/index.js`]
  for (const c of candidates) {
    if (knownFiles.has(c)) return c
  }
  // Handle ESM .js specifier pointing to .ts source file.
  if (base.endsWith(".js")) {
    const asTs = `${base.slice(0, -3)}.ts`
    if (knownFiles.has(asTs)) return asTs
    const asTsx = `${base.slice(0, -3)}.tsx`
    if (knownFiles.has(asTsx)) return asTsx
  }
  return undefined
}

const buildFileSummaryView = (
  ts: import("../ast-utils").TsModule,
  sf: import("../ast-utils").TsSourceFile,
  filePath: string,
  allSummaries: ReadonlyMap<string, FunctionSummary>,
  knownFiles: ReadonlySet<string>
): ReadonlyMap<string, FunctionSummary> => {
  const view = new Map<string, FunctionSummary>()
  // 1. Imported bindings resolved from ES import declarations.
  for (const stmt of sf.statements) {
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) continue
    const targetFile = resolveImportPath(filePath, stmt.moduleSpecifier.text, knownFiles)
    if (targetFile === undefined) continue
    const clause = stmt.importClause
    if (clause?.namedBindings !== undefined && ts.isNamedImports(clause.namedBindings)) {
      for (const spec of clause.namedBindings.elements) {
        const exportedName = (spec.propertyName ?? spec.name).text
        const localName = spec.name.text
        const s = allSummaries.get(summaryKey(targetFile, exportedName))
        if (s !== undefined) view.set(localName, s)
      }
    }
  }
  // 2. Same-file definitions take precedence over imports.
  for (const [key, summary] of allSummaries) {
    if (summary.filePath === filePath && key === summaryKey(filePath, summary.name)) {
      view.set(summary.name, summary)
    }
  }
  return view
}

const emitTerminationAndCallerChecks = (
  ts: import("../ast-utils").TsModule,
  sf: import("../ast-utils").TsSourceFile,
  filePath: string,
  enabled: ReadonlySet<string>,
  fileSummaries: ReadonlyMap<string, FunctionSummary>,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[],
  coveredRuleIds: Set<string>,
  reportedKeys: Set<string>
): void => {
  if (enabled.has("ts/non-termination")) {
    for (const loop of analyzeLoopsInFile(ts, sf)) {
      if (!loop.isTerminating && loop.nonTerminationReason !== undefined) {
        const key = `ts/non-termination:${filePath}:${loop.line}:${loop.column}`
        if (reportedKeys.has(key)) continue
        reportedKeys.add(key)
        coveredRuleIds.add("ts/non-termination")
        findings.push({
          severity: "error",
          code: "ts/non-termination",
          location: `${filePath}:${loop.line}`,
          column: loop.column,
          message: `Loop may never terminate: ${loop.nonTerminationReason}.`,
          remediation: "Ensure the loop counter/condition strictly progresses toward termination or add a break/return exit.",
          level: "static-ir-proved",
        })
      } else if (loop.isTerminating && loop.rankingExpr !== "unknown" && loop.rankingExpr !== "none" && loop.rankingExpr !== "diverges") {
        coveredRuleIds.add("ts/non-termination")
        proved.push({
          subject: `${filePath}:${loop.line}`,
          property: `ts/non-termination: ranking ${loop.rankingExpr}`,
          level: "static-ir-proved",
          detail: `Loop variant "${loop.rankingExpr}" decreases strictly toward termination.`,
        })
      }
    }
    const rec = analyzeRecursionInFile(ts, sf)
    for (const issue of rec.issues) {
      const key = `ts/non-termination:${filePath}:${issue.line}:${issue.column}`
      if (reportedKeys.has(key)) continue
      reportedKeys.add(key)
      coveredRuleIds.add("ts/non-termination")
      findings.push({
        severity: "error",
        code: "ts/non-termination",
        location: `${filePath}:${issue.line}`,
        column: issue.column,
        message: `Non-terminating recursion: ${issue.reason}.`,
        remediation: "Add a reachable base case and pass a strictly smaller argument on every recursive call.",
        level: "static-ir-proved",
      })
    }
    for (const proof of rec.proofs) {
      coveredRuleIds.add("ts/non-termination")
      proved.push({
        subject: `${filePath}:${proof.line}`,
        property: `ts/non-termination: ${proof.fnName} decreases ${proof.rankingExpr}`,
        level: "static-ir-proved",
        detail: `Recursive argument strictly shrinks along "${proof.rankingExpr}".`,
      })
    }
  }

  for (const summary of fileSummaries.values()) {
    if (summary.filePath !== filePath) continue
    for (const call of summary.calls) {
      const callee = fileSummaries.get(call.callee)
      if (callee === undefined) continue
      for (let i = 0; i < call.args.length; i += 1) {
        const arg = call.args[i]
        const param = callee.params[i]
        if (param === undefined) continue
        if (arg === 0 && callee.dividesByParams.has(param) && !callee.paramNonZeroGuards.has(param) && enabled.has("ts/div-by-zero")) {
          const key = `ts/div-by-zero:${filePath}:${call.line}:${call.column}`
          if (reportedKeys.has(key)) continue
          reportedKeys.add(key)
          coveredRuleIds.add("ts/div-by-zero")
          findings.push({
            severity: "error",
            code: "ts/div-by-zero",
            location: `${filePath}:${call.line}`,
            column: call.column,
            message: `Call "${call.callee}(...)" passes literal 0 for unguarded divisor parameter "${param}".`,
            remediation: `Guard "${param} !== 0" inside "${call.callee}" or pass a non-zero divisor.`,
            level: "static-ir-proved",
            counterexample: `${param} = 0`,
          })
        } else if (arg === "empty-array" && callee.indexesZeroParams.has(param) && !callee.paramNonEmptyGuards.has(param) && enabled.has("ts/bounds-out-of-range")) {
          const key = `ts/bounds-out-of-range:${filePath}:${call.line}:${call.column}`
          if (reportedKeys.has(key)) continue
          reportedKeys.add(key)
          coveredRuleIds.add("ts/bounds-out-of-range")
          findings.push({
            severity: "error",
            code: "ts/bounds-out-of-range",
            location: `${filePath}:${call.line}`,
            column: call.column,
            message: `Call "${call.callee}(...)" passes an empty array for parameter "${param}" indexed at [0].`,
            remediation: `Guard "${param}.length > 0" inside "${call.callee}" or pass a non-empty array.`,
            level: "static-ir-proved",
            counterexample: `${param}.length = 0`,
          })
        }
      }
    }
  }
}

/**
 * Run zero-annotation automatic safety proofs across a set of TypeScript/JavaScript files.
 * Returns `{ findings, proved, trustBoundary, coveredRuleIds }` matching `FormalAuditResult`.
 */
export const runAutoProofs = async (files: readonly AutoProofFile[], opts: AutoProofOptions = {}): Promise<AutoProofResult> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const coveredRuleIds = new Set<string>()
  const reportedKeys = new Set<string>()

  const enabled = new Set<string>(opts.enabledRuleIds ?? AUTO_PROOF_RULE_IDS)
  if (AUTO_PROOF_RULE_IDS.every((id) => !enabled.has(id)) || files.length === 0) {
    return { findings, proved, trustBoundary, coveredRuleIds }
  }

  const ts = await loadTypeScript()
  if (ts === undefined) {
    trustBoundary.push({
      surface: "auto-proof:typescript",
      reason: "TypeScript compiler module is unavailable; zero-annotation proofs skipped.",
      mitigation: "Install `typescript` to enable automatic AST + Z3 safety proofs.",
    })
    return { findings, proved, trustBoundary, coveredRuleIds }
  }

  const cache = opts.cache ?? createVcCache({ maxMemoryEntries: 1024 })
  const astCache = opts.astCache ?? new Map<string, import("typescript").SourceFile>()
  const includeTests = opts.includeTests === true

  const parsedFiles: { readonly path: string; readonly sf: import("typescript").SourceFile }[] = []
  const allSummaries = new Map<string, FunctionSummary>()
  const knownFiles = new Set<string>()

  for (const file of files) {
    if (opts.signal?.aborted) break
    if (!includeTests && !isCodeRel(file.path)) continue
    const sf = getCachedAst(ts, astCache, file.path, file.code)
    parsedFiles.push({ path: file.path, sf })
    knownFiles.add(file.path)
    for (const [name, summary] of inferFunctionSummaries(ts, sf)) {
      allSummaries.set(summaryKey(file.path, name), { ...summary, filePath: file.path })
    }
  }

  for (const { path, sf } of parsedFiles) {
    if (opts.signal?.aborted) break
    if (opts.onlyFiles !== undefined && !opts.onlyFiles.has(path)) continue
    const fileSummaries = buildFileSummaryView(ts, sf, path, allSummaries, knownFiles)
    emitTerminationAndCallerChecks(ts, sf, path, enabled, fileSummaries, findings, proved, coveredRuleIds, reportedKeys)
    await checkFileSafety({
      ts,
      sf,
      filePath: path,
      enabled,
      skipSmt: opts.skipSmt === true,
      ...(opts.smtTimeoutMs !== undefined ? { smtTimeoutMs: opts.smtTimeoutMs } : {}),
      cache,
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
      summaries: fileSummaries,
      findings,
      proved,
      trustBoundary,
      coveredRuleIds,
      reportedKeys,
    })
  }

  return { findings, proved, trustBoundary, coveredRuleIds }
}
