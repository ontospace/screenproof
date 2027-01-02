// Apply conservative AST-backed repair plans to the source analyzed by Screenproof.
import { loadTypeScript } from "./ast-utils"
import { join, resolve, sep } from "node:path"
import type { ReceiptFinding } from "../receipt"
import { applyTextEdits, hasParseErrors, hasSyntaxErrors, type FindingSite, type FixContext, type TextEdit, type TsModule } from "./autofix-ast"
import { composeEdits, previewEdits, type AutofixDiff, type FixPlan } from "./autofix-edits"
import { canonicalDirectory, readSourceSnapshot, replaceSource, sourcePathInBase } from "./autofix-file"
import { fixMissingButtonType, fixNonControlClick, fixPlainTextHtml, fixTargetBlank } from "./autofix-rules-dom"
import { fixAsyncUnmountRace, fixStrictModeIdempotency } from "./autofix-rules-react"
import { fixJsdocCleanup, fixListKey } from "./autofix-rules-react-extras"
import { fixNonPassiveScrollListener } from "./autofix-rules-scroll"
import { fixPostMessageOrigin, fixPrototypeWrite } from "./autofix-rules-security"
import { fixLostUpdates } from "./autofix-rules-state"
import { createDataflowProgram } from "./ts-dataflow"

export { formatUnifiedAutofixDiff, type AutofixDiff } from "./autofix-edits"

export interface AutofixResult {
  readonly appliedCount: number
  readonly fixedFiles: readonly string[]
  readonly diffs: readonly AutofixDiff[]
  /** Findings with a complete repair in this batch. */
  readonly fixableKeys: ReadonlySet<string>
}

export interface AutofixOptions {
  readonly baseDir: string
  readonly dryRun?: boolean
  /** Checked source text keyed by project-relative path. Skip missing and changed sources when supplied. */
  readonly sources?: ReadonlyMap<string, string>
  /** The explicit allowlist used to check incoming postMessage guards. */
  readonly allowedOrigins?: readonly string[]
}

type RuleHandler = (ctx: FixContext, site: FindingSite, finding: ReceiptFinding) => Promise<TextEdit[]>

const RULE_HANDLERS = new Map<string, RuleHandler>([
  ["deep/jank/non-passive-scroll-listener", fixNonPassiveScrollListener],
  ["react/lost-updates", fixLostUpdates],
  ["react/async-unmount-race", fixAsyncUnmountRace],
  ["react/strict-mode-idempotency", fixStrictModeIdempotency],
  ["react/unstable-list-key", fixListKey],
  ["core/postmessage-sandbox", fixPostMessageOrigin],
  ["core/proto-clobber", fixPrototypeWrite],
  ["core/jsdoc-cleanup-leak", fixJsdocCleanup],
  ["non-control-click", fixNonControlClick],
  ["dangerous-html", fixPlainTextHtml],
  ["security/noopener", fixTargetBlank],
  ["jsx-audit/target-blank", fixTargetBlank],
  ["a11y/button-type", fixMissingButtonType],
  ["a11y/missing-button-type", fixMissingButtonType],
  ["jsx-audit/button-type", fixMissingButtonType],
  ["jsx-audit/missing-button-type", fixMissingButtonType],
  ["button-type", fixMissingButtonType],
  ["missing-button-type", fixMissingButtonType],
])

/** Return true for a rule with an autofix handler. The handler can decline an individual finding. */
export const isAutofixableRule = (ruleId: string): boolean => RULE_HANDLERS.has(ruleId)

export const autofixFindingKey = (finding: ReceiptFinding): string => JSON.stringify([finding.code, finding.location, finding.column ?? null, finding.message])

interface LocatedFinding {
  readonly finding: ReceiptFinding
  readonly site: FindingSite
}

const positiveInteger = (value: number): boolean => Number.isSafeInteger(value) && value >= 1

const groupFindings = (base: string, canonicalBase: string, findings: readonly ReceiptFinding[]): Map<string, LocatedFinding[]> => {
  const groups = new Map<string, LocatedFinding[]>()
  for (const finding of findings) {
    if (finding.severity === "inconclusive" || !isAutofixableRule(finding.code)) continue
    const match = /^(.+?):(\d+)(?::(\d+))?$/.exec(finding.location)
    if (!match) continue
    const line = Number(match[2])
    const embeddedColumn = match[3] === undefined ? undefined : Number(match[3])
    const column = finding.column ?? embeddedColumn
    if (!positiveInteger(line) || (column !== undefined && !positiveInteger(column))) continue
    if (finding.column !== undefined && embeddedColumn !== undefined && finding.column !== embeddedColumn) continue
    const file = sourcePathInBase(base, match[1]!) ?? sourcePathInBase(canonicalBase, match[1]!)
    if (file === undefined) continue
    const located: LocatedFinding = { finding, site: { line, ...(column !== undefined ? { column } : {}) } }
    const group = groups.get(file) ?? []
    group.push(located)
    groups.set(file, group)
  }
  return groups
}

const collectPlans = async (ctx: FixContext, findings: readonly LocatedFinding[]): Promise<FixPlan[]> => {
  const plans: FixPlan[] = []
  for (const { finding, site } of findings) {
    const handler = RULE_HANDLERS.get(finding.code)
    const edits = (await handler?.(ctx, site, finding)) ?? []
    if (edits.length > 0) plans.push({ code: finding.code, edits, key: autofixFindingKey(finding) })
  }
  return plans
}

interface FileResult {
  readonly count: number
  readonly diffs: readonly AutofixDiff[]
  readonly keys: readonly string[]
}

const applyFile = async (ts: TsModule, root: string, file: string, findings: readonly LocatedFinding[], opts: AutofixOptions): Promise<FileResult | undefined> => {
  const path = join(root, file)
  const relativePath = file.split(sep).join("/")
  const checkedSource = opts.sources?.get(relativePath)
  if (opts.sources !== undefined && checkedSource === undefined) return undefined
  const snapshot = readSourceSnapshot(path)
  if (snapshot === undefined || (checkedSource !== undefined && checkedSource !== snapshot.source)) return undefined
  const program = await createDataflowProgram(ts, [{ path: relativePath, code: snapshot.source }])
  const sf = program.getSourceFile(relativePath)
  if (sf === undefined || hasParseErrors(sf)) return undefined
  const ctx = { ts, sf, program, allowedOrigins: opts.allowedOrigins ?? [] }
  const { edits, keys } = composeEdits(snapshot.source, await collectPlans(ctx, findings))
  if (edits.length === 0) return undefined
  const next = applyTextEdits(snapshot.source, edits)
  if (next === snapshot.source || (await hasSyntaxErrors(ts, path, next))) return undefined
  if (opts.dryRun !== true && !replaceSource(path, snapshot, next)) return undefined
  return { count: edits.length, diffs: previewEdits(relativePath, snapshot.source, edits), keys }
}

/** Apply supported findings, or report their edits without writing when dryRun is enabled. */
export const applyAutofixes = async (findings: readonly ReceiptFinding[], opts: AutofixOptions): Promise<AutofixResult> => {
  const base = resolve(opts.baseDir)
  const canonical = canonicalDirectory(base)
  const ts = await loadTypeScript()
  const fixableKeys = new Set<string>()
  if (canonical === undefined || ts === undefined) return { appliedCount: 0, fixedFiles: [], diffs: [], fixableKeys }
  const groups = groupFindings(base, canonical, findings)
  const diffs: AutofixDiff[] = []
  const fixedFiles: string[] = []
  let appliedCount = 0
  for (const [file, group] of [...groups].sort(([a], [b]) => a.localeCompare(b))) {
    const result = await applyFile(ts, canonical, file, group, opts)
    if (result === undefined) continue
    appliedCount += result.count
    diffs.push(...result.diffs)
    fixedFiles.push(file.split(sep).join("/"))
    for (const key of result.keys) fixableKeys.add(key)
  }
  return { appliedCount, fixedFiles, diffs, fixableKeys }
}
