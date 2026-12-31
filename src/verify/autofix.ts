// lemmascript-exempt(io-adapter): Conservative, TypeScript-AST-backed auto-fix engine with syntax validation, dry-run diff preview, and atomic writes.
import { existsSync, readFileSync, renameSync, writeFileSync } from "node:fs"
import { dirname, isAbsolute, join, relative, resolve } from "node:path"
import type { ReceiptFinding } from "../receipt"
import { parseSourceFile } from "./ast-utils"
import { applyTextEdits, dedupeNonOverlappingEdits, editLinePreview, hasSyntaxErrors, loadTypeScriptSync, type FixContext, type TextEdit } from "./autofix-ast"
import { fixAllTargetBlank, fixButtonTypeAtLine, fixNonPassiveScrollListener, fixTargetBlankAtLine } from "./autofix-rules-dom"
import { fixAsyncUnmountRaceAtLine, fixLostUpdatesAtLine, fixStrictModeIdempotencyAtLine } from "./autofix-rules-react"
import { fixNegativeTotalAtLine, fixPostMessageOriginAtLine, fixProtoClobberAtLine } from "./autofix-rules-security"

export interface AutofixDiff {
  readonly file: string
  readonly line: number
  readonly code: string
  readonly before: string
  readonly after: string
}

export interface AutofixResult {
  readonly appliedCount: number
  readonly fixedFiles: readonly string[]
  readonly diffs: readonly AutofixDiff[]
}

export interface AutofixOptions {
  readonly baseDir: string
  readonly dryRun?: boolean
}

type RuleHandler = (ctx: FixContext, line: number, code: string) => TextEdit[]

const asList = (edit: TextEdit | undefined): TextEdit[] => (edit === undefined ? [] : [edit])
const fixTargetAndButton: RuleHandler = (ctx, line, code) => [...asList(fixTargetBlankAtLine(ctx, line, code)), ...asList(fixButtonTypeAtLine(ctx, line, code))]
const fixButtonOnly: RuleHandler = (ctx, line, code) => asList(fixButtonTypeAtLine(ctx, line, code))

const RULE_HANDLERS = new Map<string, RuleHandler>([
  ["deep/jank/non-passive-scroll-listener", (ctx, line, code) => asList(fixNonPassiveScrollListener(ctx, line, code))],
  ["react/lost-updates", fixLostUpdatesAtLine],
  ["react/async-unmount-race", fixAsyncUnmountRaceAtLine],
  ["react/strict-mode-idempotency", fixStrictModeIdempotencyAtLine],
  ["core/postmessage-sandbox", (ctx, line, code) => asList(fixPostMessageOriginAtLine(ctx, line, code))],
  ["core/proto-clobber", (ctx, line, code) => asList(fixProtoClobberAtLine(ctx, line, code))],
  ["deep/systems/financial-negative-total", (ctx, line, code) => asList(fixNegativeTotalAtLine(ctx, line, code))],
  ["security/noopener", fixTargetAndButton],
  ["jsx-audit/target-blank", fixTargetAndButton],
  ["non-control-click", fixTargetAndButton],
  ["a11y/button-type", fixButtonOnly],
  ["a11y/missing-button-type", fixButtonOnly],
  ["jsx-audit/button-type", fixButtonOnly],
  ["jsx-audit/missing-button-type", fixButtonOnly],
  ["button-type", fixButtonOnly],
  ["missing-button-type", fixButtonOnly],
])

const validLine = (raw: string): number | undefined => {
  const ln = Number(raw)
  return Number.isInteger(ln) && ln >= 1 ? ln : undefined
}

const parseLoc = (raw: string): { readonly file: string; readonly line: number | undefined } => {
  const m = /^(.*?):(\d+)(?::\d+)?$/.exec(raw)
  if (!m) return { file: raw, line: undefined }
  return { file: m[1] ?? raw, line: validLine(m[2] ?? "") }
}

const writeFileAtomic = (absPath: string, content: string): void => {
  const tmp = join(dirname(absPath), `.screenproof-fix.${process.pid}.${Date.now()}.tmp`)
  writeFileSync(tmp, content, "utf8")
  renameSync(tmp, absPath)
}

const collectEditsForFinding = (ctx: FixContext, line: number, code: string): TextEdit[] => {
  const handler = RULE_HANDLERS.get(code)
  return handler === undefined ? [] : handler(ctx, line, code)
}

const groupFindingsByFile = (findings: readonly ReceiptFinding[]): Map<string, ReceiptFinding[]> => {
  const byFile = new Map<string, ReceiptFinding[]>()
  for (const f of findings) {
    const loc = parseLoc(f.location)
    if (/^https?:\/\//.test(loc.file)) continue
    const list = byFile.get(loc.file) ?? []
    list.push(f)
    byFile.set(loc.file, list)
  }
  return byFile
}

const readFileSafe = (absPath: string): string | undefined => {
  if (!existsSync(absPath)) return undefined
  try {
    return readFileSync(absPath, "utf8")
  } catch {
    return undefined
  }
}

const isInsideBase = (baseAbs: string, absPath: string): boolean => {
  const relFromBase = relative(baseAbs, absPath)
  return !relFromBase.startsWith("..") && !isAbsolute(relFromBase)
}

const TARGET_BLANK_CODES = new Set(["security/noopener", "jsx-audit/target-blank"])

const collectFileEdits = (ctx: FixContext, relFile: string, fileFindings: readonly ReceiptFinding[]): TextEdit[] => {
  const sorted = [...fileFindings].sort((a, b) => (parseLoc(b.location).line ?? 0) - (parseLoc(a.location).line ?? 0))
  const edits: TextEdit[] = []
  for (const f of sorted) {
    const ln = parseLoc(f.location).line
    if (ln !== undefined) edits.push(...collectEditsForFinding(ctx, ln, f.code))
  }
  const hasTargetBlankFinding = fileFindings.some((f) => TARGET_BLANK_CODES.has(f.code))
  if (hasTargetBlankFinding && /\.(?:tsx|jsx)$/i.test(relFile)) edits.push(...fixAllTargetBlank(ctx, "security/noopener"))
  return dedupeNonOverlappingEdits(edits)
}

const formatEditDiffs = (relFile: string, raw: string, edits: readonly TextEdit[]): AutofixDiff[] =>
  edits.map((edit) => {
    const preview = editLinePreview(raw, edit)
    return { file: relFile, line: edit.line, code: edit.code, before: preview.before, after: preview.after }
  })

const commitFileEdits = (ts: NonNullable<ReturnType<typeof loadTypeScriptSync>>, absPath: string, raw: string, edits: readonly TextEdit[], dryRun: boolean): boolean => {
  const next = applyTextEdits(raw, edits)
  if (next === raw || hasSyntaxErrors(ts, absPath, next)) return false
  if (!dryRun) writeFileAtomic(absPath, next)
  return true
}

const loadCleanSource = (
  ts: NonNullable<ReturnType<typeof loadTypeScriptSync>>,
  baseAbs: string,
  relFile: string
): { readonly absPath: string; readonly raw: string } | undefined => {
  const absPath = resolve(baseAbs, relFile)
  if (!isInsideBase(baseAbs, absPath)) return undefined
  const raw = readFileSafe(absPath)
  if (raw === undefined || hasSyntaxErrors(ts, absPath, raw)) return undefined
  return { absPath, raw }
}

const applyFileFixes = (
  ts: NonNullable<ReturnType<typeof loadTypeScriptSync>>,
  baseAbs: string,
  relFile: string,
  fileFindings: readonly ReceiptFinding[],
  dryRun: boolean
): AutofixDiff[] => {
  const loaded = loadCleanSource(ts, baseAbs, relFile)
  if (loaded === undefined) return []
  const ctx: FixContext = { ts, sf: parseSourceFile(ts, loaded.absPath, loaded.raw), code: loaded.raw, file: relFile }
  const edits = collectFileEdits(ctx, relFile, fileFindings)
  if (edits.length === 0) return []
  return commitFileEdits(ts, loaded.absPath, loaded.raw, edits, dryRun) ? formatEditDiffs(relFile, loaded.raw, edits) : []
}

/** Return true when `ruleId` has a registered safe AST auto-fix handler. */
export const isAutofixableRule = (ruleId: string): boolean => RULE_HANDLERS.has(ruleId)

const groupDiffsByFile = (diffs: readonly AutofixDiff[]): Map<string, AutofixDiff[]> => {
  const byFile = new Map<string, AutofixDiff[]>()
  for (const d of diffs) {
    const list = byFile.get(d.file) ?? []
    list.push(d)
    byFile.set(d.file, list)
  }
  return byFile
}

/** Format proposed or applied autofixes as a unified diff. */
export const formatUnifiedAutofixDiff = (diffs: readonly AutofixDiff[]): string => {
  if (diffs.length === 0) return ""
  const sorted = [...groupDiffsByFile(diffs).entries()].sort((a, b) => a[0].localeCompare(b[0]))
  const chunks = sorted.flatMap(([file, items]) => [`--- a/${file}`, `+++ b/${file}`, ...items.flatMap(formatDiffHunk)])
  return `${chunks.join("\n")}\n`
}

const formatDiffHunk = (d: AutofixDiff): string[] => {
  const beforeLines = d.before.split(/\r?\n/)
  const afterLines = d.after.split(/\r?\n/)
  const header = `@@ -${d.line},${beforeLines.length} +${d.line},${afterLines.length} @@ [${d.code}]`
  return [header, ...beforeLines.map((l) => `-${l}`), ...afterLines.map((l) => `+${l}`)]
}

/**
 * Apply conservative, semantics-preserving, TypeScript-AST-backed auto-fixes for supported findings.
 * Skips unsafe/ambiguous sites and files with syntax errors; validates zero parse diagnostics after edits.
 */
export const applyAutofixes = (findings: readonly ReceiptFinding[], opts: AutofixOptions): AutofixResult => {
  const ts = loadTypeScriptSync()
  if (ts === undefined) return { appliedCount: 0, fixedFiles: [], diffs: [] }
  const byFile = groupFindingsByFile(findings)
  const diffs: AutofixDiff[] = []
  const fixedFiles: string[] = []
  const baseAbs = resolve(opts.baseDir)
  for (const [relFile, fileFindings] of [...byFile.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
    const fileDiffs = applyFileFixes(ts, baseAbs, relFile, fileFindings, opts.dryRun === true)
    if (fileDiffs.length > 0) fixedFiles.push(relFile)
    diffs.push(...fileDiffs)
  }
  return { appliedCount: diffs.length, fixedFiles, diffs }
}
