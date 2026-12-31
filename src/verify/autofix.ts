// lemmascript-exempt(io-adapter): Conservative, semantics-preserving auto-fix engine with dry-run diff preview and atomic writes.
import { existsSync, readFileSync, renameSync, writeFileSync } from "node:fs"
import { dirname, isAbsolute, join, relative, resolve } from "node:path"
import type { ReceiptFinding } from "../receipt"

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

const parseLoc = (raw: string): { readonly file: string; readonly line: number | undefined } => {
  const m = /^(.*?):(\d+)(?::\d+)?$/.exec(raw)
  if (!m) return { file: raw, line: undefined }
  const ln = Number(m[2])
  return { file: m[1] ?? raw, line: Number.isInteger(ln) && ln >= 1 ? ln : undefined }
}

const writeFileAtomic = (absPath: string, content: string): void => {
  const tmp = join(dirname(absPath), `.screenproof-fix.${process.pid}.${Date.now()}.tmp`)
  writeFileSync(tmp, content, "utf8")
  renameSync(tmp, absPath)
}

const hasPreventDefaultInWindow = (lines: readonly string[], lineIdx: number): boolean => {
  const end = Math.min(lines.length, lineIdx + 12)
  const chunk = lines.slice(lineIdx, end).join("\n")
  return /\bpreventDefault\s*\(/.test(chunk)
}

const fixNonPassiveScroll = (lines: readonly string[], lineIdx: number): string | undefined => {
  const line = lines[lineIdx]
  if (line === undefined) return undefined
  if (!/\baddEventListener\s*\(\s*["'](?:scroll|wheel|touchstart|touchmove)["']/.test(line)) return undefined
  if (/\bpassive\s*:/.test(line)) return undefined
  if (hasPreventDefaultInWindow(lines, lineIdx)) return undefined

  // Case 1: existing options object literal as 3rd arg: addEventListener("scroll", fn, { capture: true })
  const objRe = /(addEventListener\s*\(\s*["'](?:scroll|wheel|touchstart|touchmove)["']\s*,\s*[^,]+,\s*\{)([^}]*)\}/
  const objMatch = objRe.exec(line)
  if (objMatch) {
    const inner = objMatch[2]?.trim() ?? ""
    const replacement = inner.length > 0 ? `${objMatch[1]} ${inner}, passive: true }` : `${objMatch[1]} passive: true }`
    return line.replace(objRe, replacement)
  }

  // Case 2: 2-arg call ending with `)` on the same line: addEventListener("scroll", fn)
  const twoArgRe = /(addEventListener\s*\(\s*["'](?:scroll|wheel|touchstart|touchmove)["']\s*,\s*[^,()]+(?:\([^)]*\))?)\s*\)/
  if (twoArgRe.test(line)) {
    return line.replace(twoArgRe, "$1, { passive: true })")
  }
  return undefined
}

const fixBlankTargetRel = (line: string): string | undefined => {
  if (!/<a\b/.test(line)) return undefined
  if (!/\btarget\s*=\s*["']_blank["']/.test(line)) return undefined
  if (/\brel\s*=/.test(line)) return undefined
  return line.replace(/(\btarget\s*=\s*["']_blank["'])/, '$1 rel="noopener noreferrer"')
}

const fixLostUpdate = (line: string): string | undefined => {
  // Matches setFoo(foo + delta) or setFoo(foo - delta) where setter name corresponds to identifier.
  const re = /\b(set([A-Z][A-Za-z0-9_]*))\s*\(\s*([a-z][A-Za-z0-9_]*)\s*([+-])\s*([^(),;]+)\s*\)/
  const m = re.exec(line)
  if (!m) return undefined
  const setter = m[1]!
  const stem = m[2]!
  const stateVar = m[3]!
  const op = m[4]!
  const rhs = m[5]!.trim()
  const expectedState = stem.charAt(0).toLowerCase() + stem.slice(1)
  if (stateVar !== expectedState) return undefined
  if (rhs.length === 0) return undefined
  const nextCall = `${setter}((prev) => prev ${op} ${rhs})`
  return line.slice(0, m.index) + nextCall + line.slice(m.index + m[0].length)
}

const tryFixLine = (lines: readonly string[], lineIdx: number, code: string): string | undefined => {
  const line = lines[lineIdx]
  if (line === undefined) return undefined
  if (code === "deep/jank/non-passive-scroll-listener") return fixNonPassiveScroll(lines, lineIdx)
  if (code === "react/lost-updates") return fixLostUpdate(line)
  if (code === "security/noopener" || code === "jsx-audit/target-blank" || code === "non-control-click") {
    return fixBlankTargetRel(line)
  }
  return undefined
}

/**
 * Apply conservative, semantics-preserving auto-fixes for supported findings.
 * Also scans flagged files for `<a target="_blank">` missing `rel="noopener noreferrer"`.
 */
export const applyAutofixes = (findings: readonly ReceiptFinding[], opts: AutofixOptions): AutofixResult => {
  const byFile = new Map<string, ReceiptFinding[]>()
  for (const f of findings) {
    const loc = parseLoc(f.location)
    if (/^https?:\/\//.test(loc.file)) continue
    const list = byFile.get(loc.file) ?? []
    list.push(f)
    byFile.set(loc.file, list)
  }

  const diffs: AutofixDiff[] = []
  const fixedFiles: string[] = []

  const baseAbs = resolve(opts.baseDir)
  for (const [relFile, fileFindings] of [...byFile.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
    const absPath = resolve(baseAbs, relFile)
    const relFromBase = relative(baseAbs, absPath)
    if (relFromBase.startsWith("..") || isAbsolute(relFromBase)) continue
    if (!existsSync(absPath)) continue
    let raw: string
    try {
      raw = readFileSync(absPath, "utf8")
    } catch {
      continue
    }
    const eol = raw.includes("\r\n") ? "\r\n" : "\n"
    const lines = raw.split(/\r?\n/)
    const modifiedLines = new Set<number>()
    let fileChanged = false

    const sorted = [...fileFindings].sort((a, b) => (parseLoc(b.location).line ?? 0) - (parseLoc(a.location).line ?? 0))
    for (const f of sorted) {
      const ln = parseLoc(f.location).line
      if (ln === undefined || ln < 1 || ln > lines.length) continue
      const idx = ln - 1
      if (modifiedLines.has(idx)) continue
      const before = lines[idx] ?? ""
      const after = tryFixLine(lines, idx, f.code)
      if (after !== undefined && after !== before) {
        lines[idx] = after
        modifiedLines.add(idx)
        fileChanged = true
        diffs.push({ file: relFile, line: ln, code: f.code, before, after })
      }
    }

    // Also conservatively add rel="noopener noreferrer" on <a ... target="_blank"> missing rel in JSX/TSX files.
    if (/\.(?:tsx|jsx)$/i.test(relFile)) {
      for (let idx = 0; idx < lines.length; idx += 1) {
        if (modifiedLines.has(idx)) continue
        const before = lines[idx] ?? ""
        const after = fixBlankTargetRel(before)
        if (after !== undefined && after !== before) {
          lines[idx] = after
          modifiedLines.add(idx)
          fileChanged = true
          diffs.push({ file: relFile, line: idx + 1, code: "security/noopener", before, after })
        }
      }
    }

    if (fileChanged) {
      fixedFiles.push(relFile)
      if (!opts.dryRun) {
        writeFileAtomic(absPath, lines.join(eol))
      }
    }
  }

  return { appliedCount: diffs.length, fixedFiles, diffs }
}
