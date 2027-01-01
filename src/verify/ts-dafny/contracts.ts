// Parser for LemmaScript //@ directives and @screenproof-* JSDoc contract tags.
import type { TsModule, TsNode, TsSourceFile } from "./../ast-utils"
import type { ContractDirective, ContractFinding, ContractKind } from "./types"

const VALID_DIRECTIVES = new Set<ContractKind>([
  "requires",
  "ensures",
  "invariant",
  "decreases",
  "assert",
  "type",
  "declare-type",
  "ghost",
  "extern",
  "skip",
  "verify",
  "option",
  "backend",
  "assume",
])

const SLASH_AT_RE = /^\s*\/\/@\s*([a-z-]+)(?:\s+(.*))?$/
const JSDOC_TAG_RE = /@screenproof-(requires|ensures|invariant|decreases|assert|type|declare-type|ghost|extern|skip|verify|option|backend|assume)\b([^\r\n*]*)/g

export interface ParsedContracts {
  readonly directives: readonly ContractDirective[]
  readonly findings: readonly ContractFinding[]
  readonly readSet: Set<ContractDirective>
  readonly forNodeLeading: (node: TsNode) => readonly ContractDirective[]
  readonly forBlockStart: (block: import("typescript").Block) => readonly ContractDirective[]
  readonly forStatementInline: (node: TsNode) => readonly ContractDirective[]
  readonly markRead: (items: readonly ContractDirective[]) => void
  readonly getUnreadFindings: (filePath: string) => readonly ContractFinding[]
}

const buildDirective = (sf: TsSourceFile, kind: ContractKind, rawExpr: string, pos: number, end: number, source: "slash-at" | "jsdoc", raw: string): ContractDirective => {
  const lc = sf.getLineAndCharacterOfPosition(pos)
  const expr = rawExpr.trim()
  let varName: string | undefined
  let typeName: string | undefined
  let reason: string | undefined
  if (kind === "type") {
    const parts = expr.split(/\s+/)
    varName = parts[0]
    typeName = parts[1]
  } else if (kind === "declare-type") {
    typeName = expr.split(/\s+/)[0]
  } else if (kind === "extern") {
    reason = expr.length > 0 ? expr : "external contract boundary"
  }
  return {
    kind,
    expr,
    line: lc.line + 1,
    column: lc.character + 1,
    pos,
    end,
    source,
    raw,
    ...(varName !== undefined ? { varName } : {}),
    ...(typeName !== undefined ? { typeName } : {}),
    ...(reason !== undefined ? { reason } : {}),
  }
}

const parseDirectiveLine = (sf: TsSourceFile, text: string, pos: number, end: number, findings: ContractFinding[]): ContractDirective | undefined => {
  const m = SLASH_AT_RE.exec(text)
  if (m === null) {
    const lc = sf.getLineAndCharacterOfPosition(pos)
    findings.push({
      ruleId: "ts/contract-unread-annotation",
      severity: "warning",
      message: `Unrecognized //@ directive syntax: ${text.trim()}`,
      filePath: sf.fileName,
      line: lc.line + 1,
      column: lc.character + 1,
    })
    return undefined
  }
  const rawKind = m[1] ?? ""
  const rest = (m[2] ?? "").trim()
  if (!VALID_DIRECTIVES.has(rawKind as ContractKind)) {
    const lc = sf.getLineAndCharacterOfPosition(pos)
    findings.push({
      ruleId: "ts/contract-unread-annotation",
      severity: "warning",
      message: `Unknown //@ directive "${rawKind}"`,
      filePath: sf.fileName,
      line: lc.line + 1,
      column: lc.character + 1,
    })
    return undefined
  }
  const kind = rawKind as ContractKind
  const directive = buildDirective(sf, kind, rest, pos, end, "slash-at", text.trim())
  if (kind === "assume") {
    findings.push({
      ruleId: "ts/contract-assume-forbidden",
      severity: "error",
      message: "Forbidden //@ assume directive: prove the property instead of assuming it.",
      filePath: sf.fileName,
      line: directive.line,
      column: directive.column,
    })
  }
  return directive
}

const parseJsdocComment = (sf: TsSourceFile, text: string, pos: number, findings: ContractFinding[]): readonly ContractDirective[] => {
  const out: ContractDirective[] = []
  JSDOC_TAG_RE.lastIndex = 0
  let m: RegExpExecArray | null
  while ((m = JSDOC_TAG_RE.exec(text)) !== null) {
    const kind = m[1] as ContractKind
    const expr = (m[2] ?? "").replace(/\*\/\s*$/, "").trim()
    const startOffset = pos + m.index
    const directive = buildDirective(sf, kind, expr, startOffset, startOffset + m[0].length, "jsdoc", m[0].trim())
    if (kind === "assume") {
      findings.push({
        ruleId: "ts/contract-assume-forbidden",
        severity: "error",
        message: "Forbidden @screenproof-assume tag: prove the property instead of assuming it.",
        filePath: sf.fileName,
        line: directive.line,
        column: directive.column,
      })
    }
    out.push(directive)
  }
  return out
}

const collectLiteralSpans = (ts: TsModule, sf: TsSourceFile): readonly (readonly [number, number])[] => {
  const spans: (readonly [number, number])[] = []
  const visit = (n: TsNode): void => {
    if (
      ts.isStringLiteral(n) ||
      ts.isNoSubstitutionTemplateLiteral(n) ||
      ts.isTemplateHead(n) ||
      ts.isTemplateMiddle(n) ||
      ts.isTemplateTail(n) ||
      ts.isRegularExpressionLiteral(n)
    ) {
      spans.push([n.getStart(sf), n.getEnd()])
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return spans
}

const isInSpan = (pos: number, spans: readonly (readonly [number, number])[]): boolean => spans.some(([s, e]) => pos >= s && pos < e)

const scanComments = (ts: TsModule, sf: TsSourceFile, findings: ContractFinding[]): readonly ContractDirective[] => {
  const directives: ContractDirective[] = []
  const seenPos = new Set<number>()
  const text = sf.text
  const literalSpans = collectLiteralSpans(ts, sf)

  let offset = 0
  while (offset < text.length) {
    const nl = text.indexOf("\n", offset)
    const lineEnd = nl === -1 ? text.length : nl
    const line = text.slice(offset, lineEnd)
    const m = /^\s*\/\/@/.exec(line)
    if (m !== null) {
      const pos = offset + line.indexOf("//@")
      if (!seenPos.has(pos) && !isInSpan(pos, literalSpans)) {
        seenPos.add(pos)
        const d = parseDirectiveLine(sf, line.slice(line.indexOf("//@")), pos, lineEnd, findings)
        if (d !== undefined) directives.push(d)
      }
    }
    offset = lineEnd + 1
  }

  let jsdocStart = text.indexOf("/**")
  while (jsdocStart !== -1) {
    const jsdocEnd = text.indexOf("*/", jsdocStart + 3)
    const endPos = jsdocEnd === -1 ? text.length : jsdocEnd + 2
    if (!seenPos.has(jsdocStart) && !isInSpan(jsdocStart, literalSpans)) {
      const raw = text.slice(jsdocStart, endPos)
      if (raw.includes("@screenproof-")) {
        seenPos.add(jsdocStart)
        directives.push(...parseJsdocComment(sf, raw, jsdocStart, findings))
      }
    }
    jsdocStart = text.indexOf("/**", endPos)
  }

  directives.sort((a, b) => a.pos - b.pos)
  return directives
}

const findInRange = (directives: readonly ContractDirective[], start: number, end: number): readonly ContractDirective[] => directives.filter((d) => d.pos >= start && d.pos < end)

/** Parse all LemmaScript `//@` directives and `@screenproof-*` JSDoc tags in a TypeScript source file. */
export const parseContracts = (ts: TsModule, sf: TsSourceFile): ParsedContracts => {
  const findings: ContractFinding[] = []
  const directives = scanComments(ts, sf, findings)
  const readSet = new Set<ContractDirective>()

  const forNodeLeading = (node: TsNode): readonly ContractDirective[] => {
    const start = node.getFullStart()
    const end = node.getStart(sf)
    return findInRange(directives, start, end)
  }

  const forBlockStart = (block: import("typescript").Block): readonly ContractDirective[] => {
    const blockOpen = block.getStart(sf) + 1
    const firstStmt = block.statements[0]
    const searchEnd = firstStmt !== undefined ? firstStmt.getStart(sf) : block.getEnd() - 1
    return findInRange(directives, blockOpen, searchEnd)
  }

  const forStatementInline = (node: TsNode): readonly ContractDirective[] => {
    const start = node.getStart(sf)
    const end = node.getEnd()
    return findInRange(directives, start, end)
  }

  const markRead = (items: readonly ContractDirective[]): void => {
    for (const item of items) readSet.add(item)
  }

  const getUnreadFindings = (filePath: string): readonly ContractFinding[] => {
    const unread: ContractFinding[] = []
    for (const d of directives) {
      if (readSet.has(d) || d.kind === "assume") continue
      unread.push({
        ruleId: "ts/contract-unread-annotation",
        severity: "warning",
        message: `Unread or misplaced annotation "${d.raw}" — attach it to a function, loop, statement, or module header.`,
        filePath,
        line: d.line,
        column: d.column,
      })
    }
    return unread
  }

  return { directives, findings, readSet, forNodeLeading, forBlockStart, forStatementInline, markRead, getUnreadFindings }
}

/** Convenience parser returning directives and findings directly from source text. */
export const parseContractLines = (
  ts: TsModule,
  code: string,
  filePath = "input.ts"
): { readonly directives: readonly ContractDirective[]; readonly findings: readonly ContractFinding[] } => {
  const sf = ts.createSourceFile(filePath, code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)
  const parsed = parseContracts(ts, sf)
  return { directives: parsed.directives, findings: parsed.findings }
}

/** Return true when source text contains any LemmaScript `//@` or `@screenproof-*` contract cue. */
export const hasContractDirective = (code: string): boolean =>
  /^\s*\/\/@\s+[a-z-]+|^\s*(?:\/\*\*|\*)?\s*@screenproof-(?:requires|ensures|invariant|decreases|assert|type|declare-type|ghost|extern|skip|verify|option|backend|assume)\b/m.test(
    code
  )
