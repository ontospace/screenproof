// Parser for LemmaScript //@ directives and @screenproof-* JSDoc contract tags.
import { parseSource } from "../../lang/ts/client"
import type { TsModule, TsNode, TsSourceFile } from "./../ast-utils"
import type { ContractDirective, ContractFinding, ContractKind } from "./types"

const VALID_DIRECTIVES = new Set<ContractKind>([
  "requires",
  "ensures",
  "may-throw",
  "throws-iff",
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
const JSDOC_TAG_RE = /(?:^|[\r\n])[ \t]*(?:\*[ \t]*)?@screenproof-([a-z-]+)(?=[\s]|$)/g

export interface ParsedContracts {
  readonly directives: readonly ContractDirective[]
  readonly findings: readonly ContractFinding[]
  readonly readSet: Set<ContractDirective>
  readonly forNodeLeading: (node: TsNode) => readonly ContractDirective[]
  readonly forBlockEnd: (block: import("../../lang/ts").Block) => readonly ContractDirective[]
  readonly forBlockStart: (block: import("../../lang/ts").Block) => readonly ContractDirective[]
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
  // Read the complete expression, including multiplication signs. A new
  // JSDoc tag starts on a fresh line. Only remove the comment delimiters.
  const content = text.slice(3, text.endsWith("*/") ? -2 : undefined)
  for (const m of content.matchAll(JSDOC_TAG_RE)) {
    const kind = m[1] as ContractKind
    if (!VALID_DIRECTIVES.has(kind)) continue
    const start = m.index + m[0].indexOf("@")
    const bodyAt = m.index + m[0].length
    const tail = content.slice(bodyAt)
    const boundary = /(?:\r?\n|\r)[ \t]*(?:\*[ \t]*)?@/.exec(tail)
    const end = bodyAt + (boundary?.index ?? tail.length)
    const expr = content
      .slice(bodyAt, end)
      .replace(/(?:\r?\n|\r)[ \t]*\*?[ \t]*/g, " ")
      .trim()
    const directive = buildDirective(sf, kind, expr, pos + 3 + start, pos + 3 + end, "jsdoc", content.slice(start, end).trim())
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

const scanComments = (ts: TsModule, sf: TsSourceFile, findings: ContractFinding[]): readonly ContractDirective[] => {
  const directives: ContractDirective[] = []
  const text = sf.text
  if (!text.includes("//@") && !text.includes("@screenproof-")) return directives
  // TypeScript identifies the trivia before each token. This also covers the
  // closing brace of an empty block and EOF. Text in a literal, JSX child
  // or larger comment cannot turn into an extra proof obligation.
  const visit = (node: TsNode): void => {
    if (node.kind >= ts.SyntaxKind.FirstJSDocNode && node.kind <= ts.SyntaxKind.LastJSDocNode) return
    if (!ts.isToken(node)) {
      for (const child of node.getChildren(sf)) visit(child)
      return
    }
    if (ts.isJsxText(node)) return
    const start = node.getFullStart()
    const end = node.getStart(sf)
    if (end <= start || !text.slice(start, end).includes("@")) return
    const seen = new Set<number>()
    const consume = ({ pos, end: until, kind }: import("../../lang/ts").CommentRange): void => {
      if (until > end || seen.has(pos)) return
      seen.add(pos)
      const raw = text.slice(pos, until)
      if (kind === ts.SyntaxKind.SingleLineCommentTrivia && raw.startsWith("//@")) {
        const directive = parseDirectiveLine(sf, raw, pos, until, findings)
        if (directive !== undefined) directives.push(directive)
      } else if (raw.startsWith("/**") && raw.includes("@screenproof-")) {
        directives.push(...parseJsdocComment(sf, raw, pos, findings))
      }
    }
    ts.getLeadingCommentRanges(text, start)?.forEach(consume)
    ts.getTrailingCommentRanges(text, start)?.forEach(consume)
  }
  visit(sf)
  return directives.sort((a, b) => a.pos - b.pos)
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

  const forBlockStart = (block: import("../../lang/ts").Block): readonly ContractDirective[] => {
    const blockOpen = block.getStart(sf) + 1
    const firstStmt = block.statements[0]
    const searchEnd = firstStmt !== undefined ? firstStmt.getStart(sf) : block.getEnd() - 1
    return findInRange(directives, blockOpen, searchEnd)
  }

  const forBlockEnd = (block: import("../../lang/ts").Block): readonly ContractDirective[] =>
    findInRange(directives, block.statements.at(-1)?.getEnd() ?? block.getStart(sf) + 1, block.getEnd() - 1)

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

  return { directives, findings, readSet, forNodeLeading, forBlockStart, forBlockEnd, forStatementInline, markRead, getUnreadFindings }
}

/** Convenience parser returning directives and findings directly from source text. */
export const parseContractLines = async (
  ts: TsModule,
  code: string,
  filePath = "input.ts"
): Promise<{ readonly directives: readonly ContractDirective[]; readonly findings: readonly ContractFinding[] }> => {
  const sf = await parseSource(filePath, code)
  const parsed = parseContracts(ts, sf)
  return { directives: parsed.directives, findings: parsed.findings }
}

/** Return true when source text contains any LemmaScript `//@` or `@screenproof-*` contract cue. */
export const hasContractDirective = (code: string): boolean =>
  /\/\/@\s*[a-z-]+|@screenproof-(?:requires|ensures|invariant|decreases|assert|type|declare-type|ghost|extern|skip|verify|option|backend|assume)\b/m.test(code)
