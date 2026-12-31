// lemmascript-exempt(io-adapter): Extracts <script> and <script setup> blocks from Vue 3 SFC files with exact 1-indexed line offsets.

export type VueScriptLang = "ts" | "tsx" | "js" | "jsx"

export interface VueScriptBlock {
  readonly index: number
  readonly content: string
  readonly isSetup: boolean
  readonly lang: VueScriptLang
  readonly attrs: string
  readonly startOffset: number
  readonly endOffset: number
  readonly startLine: number
  readonly lineOffset: number
}

const SCRIPT_CLOSE_RE = /<\/script\s*>/gi
const LANG_ATTR_RE = /\blang\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s>]+))/i
const SETUP_ATTR_RE = /(?:^|\s)setup(?:\s|=|$)/i
const SRC_ATTR_RE = /(?:^|\s)src\s*=/i

const countNewlines = (text: string, endExclusive: number): number => {
  let count = 0
  for (let i = 0; i < endExclusive; i += 1) {
    if (text.charCodeAt(i) === 10) count += 1
  }
  return count
}

const LANG_MAP: Readonly<Record<string, VueScriptLang>> = { ts: "ts", mts: "ts", cts: "ts", tsx: "tsx", jsx: "jsx" }

const normalizeLang = (raw: string | undefined): VueScriptLang => LANG_MAP[(raw ?? "").trim().toLowerCase()] ?? "js"

const parseLangAttr = (attrs: string): VueScriptLang => {
  const match = LANG_ATTR_RE.exec(attrs)
  return normalizeLang(match?.[1] ?? match?.[2] ?? match?.[3])
}

const isTagBoundary = (ch: string | undefined): boolean => ch === undefined || /[\s/>]/.test(ch)

const matchesScriptOpen = (source: string, idx: number): boolean => source.slice(idx, idx + 7).toLowerCase() === "<script" && isTagBoundary(source[idx + 7])

const isQuote = (ch: string): boolean => ch === '"' || ch === "'"

const nextQuoteState = (quote: string, ch: string): string => {
  if (quote.length > 0) return ch === quote ? "" : quote
  return isQuote(ch) ? ch : ""
}

const isTagClose = (quote: string, ch: string): boolean => quote.length === 0 && ch === ">"

const findTagEnd = (source: string, from: number): number => {
  let quote = ""
  for (let i = from; i < source.length; i += 1) {
    const ch = source[i] ?? ""
    if (isTagClose(quote, ch)) return i
    quote = nextQuoteState(quote, ch)
  }
  return -1
}

const skipHtmlComment = (source: string, idx: number): number => {
  const end = source.indexOf("-->", idx + 4)
  return end >= 0 ? end + 3 : source.length
}

const buildBlock = (source: string, index: number, attrs: string, contentStart: number, contentEnd: number): VueScriptBlock => {
  const startLine = countNewlines(source, contentStart) + 1
  return {
    index,
    content: source.slice(contentStart, contentEnd),
    isSetup: SETUP_ATTR_RE.test(attrs),
    lang: parseLangAttr(attrs),
    attrs: attrs.trim(),
    startOffset: contentStart,
    endOffset: contentEnd,
    startLine,
    lineOffset: startLine - 1,
  }
}

const findCloseEnd = (source: string, from: number): { readonly contentEnd: number; readonly nextIndex: number } | undefined => {
  SCRIPT_CLOSE_RE.lastIndex = from
  const close = SCRIPT_CLOSE_RE.exec(source)
  if (close === null) return undefined
  return { contentEnd: close.index, nextIndex: close.index + close[0].length }
}

const maybePushBlock = (source: string, attrs: string, start: number, end: number, blocks: VueScriptBlock[]): void => {
  if (!SRC_ATTR_RE.test(attrs)) blocks.push(buildBlock(source, blocks.length, attrs, start, end))
}

const parseScriptAt = (source: string, idx: number, blocks: VueScriptBlock[]): number => {
  const tagEnd = findTagEnd(source, idx + 7)
  if (tagEnd < 0) return source.length
  const attrs = source.slice(idx + 7, tagEnd)
  if (attrs.trimEnd().endsWith("/")) return tagEnd + 1
  const closed = findCloseEnd(source, tagEnd + 1)
  if (closed === undefined) return source.length
  maybePushBlock(source, attrs, tagEnd + 1, closed.contentEnd, blocks)
  return closed.nextIndex
}

/** Extract all inline `<script>` and `<script setup>` blocks from a Vue SFC with exact 1-indexed line offsets. */
export const extractVueScriptBlocks = (source: string): readonly VueScriptBlock[] => {
  const blocks: VueScriptBlock[] = []
  let i = 0
  while (i < source.length) {
    if (source.startsWith("<!--", i)) {
      i = skipHtmlComment(source, i)
      continue
    }
    if (matchesScriptOpen(source, i)) {
      i = parseScriptAt(source, i, blocks)
      continue
    }
    i += 1
  }
  return blocks
}

/** Map a 1-indexed line number from an extracted script block back to the original `.vue` file line. */
export const mapSfcLine = (block: VueScriptBlock, astLine: number): number => astLine + block.lineOffset

/** Build a synthetic TypeScript/JavaScript path for AST parsing of an extracted SFC script block. */
export const syntheticSfcPath = (vuePath: string, block: VueScriptBlock): string => `${vuePath}.__script${block.index}.${block.lang}`
