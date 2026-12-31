// lemmascript-exempt(io-adapter): Extracts <script> and <script module> blocks from Svelte 5 SFCs with exact line-offset mapping.

export interface SvelteScriptBlock {
  readonly code: string
  readonly startLine: number
  readonly endLine: number
  readonly scriptKind: "ts" | "js"
  readonly isModule: boolean
}

const TOKEN_RE = /(<!--[\s\S]*?-->)|<script\b([^>]*)>([\s\S]*?)<\/script\s*>/gi
const LANG_TS_RE = /\blang\s*=\s*(?:"(?:ts|typescript)"|'(?:ts|typescript)'|(?:ts|typescript)\b)/i
const MODULE_ATTR_RE = /\b(?:module\b|context\s*=\s*(?:"module"|'module'|module\b))/i
const SVELTE_RUNE_MODULE_RE = /\.svelte\.[jt]s$/i
const RUNE_CALL_RE = /\$(?:state|derived|effect)(?:\.(?:raw|frozen|by|pre|root|tracking))?\s*\(/

/** Return true if a project path is a Svelte single-file component (`.svelte`). */
export const isSvelteSfcPath = (path: string): boolean => path.endsWith(".svelte")

/** Return true if a project path is a Svelte runes module (`.svelte.ts` / `.svelte.js`). */
export const isSvelteRuneModulePath = (path: string): boolean => SVELTE_RUNE_MODULE_RE.test(path)

/** Fast substring check for Svelte 5 rune calls (`$state`, `$derived`, `$effect`). */
export const hasSvelteRuneCue = (code: string): boolean => RUNE_CALL_RE.test(code)

const countNewlines = (text: string): number => {
  let count = 0
  for (let i = 0; i < text.length; i += 1) {
    if (text.charCodeAt(i) === 10) count += 1
  }
  return count
}

const buildBlock = (source: string, match: RegExpExecArray): SvelteScriptBlock => {
  const attrs = match[2] ?? ""
  const body = match[3] ?? ""
  const startLine = countNewlines(source.slice(0, match.index + match[0].indexOf(">") + 1)) + 1
  return { code: body, startLine, endLine: startLine + countNewlines(body), scriptKind: LANG_TS_RE.test(attrs) ? "ts" : "js", isModule: MODULE_ATTR_RE.test(attrs) }
}

const parseScriptMatch = (source: string, match: RegExpExecArray): SvelteScriptBlock | undefined => (match[1] !== undefined ? undefined : buildBlock(source, match))

/** Extract all non-commented `<script>` and `<script module>` blocks from a `.svelte` SFC source string. */
export const extractSvelteScripts = (source: string): readonly SvelteScriptBlock[] => {
  const blocks: SvelteScriptBlock[] = []
  TOKEN_RE.lastIndex = 0
  for (let match = TOKEN_RE.exec(source); match !== null; match = TOKEN_RE.exec(source)) {
    const block = parseScriptMatch(source, match)
    if (block !== undefined) blocks.push(block)
  }
  return blocks
}

/** Map a 1-based line inside an extracted script block back to its 1-based line in the original `.svelte` file. */
export const mapScriptLineToSfc = (block: SvelteScriptBlock, scriptLine: number): number => block.startLine + scriptLine - 1
