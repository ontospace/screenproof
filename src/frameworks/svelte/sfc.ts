// Script blocks of Svelte 5 components with exact line mapping, as svelte/compiler reads them.
import { parseSvelteSfc, type SvelteSfcResult } from "../../lang/svelte/parse"
import { SfcRejectedError } from "../../lang/vue/project-package"

export interface SvelteScriptBlock {
  readonly code: string
  readonly startLine: number
  readonly endLine: number
  readonly scriptKind: "ts" | "js"
  readonly isModule: boolean
}

const SVELTE_RUNE_MODULE_RE = /\.svelte\.[jt]s$/i
const RUNE_CALL_RE = /\$(?:state|derived|effect)(?:\.(?:raw|frozen|by|pre|root|tracking))?\s*\(/

/** Return true if a project path is a Svelte single-file component (`.svelte`). */
export const isSvelteSfcPath = (path: string): boolean => path.endsWith(".svelte")

/** Return true if a project path is a Svelte runes module (`.svelte.ts` / `.svelte.js`). */
export const isSvelteRuneModulePath = (path: string): boolean => SVELTE_RUNE_MODULE_RE.test(path)

/** Fast substring check for Svelte 5 rune calls (`$state`, `$derived`, `$effect`). */
export const hasSvelteRuneCue = (code: string): boolean => RUNE_CALL_RE.test(code)

/** Read the `<script>` and `<script module>` blocks of a component. Throws SfcRejectedError when the compiler rejects it. */
export const extractSvelteScripts = (source: string, parsed: SvelteSfcResult = parseSvelteSfc(source)): readonly SvelteScriptBlock[] => {
  if (parsed.rejected) throw new SfcRejectedError(parsed.rejected)
  return parsed.sfc.scripts.map(({ content, lang, startLine, isModule }) => ({
    code: content,
    startLine,
    endLine: startLine + content.split("\n").length - 1,
    scriptKind: lang === "ts" || lang === "typescript" ? "ts" : "js",
    isModule,
  }))
}

/** Map a 1-based line inside an extracted script block back to its 1-based line in the original `.svelte` file. */
export const mapScriptLineToSfc = (block: SvelteScriptBlock, scriptLine: number): number => block.startLine + scriptLine - 1
