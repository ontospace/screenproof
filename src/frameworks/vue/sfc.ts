// Script blocks of Vue 3 SFC files with exact 1-indexed line offsets, as @vue/compiler-sfc reads them.
import { parseVueSfc, type VueSfcScript } from "../../lang/vue/parse"
import { SfcRejectedError } from "../../lang/vue/project-package"

export type VueScriptLang = "ts" | "tsx" | "js" | "jsx"

export interface VueScriptBlock extends VueSfcScript {
  readonly index: number
  readonly lang: VueScriptLang
  readonly lineOffset: number
}

const LANG_MAP: Readonly<Record<string, VueScriptLang>> = { ts: "ts", mts: "ts", cts: "ts", tsx: "tsx", jsx: "jsx" }

const scriptLang = (raw: string | true | undefined): VueScriptLang => (typeof raw === "string" ? LANG_MAP[raw.trim().toLowerCase()] : undefined) ?? "js"

/** Read all inline `<script>` and `<script setup>` blocks of a Vue SFC. Throws SfcRejectedError when the compiler rejects the file. */
export const extractVueScriptBlocks = (source: string, filename = "anonymous.vue", root?: string): readonly VueScriptBlock[] => {
  const { sfc, rejected } = parseVueSfc(source, filename, root)
  if (rejected) throw new SfcRejectedError(rejected)
  return sfc.scripts.map((script, index) => ({ ...script, index, lang: scriptLang(script.attrs["lang"]), lineOffset: script.startLine - 1 }))
}

/** Map a 1-indexed line number from an extracted script block back to the original `.vue` file line. */
export const mapSfcLine = (block: VueScriptBlock, astLine: number): number => astLine + block.lineOffset

/** Build a synthetic TypeScript/JavaScript path for AST parsing of an extracted SFC script block. */
export const syntheticSfcPath = (vuePath: string, block: VueScriptBlock): string => `${vuePath}.__script${block.index}.${block.lang}`
