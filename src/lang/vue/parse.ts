// Vue single-file component front end. @vue/compiler-sfc supplies every block and its source position.
import { loadProjectPackage, type SfcRejection, type SfcStyleBlock } from "./project-package"

type VueCompiler = typeof import("@vue/compiler-sfc")
type Block = import("@vue/compiler-sfc").SFCBlock

export interface VueSfcScript {
  readonly content: string
  readonly attrs: Readonly<Record<string, string | true>>
  readonly isSetup: boolean
  readonly startOffset: number
  readonly endOffset: number
  readonly startLine: number
}

export interface VueStyleBlock extends SfcStyleBlock {
  readonly scoped: boolean
  /** Path of an external stylesheet, when the block has a src attribute. */
  readonly src?: string
}

export interface VueSfc {
  readonly scripts: readonly VueSfcScript[]
  readonly styles: readonly VueStyleBlock[]
  /** The element tree of the template. Positions count from the start of the file. */
  readonly template?: import("@vue/compiler-sfc").SFCTemplateBlock["ast"]
}

export type VueSfcResult = { readonly sfc: VueSfc; readonly rejected?: undefined } | { readonly sfc?: undefined; readonly rejected: SfcRejection }

const position = (block: Block) => ({ startOffset: block.loc.start.offset, startLine: block.loc.start.line })

/** Parse one `.vue` file with the project's Vue 3 compiler. */
export const parseVueSfc = (source: string, filename: string, root?: string): VueSfcResult => {
  const compiler = loadProjectPackage<VueCompiler>(["@vue/compiler-sfc", "vue/compiler-sfc"], root, (module) => module.version.startsWith("3."))
  if (compiler === undefined) return { rejected: { reason: "The Vue compiler is unavailable, so this component was not read.", line: 1 } }
  const { descriptor, errors } = compiler.parse(source, { filename, sourceMap: false, ignoreEmpty: false })
  const error = errors[0]
  if (error !== undefined) {
    const line = "loc" in error ? error.loc?.start.line : undefined
    return { rejected: { reason: `The Vue compiler rejected this component: ${error.message}`, line: line ?? 1 } }
  }
  const scripts = [descriptor.script, descriptor.scriptSetup]
    .filter((block) => block !== null)
    .filter((block) => block.src === undefined)
    .map((block) => ({ content: block.content, attrs: block.attrs, isSetup: block === descriptor.scriptSetup, endOffset: block.loc.end.offset, ...position(block) }))
    .sort((a, b) => a.startOffset - b.startOffset)
  const styles = descriptor.styles.map((block) => ({
    content: block.content,
    lang: block.lang?.toLowerCase() ?? "css",
    scoped: block.scoped === true,
    ...position(block),
    ...(block.src === undefined ? {} : { src: block.src }),
  }))
  const template = descriptor.template?.lang === undefined ? descriptor.template?.ast : undefined
  return { sfc: { scripts, styles, ...(template === undefined ? {} : { template }) } }
}
