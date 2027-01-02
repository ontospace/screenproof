// Svelte component front end. svelte/compiler supplies the scripts, the style element and their source positions.
import { loadProjectPackage, type SfcRejection, type SfcStyleBlock } from "../vue/project-package"

type SvelteCompiler = typeof import("svelte/compiler")
type Script = import("svelte/compiler").AST.Script
type Attribute = import("svelte/compiler").AST.Attribute
type BindDirective = import("svelte/compiler").AST.BindDirective

export interface SvelteSfcScript {
  readonly content: string
  readonly lang: string
  readonly isModule: boolean
  readonly startOffset: number
  readonly startLine: number
}

export interface SvelteSfc {
  readonly scripts: readonly SvelteSfcScript[]
  readonly styles: readonly SfcStyleBlock[]
  /** Variable of each bind:this directive, with the tag of the native element that it receives.
   * The tag is undefined for a component, a custom element, and a variable with more than one binding. */
  readonly elementBindings: ReadonlyMap<string, string | undefined>
  /** The markup of the component. */
  readonly fragment: import("svelte/compiler").AST.Fragment
}

export type SvelteSfcResult = { readonly sfc: SvelteSfc; readonly rejected?: undefined } | { readonly sfc?: undefined; readonly rejected: SfcRejection }

const loadCompiler = (root: string | undefined): SvelteCompiler | undefined =>
  loadProjectPackage<SvelteCompiler>(["svelte/compiler"], root, (module) => Number.parseInt(module.VERSION, 10) >= 5)

const lineAt = (source: string, offset: number): number => source.slice(0, offset).split("\n").length

const langOf = (attributes: readonly unknown[]): string | undefined => {
  const attribute = (attributes as readonly Attribute[]).find(({ type, name }) => type === "Attribute" && name === "lang")
  const value = attribute?.value
  const part = Array.isArray(value) ? value[0] : undefined
  return part?.type === "Text" ? part.data.trim().toLowerCase() : undefined
}

const elementBindings = (fragment: object): SvelteSfc["elementBindings"] => {
  const bindings = new Map<string, string | undefined>()
  const pending: unknown[] = [fragment]
  while (pending.length > 0) {
    const node = pending.pop()
    if (typeof node !== "object" || node === null) continue
    pending.push(...Object.values(node))
    const { type, name, attributes } = node as { readonly type?: string; readonly name?: string; readonly attributes?: readonly (Attribute | BindDirective)[] }
    if (type === undefined || !Array.isArray(attributes)) continue
    for (const attribute of attributes as readonly (Attribute | BindDirective)[]) {
      if (attribute.type !== "BindDirective" || attribute.name !== "this" || attribute.expression.type !== "Identifier") continue
      const variable = attribute.expression.name
      const native = type === "RegularElement" && name !== undefined && !name.includes("-")
      bindings.set(variable, native && !bindings.has(variable) ? name : undefined)
    }
  }
  return bindings
}

const rejection = (error: unknown): SfcRejection => {
  const { message, start } = error as Error & { readonly start?: { readonly line: number } }
  return { reason: `The Svelte compiler rejected this component: ${message.split("\n")[0]}`, line: start?.line ?? 1 }
}

/** Parse one component. `original` has the style text when `source` has blanked style content of equal length. */
const parseWith = (compiler: SvelteCompiler, source: string, original: string): SvelteSfcResult => {
  let root: import("svelte/compiler").AST.Root
  try {
    root = compiler.parse(source, { modern: true })
  } catch (error) {
    return { rejected: rejection(error) }
  }
  const script = (node: Script, isModule: boolean): SvelteSfcScript => {
    // The program node has the exact range between the script tags.
    const { start, end } = node.content as typeof node.content & { readonly start: number; readonly end: number }
    return { content: source.slice(start, end), lang: langOf(node.attributes) ?? "js", isModule, startOffset: start, startLine: lineAt(source, start) }
  }
  const scripts = [...(root.module ? [script(root.module, true)] : []), ...(root.instance ? [script(root.instance, false)] : [])].sort((a, b) => a.startOffset - b.startOffset)
  const css = root.css
  const styles = css
    ? [
        {
          content: original.slice(css.content.start, css.content.end),
          lang: langOf(css.attributes) ?? "css",
          startOffset: css.content.start,
          startLine: lineAt(source, css.content.start),
        },
      ]
    : []
  return { sfc: { scripts, styles, elementBindings: elementBindings(root.fragment), fragment: root.fragment } }
}

const unavailable: SvelteSfcResult = { rejected: { reason: "The Svelte compiler is unavailable, so this component was not read.", line: 1 } }

/** Parse a component whose style element holds plain CSS. */
export const parseSvelteSfc = (source: string, root?: string): SvelteSfcResult => {
  const compiler = loadCompiler(root)
  return compiler === undefined ? unavailable : parseWith(compiler, source, source)
}

/** Parse any component. The Svelte parser reads plain CSS only, so its own preprocessor first replaces
 * SCSS, Sass, Less and similar style content with spaces. Offsets and lines do not change. */
export const readSvelteSfc = async (source: string, filename: string, root?: string): Promise<SvelteSfcResult> => {
  const compiler = loadCompiler(root)
  if (compiler === undefined) return unavailable
  try {
    const { code } = await compiler.preprocess(
      source,
      {
        style: ({ content, attributes }) => {
          const lang = attributes["lang"]
          return typeof lang === "string" && lang.toLowerCase() !== "css" ? { code: content.replace(/[^\r\n]/g, " ") } : undefined
        },
      },
      { filename }
    )
    return parseWith(compiler, code.length === source.length ? code : source, source)
  } catch (error) {
    return { rejected: rejection(error) }
  }
}
