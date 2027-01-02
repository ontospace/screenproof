// Read all markup and program code of a project.
import { htmlScriptBodies } from "../../lang/html/parse"
import { readSvelteSfc } from "../../lang/svelte/parse"
import { parseVueSfc } from "../../lang/vue/parse"
import { isCodeRel, loadTypeScript, type TsModule } from "../../verify/ast-utils"
import { getOrCreateDataflowProgram } from "../../verify/ts-dataflow"
import { isStyledComponent, resolveCssPath } from "../css/paths"
import type { CssSource } from "../css/syntax"
import { lowerHtml } from "./html"
import { lowerJsx, typedReader, type Lowered } from "./jsx"
import type { MarkupElement, MarkupPage, MarkupProject } from "./model"
import { emptyFacts, readScript, type ScriptFacts } from "./script"
import { lowerComponent } from "./sfc"

export interface MarkupInput {
  readonly rootDir: string
  readonly paths: readonly string[]
  readonly readFile: (path: string) => string | undefined
  readonly sheets: ReadonlyMap<string, CssSource>
}

const isPage = (path: string): boolean => /\.html?$/i.test(path)
/** Files that can hold markup, and that have no front end here. */
const otherMarkup = /\.(?:mdx?|astro|php|erb|ejs|hbs|handlebars|liquid|twig|njk|pug|haml|slim|cshtml|razor|jinja2?|j2|heex|leex|blade|marko|riot|vto|eta|mustache)$/i

export const hasMarkup = (path: string): boolean => isPage(path) || isCodeRel(path) || isStyledComponent(path)

const add = <T>(map: Map<string, T[]>, key: string, value: T): void => {
  map.set(key, [...(map.get(key) ?? []), value])
}

export const readMarkup = async (input: MarkupInput): Promise<{ readonly markup: MarkupProject; readonly facts: ScriptFacts }> => {
  const facts = emptyFacts()
  const pages = new Map<string, MarkupPage>()
  const lowered: Lowered[] = []
  const gaps: { file: string; line: number; reason: string }[] = []
  const sources = input.paths.flatMap((path) => {
    if (otherMarkup.test(path)) gaps.push({ file: path, line: 1, reason: "this file type can contain markup and has no front end" })
    if (!hasMarkup(path)) return []
    const source = input.readFile(path)
    if (source === undefined) gaps.push({ file: path, line: 1, reason: "the source is unavailable" })
    return source === undefined ? [] : [{ path, source }]
  })
  const scripts: { readonly file: string; readonly code: string; readonly line: number; readonly as: ".ts" | ".tsx" | ".js" | ".jsx" }[] = []
  for (const { path, source } of sources.filter(({ path }) => isPage(path))) {
    const result = lowerHtml({ filePath: path, source }, input.sheets)
    lowered.push(result)
    if (result.page !== undefined) pages.set(path, result.page)
    for (const { start, text } of htmlScriptBodies(source))
      if (text.trim() !== "") scripts.push({ file: path, code: text, line: source.slice(0, start).split("\n").length - 1, as: ".js" })
  }
  const components = sources.filter(({ path }) => isStyledComponent(path))
  const code = sources.filter(({ path }) => isCodeRel(path)).map(({ path, source }) => ({ path, code: source }))
  const ts: TsModule | undefined = components.length + code.length + scripts.length === 0 ? undefined : await loadTypeScript()
  if (ts === undefined) {
    if (components.length + code.length + scripts.length > 0) gaps.push({ file: (components[0] ?? sources[0])!.path, line: 1, reason: "the TypeScript parser is unavailable" })
  } else {
    if (code.length > 0) {
      const program = await getOrCreateDataflowProgram(ts, code)
      for (const { path } of code) {
        const source = program.getSourceFile(path)
        if (source === undefined) continue
        const broken = program.program.getSyntacticDiagnostics(source)[0]
        if (broken !== undefined) gaps.push({ file: path, line: 1, reason: "the source has a syntax error" })
        if (/\.[jt]sx$/i.test(path) || path.endsWith(".js")) lowered.push(await lowerJsx(program, source))
        await readScript(ts, source, typedReader(program, path), { file: path, lines: 0 }, facts)
      }
    }
    for (const { path, source } of components) {
      const isVue = path.toLowerCase().endsWith(".vue")
      const vue = isVue ? parseVueSfc(source, path, input.rootDir) : undefined
      const svelte = isVue ? undefined : await readSvelteSfc(source, path, input.rootDir)
      const rejected = vue?.rejected ?? svelte?.rejected
      if (rejected !== undefined) {
        gaps.push({ file: path, line: rejected.line, reason: rejected.reason })
        continue
      }
      const blocks = vue?.sfc?.scripts ?? svelte?.sfc?.scripts ?? []
      const parsed = await ts.parseSources(blocks.map(({ content }, index) => ({ path: `/script-${index}.tsx`, code: content })))
      for (const [index, { startLine }] of blocks.entries()) {
        const script = parsed.get(`/script-${index}.tsx`)
        if (script !== undefined) await readScript(ts, script, untyped(ts, path), { file: path, lines: startLine - 1 }, facts)
      }
      const template = vue?.sfc?.template
      if (isVue && template === undefined) gaps.push({ file: path, line: 1, reason: "the component has no HTML template" })
      const known = new Set(components.map((item) => item.path))
      const result = await lowerComponent(
        ts,
        { file: path, source, scripts: [...parsed.values()], ...(template ? { vue: template } : {}), ...(svelte?.sfc ? { svelte: svelte.sfc.fragment } : {}) },
        (from, specifier) => {
          const target = specifier.startsWith(".") ? resolveCssPath(from, specifier) : undefined
          return target !== undefined && known.has(target) ? target : undefined
        }
      )
      lowered.push(result)
    }
    const parsed = await ts.parseSources(scripts.map(({ code: text, as }, index) => ({ path: `/page-${index}${as}`, code: text })))
    for (const [index, { file, line, as }] of scripts.entries()) {
      const script = parsed.get(`/page-${index}${as}`)
      if (script !== undefined) await readScript(ts, script, untyped(ts, file), { file, lines: line }, facts)
    }
  }
  const elements = lowered.flatMap((item) => item.elements)
  const uses = new Map<string, MarkupElement[]>()
  const slots = new Map<string, MarkupElement[]>()
  const forwarded = new Set<string>()
  for (const element of elements) {
    if (element.kind !== "component") continue
    if (element.target !== undefined) add(uses, element.target, element)
    for (const { names } of element.classes.parts) for (const name of names) forwarded.add(name)
  }
  for (const { owner, slot } of lowered.flatMap((item) => item.slots)) add(slots, owner, slot)
  const open = [...gaps, ...lowered.flatMap((item) => item.open), ...facts.open]
  for (const element of elements) if (element.classes.open !== undefined) open.push({ file: element.file, line: element.line, reason: element.classes.open })
  return { markup: { elements, forwarded, uses, slots, pages, open }, facts }
}

const untyped = (ts: TsModule, scope: string) => ({ ts, scope, moduleOf: () => Promise.resolve(undefined), memberOf: () => Promise.resolve(undefined) })
