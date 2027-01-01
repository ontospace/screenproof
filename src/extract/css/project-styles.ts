// Every stylesheet of a project as CSS: plain files, compiled Sass and Tailwind files, and component style blocks.
import type { CssSource } from "../../lang/css/model"
import { compileSass, type SassEntry } from "../../lang/scss/compile"
import type { StyleProject } from "../../lang/scss/files"
import { failedSource, type CompiledSource } from "../../lang/scss/origin"
import { classCandidates, type CandidateFile } from "../../lang/tailwind/candidates"
import { compileTailwind, tailwindDirective } from "../../lang/tailwind/compile"
import { readSvelteSfc } from "../../lang/svelte/parse"
import { parseVueSfc } from "../../lang/vue/parse"
import type { TrustBoundaryItem } from "../../receipt"
import { isSassPath, isStyledComponent, isStylePath, resolveCssPath } from "./paths"

export interface ComponentStyles {
  readonly file: string
  readonly sheets: readonly CssSource[]
}

export interface ProjectStyles {
  /** Files that a page can load on their own, in path order. Sass partials are not entries. */
  readonly files: readonly CssSource[]
  /** Style blocks without a scope apply to each page, and the others only to their component. */
  readonly components: readonly (ComponentStyles & { readonly scoped: boolean })[]
  /** Sass partials that no entry loads. */
  readonly unusedPartials: readonly string[]
  /** Paths whose text is not in the snapshot. */
  readonly unavailable: readonly string[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export interface ProjectStyleOptions {
  readonly sassLoadPaths?: readonly string[]
  readonly signal?: AbortSignal
  /** Also read the style blocks of Vue and Svelte components. */
  readonly components?: boolean
}

interface Project {
  readonly rootDir: string
  readonly readFile: (path: string) => string | undefined
}

interface Block extends CssSource {
  readonly file: string
  readonly lang: string
  readonly scoped: boolean
  /** The component was rejected, or a referenced file is missing. */
  readonly failure?: CompiledSource
}

const isPartial = (path: string): boolean => isSassPath(path) && path.slice(path.lastIndexOf("/") + 1).startsWith("_")
const markup = /\.(?:html?|vue|svelte)$/i
const code = /\.[cm]?[jt]sx?$/i

const componentBlocks = async (file: string, source: string, root: string, read: (path: string) => string | undefined): Promise<readonly Block[]> => {
  const rejected = (message: string, line = 1, index = 0): Block => {
    const filePath = `${file}?style=${index}`
    return { file, filePath, source: "", lang: "css", scoped: true, failure: failedSource(filePath, line, message, file) }
  }
  const parsed = file.toLowerCase().endsWith(".vue") ? parseVueSfc(source, file, root) : await readSvelteSfc(source, file, root)
  if (parsed.sfc === undefined) return [rejected(parsed.rejected.reason, parsed.rejected.line)]
  return parsed.sfc.styles.map((block, index): Block => {
    const scoped = !("scoped" in block) || block.scoped === true
    const filePath = `${file}?style=${index}`
    const external = "src" in block && typeof block.src === "string" ? block.src : undefined
    if (external === undefined) return { file, filePath, lang: block.lang, scoped, source: "\n".repeat(block.startLine - 1) + block.content }
    const path = resolveCssPath(file, external)
    const text = path === undefined ? undefined : read(path)
    if (path === undefined || text === undefined) return rejected(`The stylesheet '${external}' of this style block is missing from the local snapshot.`, block.startLine, index)
    return { file: path, filePath, lang: path.slice(path.lastIndexOf(".") + 1).toLowerCase(), scoped, source: text }
  })
}

const sassBoundary = (version: string): TrustBoundaryItem => ({
  surface: "sass-embedded",
  reason: `sass-embedded ${version} compiled the SCSS and Sass files with the options of Screenproof: load paths inside the project, and no JavaScript functions or importers. The build of the project can use other options and can give other CSS.`,
  mitigation: "Set 'sassLoadPaths' to the load paths of the build, or check the CSS files that the build writes.",
})

const tailwindBoundary = (version: string): TrustBoundaryItem => ({
  surface: "tailwindcss",
  reason: `tailwindcss ${version} from the project generated the utilities for class attributes in HTML and component markup, and for string literals in JavaScript and TypeScript. The build of the project can scan other files and use other options.`,
  mitigation: "Check the CSS file that the build writes.",
})

/** Read and compile all stylesheets. A stylesheet that does not compile stays in the result and reports its reason. */
export const readProjectStyles = async (project: Project, paths: readonly string[], options: ProjectStyleOptions = {}): Promise<ProjectStyles> => {
  const known = new Set(paths)
  const read = (path: string): string | undefined => (known.has(path) ? project.readFile(path) : undefined)
  const access: StyleProject = { rootDir: project.rootDir, files: known, readFile: project.readFile }
  const unavailable: string[] = []
  const texts = paths.filter(isStylePath).flatMap((filePath): CssSource[] => {
    const source = read(filePath)
    if (source === undefined) unavailable.push(filePath)
    return source === undefined ? [] : [{ filePath, source }]
  })
  const blocks: Block[] = []
  if (options.components === true)
    for (const path of paths.filter(isStyledComponent)) {
      const source = read(path)
      if (source === undefined) unavailable.push(path)
      else blocks.push(...(await componentBlocks(path, source, project.rootDir, read)))
    }
  const entries: readonly SassEntry[] = [
    ...texts.filter(({ filePath }) => isSassPath(filePath) && !isPartial(filePath)).map(({ filePath, source }) => ({ filePath, file: filePath, source, lang: filePath })),
    ...blocks.filter(({ failure, lang }) => failure === undefined && isSassPath(`.${lang}`)).map(({ filePath, file, source, lang }) => ({ filePath, file, source, lang })),
  ].map(({ lang, ...entry }) => ({ ...entry, syntax: lang.toLowerCase().endsWith("sass") ? "indented" : "scss" }))
  const sass = await compileSass(access, entries, {
    ...(options.sassLoadPaths === undefined ? {} : { loadPaths: options.sassLoadPaths }),
    ...(options.signal === undefined ? {} : { signal: options.signal }),
  })
  const compiled = new Map(sass.sheets.map((sheet) => [sheet.filePath, sheet]))

  const plain = [...texts, ...blocks.filter(({ failure, lang }) => failure === undefined && lang === "css")].filter(
    ({ filePath }) => !isSassPath(filePath) && !compiled.has(filePath)
  )
  const styled = plain.filter(({ source }) => tailwindDirective(source) !== undefined)
  let tailwind: string | undefined
  if (styled.length > 0) {
    const select = (pattern: RegExp): readonly CandidateFile[] =>
      paths
        .filter((path) => pattern.test(path))
        .flatMap((path) => {
          const source = read(path)
          return source === undefined ? [] : [{ path, source }]
        })
    const output = await compileTailwind(access, styled, await classCandidates(select(markup), select(code)))
    tailwind = output.version
    for (const sheet of output.sheets) compiled.set(sheet.filePath, sheet)
  }

  const sheetOf = (block: Block): CompiledSource => {
    const done = block.failure ?? compiled.get(block.filePath)
    if (done !== undefined) return done
    if (block.lang !== "css") return failedSource(block.filePath, 1, `The style language '${block.lang}' has no front end.`, block.file)
    return { filePath: block.filePath, source: block.source, origin: { site: (line: number) => ({ file: block.file, line }), entry: block.file } }
  }
  const components = new Map<string, { readonly file: string; readonly scoped: boolean; readonly sheets: CssSource[] }>()
  for (const block of blocks) {
    const owner = block.filePath.slice(0, block.filePath.lastIndexOf("?"))
    const key = `${owner}?${block.scoped}`
    const group = components.get(key) ?? { file: owner, scoped: block.scoped, sheets: [] }
    components.set(key, group)
    const sheet = sheetOf(block)
    // The attribute of a scoped block changes its specificity, so its order against the other blocks is not known.
    const origin = sheet.origin === undefined ? {} : { origin: { ...sheet.origin, entry: key } }
    group.sheets.push({ ...sheet, ...origin })
  }
  return {
    files: texts.flatMap((text) => (isPartial(text.filePath) ? [] : [compiled.get(text.filePath) ?? text])),
    components: [...components.values()],
    unusedPartials: texts.map(({ filePath }) => filePath).filter((path) => isPartial(path) && !sass.loaded.has(path)),
    unavailable,
    trustBoundary: [...(sass.version === undefined ? [] : [sassBoundary(sass.version)]), ...(tailwind === undefined ? [] : [tailwindBoundary(tailwind)])],
  }
}

/** Load paths from the options of the enabled rules. */
export const sassLoadPaths = (options: ReadonlyMap<string, Readonly<Record<string, unknown>>> | undefined, rules: Iterable<string>): readonly string[] => {
  const found = [...rules].flatMap((rule) => options?.get(rule)?.["sassLoadPaths"] ?? [])
  return [...new Set(found.filter((path): path is string => typeof path === "string"))]
}
