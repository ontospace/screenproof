// Source adapters by language, for `ctx.source`. Each row loads its parser on first use.
// Node and Bun only. Browser entries import the types alone and receive the reader from the host.
import type { PluginAstFile } from "../plugins/ast"
import type { TrustBoundaryItem } from "../receipt"
import type { ProjectStyles } from "../extract/css/project-styles"
import type { CssSource, Stylesheets } from "./css/model"
import type { HtmlTree } from "./html/parse"
import type { PrismaDmmfModel } from "./prisma/engine"
import { extensionOf, languageById, type LanguageId } from "./registry"
import type { SqlAst, SqlToken } from "./sql/parser"
import type { SvelteSfc } from "./svelte/parse"
import type { VueSfc } from "./vue/parse"

export interface SourceIssue {
  /** File with the problem, when it is not the requested file. An `@import` can bring in another stylesheet. */
  readonly file?: string
  readonly line?: number
  readonly message: string
}

export interface PrismaSchema {
  readonly models: readonly PrismaDmmfModel[]
  readonly provider?: string
}

/** The model that each connected language gives. A language without a row has no adapter yet. */
export interface SourceModels {
  readonly ts: { readonly ast: PluginAstFile }
  readonly js: { readonly ast: PluginAstFile }
  /** The rules of the file and of each `@import` that the project has, with Tailwind expanded. `file` on a rule names its origin. */
  readonly css: { readonly stylesheet: Stylesheets }
  /** The compiled CSS, with authored positions. A partial has the rules that the other stylesheets generate from it. */
  readonly scss: { readonly stylesheet: Stylesheets }
  readonly sass: { readonly stylesheet: Stylesheets }
  readonly html: { readonly tree: HtmlTree }
  readonly vue: { readonly sfc: VueSfc }
  readonly svelte: { readonly sfc: SvelteSfc }
  /** The complete schema that the file belongs to. A schema can have several files. */
  readonly prisma: { readonly schema: PrismaSchema }
  readonly sql: { readonly statements: readonly SqlAst[]; readonly tokens: readonly SqlToken[] }
}
type ModelLanguage = keyof SourceModels & LanguageId

interface SourceBase<L extends ModelLanguage> {
  readonly language: L
  readonly path: string
  readonly text: string
  /** Parts of the file that the parser could not read. The host reports them as inconclusive. */
  readonly issues: readonly SourceIssue[]
  /** Assumptions of the adapter. The host adds them to the receipt. */
  readonly trustBoundary?: readonly TrustBoundaryItem[]
}
export type SourceOf<L extends ModelLanguage> = L extends ModelLanguage ? SourceBase<L> & SourceModels[L] : never
/** A parsed project file. `switch (source.language)` narrows it to the model of one language. */
export type ProjectSource = SourceOf<ModelLanguage>

/** A file without a model. The host reports it as inconclusive, so a rule can skip it. */
export interface UnavailableSource {
  readonly language: "unavailable"
  readonly path: string
  readonly reason: string
  readonly requested?: LanguageId
  readonly line?: number
}
export type SourceResult = ProjectSource | UnavailableSource

export interface SourceRequest {
  readonly path: string
  readonly text: string
  readonly language: LanguageId
  readonly project: { readonly rootDir: string; readonly files: readonly string[]; readonly readFile: (path: string) => string | undefined }
  /** The shared syntax tree cache of the host. */
  readonly parseAst?: (path: string) => Promise<PluginAstFile | undefined>
  readonly signal?: AbortSignal
  /** Sass load paths of the build, from the options of the rule. */
  readonly sassLoadPaths?: readonly string[]
}
export type SourceReader = (request: SourceRequest) => Promise<SourceResult>

type Model<L extends ModelLanguage> = SourceModels[L] & { readonly issues?: readonly SourceIssue[]; readonly trustBoundary?: readonly TrustBoundaryItem[] }
interface Rejected {
  readonly reason: string
  readonly line?: number
}
type Adapter<L extends ModelLanguage> = (request: SourceRequest) => Promise<Model<L> | Rejected>

const readAst: Adapter<"ts"> & Adapter<"js"> = async ({ path, text, parseAst }) => {
  const [{ createPluginAst }, { syntaxErrorsOf }, { lineOf }] = await Promise.all([import("../plugins/ast"), import("./ts"), import("../verify/ast-utils")])
  const ast = (await parseAst?.(path)) ?? (await createPluginAst(path, text))
  return { ast, issues: syntaxErrorsOf(ast.sourceFile).map(({ pos, text: message }) => ({ line: lineOf(ast.sourceFile, pos), message: `Syntax error: ${message}` })) }
}

const isSass = (path: string): boolean => [".scss", ".sass"].includes(extensionOf(path))
const isPartial = (path: string): boolean => path.slice(path.lastIndexOf("/") + 1).startsWith("_")
const styleProjects = new WeakMap<object, Map<string, Promise<ProjectStyles>>>()

/** Compile the stylesheets of a project once for each set of load paths. A request for plain CSS does not start Sass. */
const projectStyles = async ({ path, project, sassLoadPaths = [], signal }: SourceRequest): Promise<ProjectStyles> => {
  const files = [...new Set([...project.files, path])].filter((file) => isSass(path) || !isSass(file))
  const texts = files.filter((file) => isSass(file) || extensionOf(file) === ".css").map((file) => [file, project.readFile(file)])
  const key = JSON.stringify([sassLoadPaths, texts])
  const cache = styleProjects.get(project) ?? new Map<string, Promise<ProjectStyles>>()
  styleProjects.set(project, cache)
  const hit = cache.get(key)
  if (hit !== undefined) return await hit
  const output = (async () => (await import("../extract/css/project-styles")).readProjectStyles(project, files, { sassLoadPaths, ...(signal ? { signal } : {}) }))()
  cache.set(key, output)
  output.catch(() => cache.delete(key))
  return await output
}

const boundariesOf = ({ trustBoundary }: ProjectStyles, surface: string): readonly TrustBoundaryItem[] => trustBoundary.filter((item) => item.surface === surface)

const readCss: Adapter<"css"> = async (request) => {
  const { path, text } = request
  const { parseStylesheets } = await import("../extract/css/syntax")
  const styles = await projectStyles(request)
  const own = styles.files.find(({ filePath }) => filePath === path) ?? { filePath: path, source: text }
  const stylesheet = parseStylesheets([own], styles.files)
  return { stylesheet, issues: stylesheet.issues, trustBoundary: boundariesOf(styles, "tailwindcss") }
}

const readSass: Adapter<"scss"> & Adapter<"sass"> = async (request) => {
  const { path, text, project, sassLoadPaths = [], signal } = request
  const { parseStylesheets } = await import("../extract/css/syntax")
  const styles = await projectStyles(request)
  const unused = styles.unusedPartials.includes(path)
  const generated = isPartial(path) && !unused
  let own: readonly CssSource[] = generated ? styles.files.filter(({ filePath }) => isSass(filePath)) : styles.files.filter(({ filePath }) => filePath === path)
  let trustBoundary = boundariesOf(styles, "sass-embedded")
  if (unused) {
    const { compileSass } = await import("./scss/compile")
    const entry = { filePath: path, file: path, source: text, syntax: extensionOf(path) === ".sass" ? ("indented" as const) : ("scss" as const) }
    const output = await compileSass({ ...project, files: new Set(project.files) }, [entry], { loadPaths: sassLoadPaths, ...(signal ? { signal } : {}) })
    own = output.sheets
    if (trustBoundary.length === 0 && output.version !== undefined)
      trustBoundary = [
        {
          surface: "sass-embedded",
          reason: `sass-embedded ${output.version} compiled this partial alone with the options of Screenproof. The build of the project can use other options and can give other CSS.`,
          mitigation: "Set 'sassLoadPaths' to the load paths of the build, or check the CSS files that the build writes.",
        },
      ]
  }
  const sheet = parseStylesheets(own, [...styles.files, ...own])
  const here = ({ file }: { readonly file: string }): boolean => file === path
  const stylesheet = !generated
    ? sheet
    : { ...sheet, rules: sheet.rules.filter(here), keyframes: sheet.keyframes.filter(here), ...(sheet.fonts ? { fonts: sheet.fonts.filter(here) } : {}) }
  return { stylesheet, issues: stylesheet.issues, trustBoundary }
}

const directoryOf = (path: string): string => path.slice(0, path.lastIndexOf("/") + 1)

const readPrisma: Adapter<"prisma"> = async ({ path, text, project }) => {
  const { loadPrismaEngine, prismaDatasources, readPrismaSchema } = await import("./prisma/engine")
  const engine = await loadPrismaEngine(project.rootDir)
  const sources = new Map([[path, text]])
  for (const file of project.files) {
    const source = extensionOf(file) === ".prisma" && file !== path ? project.readFile(file) : undefined
    if (source !== undefined) sources.set(file, source)
  }
  // The file with the datasource is at the top of its schema directory.
  const roots = [...sources].filter((source) => prismaDatasources(engine, [source]).length > 0).map(([file]) => file)
  const rootOf = (file: string): string | undefined => {
    if (roots.includes(file)) return file
    const above = roots.filter((root) => file.startsWith(directoryOf(root)))
    const depth = Math.max(...above.map((root) => directoryOf(root).length))
    const nearest = above.filter((root) => directoryOf(root).length === depth)
    return nearest.length === 1 ? nearest[0] : undefined
  }
  const root = rootOf(path)
  const schema = readPrismaSchema(
    engine,
    [...sources].filter(([file]) => file === path || (root !== undefined && rootOf(file) === root)).sort(([a], [b]) => (a < b ? -1 : 1))
  )
  if (!schema.ok)
    return { reason: schema.error.path === path ? schema.error.message : `${schema.error.path}:${schema.error.line}: ${schema.error.message}`, line: schema.error.line }
  return { schema: { models: schema.models, ...(schema.provider !== undefined ? { provider: schema.provider } : {}) } }
}

/** One row for each language with an adapter. `ctx.source` gives an inconclusive result for a language without a row. */
const ADAPTERS: { readonly [L in ModelLanguage]?: Adapter<L> } = {
  ts: readAst,
  js: readAst,
  css: readCss,
  scss: readSass,
  sass: readSass,
  html: async ({ text }) => ({ tree: (await import("./html/parse")).readHtmlTree(text) }),
  vue: async ({ path, text, project }) => {
    const { sfc, rejected } = (await import("./vue/parse")).parseVueSfc(text, path, project.rootDir)
    return rejected ?? { sfc }
  },
  svelte: async ({ path, text, project }) => {
    const { sfc, rejected } = await (await import("./svelte/parse")).readSvelteSfc(text, path, project.rootDir)
    return rejected ?? { sfc }
  },
  prisma: readPrisma,
  sql: async ({ text }) => {
    const { loadSqlParser, parseSql } = await import("./sql/parser")
    await loadSqlParser()
    const result = parseSql(text)
    return result.ok ? { statements: result.statements, tokens: result.tokens } : { reason: result.reason }
  },
}

/** Parse one project file with the adapter of its language. */
export const readSource: SourceReader = async (request) => {
  const { path, text, language } = request
  const adapter: Adapter<ModelLanguage> | undefined = (ADAPTERS as Partial<Record<LanguageId, Adapter<ModelLanguage>>>)[language]
  if (adapter === undefined)
    return {
      language: "unavailable",
      path,
      requested: language,
      reason: `Screenproof has no source adapter for ${languageById(language).displayName} yet, so this file was not read.`,
    }
  const model = await adapter(request)
  if ("reason" in model) return { language: "unavailable", path, requested: language, ...model }
  return { issues: [], ...model, language, path, text } as unknown as ProjectSource
}
