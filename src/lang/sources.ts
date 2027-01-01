// Source adapters by language, for `ctx.source`. Each row loads its parser on first use.
// Node and Bun only. Browser entries import the types alone and receive the reader from the host.
import type { PluginAstFile } from "../plugins/ast"
import type { TrustBoundaryItem } from "../receipt"
import type { Stylesheets } from "./css/model"
import type { HtmlTree } from "./html/parse"
import type { PrismaDmmfModel } from "./prisma/engine"
import { extensionOf, languageById, type LanguageId } from "./registry"
import type { CompiledSource } from "./scss/origin"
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
  /** The stylesheet contains the rules of each `@import` that the project has. `file` on a rule names its origin. */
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

const readCss: Adapter<"css"> = async ({ path, text, project }) => {
  const { parseStylesheets } = await import("./css/stylesheet")
  const available = project.files.flatMap((filePath) => {
    const source = extensionOf(filePath) === ".css" ? project.readFile(filePath) : undefined
    return source === undefined ? [] : [{ filePath, source }]
  })
  const stylesheet = parseStylesheets([{ filePath: path, source: text }], available)
  return { stylesheet, issues: stylesheet.issues }
}

interface SassProject {
  readonly key: string
  readonly sheets: readonly CompiledSource[]
  readonly loaded: ReadonlySet<string>
  readonly version?: string
}
const sassProjects = new WeakMap<object, { readonly key: string; readonly output: Promise<SassProject> }>()
const syntaxOf = (path: string): "indented" | "scss" => (extensionOf(path) === ".sass" ? "indented" : "scss")
const isPartial = (path: string): boolean => path.slice(path.lastIndexOf("/") + 1).startsWith("_")

/** Compile each entry stylesheet once. Partials are not entries. */
const compileEntries = async (request: SourceRequest): Promise<SassProject> => {
  const { project, signal } = request
  const texts = project.files.flatMap((file) => {
    const source = [".scss", ".sass"].includes(extensionOf(file)) ? project.readFile(file) : undefined
    return source === undefined ? [] : [{ file, source }]
  })
  const key = JSON.stringify(texts)
  const hit = sassProjects.get(project)
  if (hit?.key === key) return await hit.output
  const entry = {
    key,
    output: (async () => {
      const { compileSass } = await import("./scss/compile")
      const entries = texts.filter(({ file }) => !isPartial(file)).map(({ file, source }) => ({ filePath: file, file, source, syntax: syntaxOf(file) }))
      return { key, ...(await compileSass({ ...project, files: new Set(project.files) }, entries, signal ? { signal } : {})) }
    })(),
  }
  sassProjects.set(project, entry)
  entry.output.catch(() => {
    if (sassProjects.get(project) === entry) sassProjects.delete(project)
  })
  return await entry.output
}

const readSass: Adapter<"scss"> & Adapter<"sass"> = async (request) => {
  const { path, text, project, signal } = request
  const { parseStylesheets } = await import("../extract/css/syntax")
  let { sheets, loaded, version } = await compileEntries(request)
  const generated = isPartial(path) && loaded.has(path)
  if (!generated && isPartial(path)) {
    const { compileSass } = await import("./scss/compile")
    const entry = { filePath: path, file: path, source: text, syntax: syntaxOf(path) }
    ;({ sheets, loaded, version } = await compileSass({ ...project, files: new Set(project.files) }, [entry], signal ? { signal } : {}))
  }
  const available = project.files.flatMap((filePath): CompiledSource[] => {
    const source = extensionOf(filePath) === ".css" ? project.readFile(filePath) : undefined
    return source === undefined ? [] : [{ filePath, source }]
  })
  const own = generated ? sheets : sheets.filter(({ filePath }) => filePath === path)
  const sheet = parseStylesheets(own, [...available, ...sheets])
  const here = ({ file }: { readonly file: string }): boolean => file === path
  const stylesheet = !generated
    ? sheet
    : { ...sheet, rules: sheet.rules.filter(here), keyframes: sheet.keyframes.filter(here), ...(sheet.fonts ? { fonts: sheet.fonts.filter(here) } : {}) }
  return {
    stylesheet,
    issues: stylesheet.issues,
    trustBoundary: [
      {
        surface: "sass-embedded",
        reason: `sass-embedded ${version ?? "(unavailable)"} compiled the SCSS and Sass files with the options of Screenproof. The build of the project can use other options and can give other CSS.`,
        mitigation: "Check the CSS files that the build writes.",
      },
    ],
  }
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
