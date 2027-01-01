// Language scope of rules and plugins, and the cached source access behind `ctx.source` and `ctx.files`.
// Browser-safe: the parser table in ../lang/sources is a type here. The host supplies the reader.
import type { ProjectSource, SourceReader, SourceResult, UnavailableSource } from "../lang/sources"
import { extensionOf, isLanguageId, languageById, languageOf, type LanguageId } from "../lang/registry"
import type { PluginAstFile } from "../plugins/ast"
import type { TrustBoundaryItem } from "../receipt"
import type { ProjectSnapshot, ScreenproofConfig } from "./types"

export interface FileQuery {
  /** Languages to list. The default is the language list of the rule or plugin, and then every project file. */
  readonly languages?: readonly LanguageId[]
}
export type ListFiles = (query?: FileQuery) => readonly string[]
export type ReadSource = (path: string) => Promise<SourceResult>
/** Source access of a host. Rules with the same Sass load paths share each model. */
export type SharedSource = (path: string, sassLoadPaths?: readonly string[]) => Promise<SourceResult>

/** The `sassLoadPaths` option of a rule. */
const loadPathsOf = (options: Readonly<Record<string, unknown>> | undefined): readonly string[] => {
  const found: unknown = options?.["sassLoadPaths"]
  return Array.isArray(found) ? found.filter((path): path is string => typeof path === "string") : []
}

interface LanguageScoped {
  readonly languages?: readonly LanguageId[]
}
interface ScopedRule extends LanguageScoped {
  readonly id: string
  readonly appliesTo: (project: ProjectSnapshot) => boolean
}

/** A misspelled language would silently disable a rule, so reject it. */
const checkLanguages = (owner: string, ids: readonly string[] | undefined): void => {
  if (ids === undefined) return
  if (ids.length === 0) throw new TypeError(`${owner} has an empty language list. Omit "languages" to read every file.`)
  const unknown = ids.find((id) => !isLanguageId(id))
  if (unknown !== undefined) throw new TypeError(`${owner} names the unknown language "${unknown}".`)
}

/** Give each rule the language list of its plugin, unless the rule has its own list. */
export const inheritLanguages = <R extends LanguageScoped & { readonly id: string }, P extends LanguageScoped & { readonly rules: readonly R[] }>(plugin: P): P => {
  const { languages, rules } = plugin
  checkLanguages("The plugin", languages)
  for (const rule of rules) checkLanguages(`Rule ${rule.id}`, rule.languages)
  if (languages === undefined || rules.every((rule) => rule.languages !== undefined)) return plugin
  return { ...plugin, rules: rules.map((rule) => (rule.languages === undefined ? { ...rule, languages } : rule)) }
}

export const filesIn = (files: readonly string[], ids: readonly LanguageId[] | undefined): readonly string[] => {
  if (ids === undefined) return files
  const wanted = new Set<LanguageId | undefined>(ids)
  return files.filter((path) => wanted.has(languageOf(path)?.id))
}

/** One file in one listed language is sufficient. */
export const hasLanguage = (files: readonly string[], ids: readonly LanguageId[] | undefined): boolean => ids === undefined || filesIn(files, ids).length > 0

export const ruleApplies = (rule: ScopedRule, project: ProjectSnapshot): boolean => hasLanguage(project.files, rule.languages) && rule.appliesTo(project)

/** File extensions that a set of plugins asks the file scanner to include. */
export const requestedExtensions = (
  plugins: readonly (LanguageScoped & { readonly extensions?: readonly string[]; readonly rules?: readonly LanguageScoped[] })[]
): ReadonlySet<string> => {
  const out = new Set<string>()
  for (const plugin of plugins) {
    for (const extension of plugin.extensions ?? []) {
      const normalized = extension.toLowerCase()
      if (normalized.length < 2 || extensionOf(`file${normalized}`) !== normalized)
        throw new TypeError(`The plugin extension "${extension}" must be one suffix with a leading dot, such as ".graphql".`)
      out.add(normalized)
    }
    for (const id of [plugin, ...(plugin.rules ?? [])].flatMap((scope) => scope.languages ?? [])) for (const extension of languageById(id).extensions) out.add(extension)
  }
  return out
}

interface ExtensionSource extends LanguageScoped {
  readonly extensions?: readonly string[]
  readonly rules: readonly (LanguageScoped & { readonly id: string })[]
}

/** Extensions for the project scan. A plugin is inactive when the config turns off each of its rules and no override names one. */
export const scanExtensions = (config: ScreenproofConfig, frameworkPlugins: readonly ExtensionSource[] = []): ReadonlySet<string> => {
  const off = (id: string): boolean => {
    const setting = config.rules?.[id]
    const severity = typeof setting === "string" ? setting : setting?.[0]
    return severity === "off" && !config.overrides?.some((override) => override.extends !== undefined || override.rules?.[id] !== undefined)
  }
  return requestedExtensions([...(config.plugins ?? []), ...frameworkPlugins].filter(({ rules }) => rules.length === 0 || !rules.every(({ id }) => off(id))))
}

/** Cache a promise until it rejects. A later call then tries again. */
export const cachePromise = <K, V>(cache: Map<K, V>, key: K, value: V, pending: Promise<unknown>): void => {
  cache.set(key, value)
  pending.catch(() => {
    if (cache.get(key) === value) cache.delete(key)
  })
}

const messageOf = (error: unknown): string => (error instanceof Error ? error.message : String(error))

export interface SourceAccessOptions {
  readonly read?: SourceReader
  readonly parseAst?: (path: string) => Promise<PluginAstFile | undefined>
  readonly signal?: AbortSignal
}

/** Read project files through the language table. Every caller of one access shares one model for each file. */
export const createSourceAccess = (project: ProjectSnapshot, { read, parseAst, signal }: SourceAccessOptions): SharedSource => {
  const cache = new Map<string, { readonly text: string; readonly result: Promise<SourceResult> }>()
  return async (path, sassLoadPaths = []) => {
    const language = languageOf(path)?.id
    const unavailable = (reason: string): UnavailableSource => ({ language: "unavailable", path, reason, ...(language ? { requested: language } : {}) })
    if (signal?.aborted) return unavailable("Source analysis was cancelled.")
    if (language === undefined) return unavailable("No registered language reads this file. Use ctx.project.readFile for its text.")
    if (read === undefined) return unavailable("This host has no source reader. Pass createVerifyProviders() or a provider with `source`.")
    const text = project.readFile(path)
    if (text === undefined) return unavailable("Cannot read the file.")
    const key = JSON.stringify([path, sassLoadPaths])
    let entry = cache.get(key)
    if (entry === undefined || entry.text !== text) {
      const request = { path, text, language, project, sassLoadPaths, ...(parseAst ? { parseAst } : {}), ...(signal ? { signal } : {}) }
      entry = { text, result: (async () => await read(request))() }
      cachePromise(cache, key, entry, entry.result)
    }
    try {
      return await entry.result
    } catch (error) {
      return unavailable(`The ${languageById(language).displayName} parser failed: ${messageOf(error)}`)
    }
  }
}

export interface SourceGap {
  readonly path: string
  readonly location: string
  readonly message: string
  readonly language?: LanguageId
}

const gapsOf = (source: SourceResult): readonly SourceGap[] => {
  const { path } = source
  if (source.language === "unavailable") {
    const { requested, line, reason } = source
    return [{ path, location: line === undefined ? path : `${path}:${line}`, message: reason, ...(requested ? { language: requested } : {}) }]
  }
  const { language, issues }: ProjectSource = source
  return issues.map(({ file = path, line, message }) => ({ path: file, location: line === undefined ? file : `${file}:${line}`, message, language }))
}

/** Record every part of a source that a rule could not read, so that the host never reports it as proved. */
export const trackSources = (
  source: SharedSource,
  options?: Readonly<Record<string, unknown>>
): { readonly source: ReadSource; readonly gaps: ReadonlyMap<string, SourceGap>; readonly boundaries: ReadonlyMap<string, TrustBoundaryItem> } => {
  const boundaries = new Map<string, TrustBoundaryItem>()
  const gaps = new Map<string, SourceGap>()
  const loadPaths = loadPathsOf(options)
  return {
    gaps,
    boundaries,
    source: async (path) => {
      const result = await source(path, loadPaths)
      for (const gap of gapsOf(result)) gaps.set(`${gap.location}\0${gap.message}`, gap)
      if (result.language !== "unavailable") for (const item of result.trustBoundary ?? []) boundaries.set(item.surface, item)
      return result
    },
  }
}

/** Gaps in files for which the rule did not report an inconclusive result itself. */
export const unreportedGaps = (gaps: Iterable<SourceGap>, reported: readonly { readonly severity: string; readonly location: string }[]): readonly SourceGap[] => {
  const open = reported.filter(({ severity }) => severity === "inconclusive").map(({ location }) => location)
  return [...gaps].filter(({ path }) => !open.some((location) => location === path || location.startsWith(`${path}:`)))
}
