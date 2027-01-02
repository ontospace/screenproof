import { isStylePath } from "../extract/css/paths"
import { detectLocaleFromPath } from "../extract/i18n-catalogs"
import type { CssSite } from "../lang/css/model"
import { failedSource, type CompiledSource } from "../lang/scss/origin"
import type { ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { isCodeRel, isTsxRel } from "../verify/ast-utils"
import type { AnalysisInput } from "./analysis"
import { cachePromise } from "./project-sources"

export interface SourceInput {
  readonly path: string
  readonly code: string
}
export interface TextInput {
  readonly path: string
  readonly content: string
}
export const indexFiles = (project: AnalysisInput["project"]) => {
  const codeFiles: SourceInput[] = []
  const tsxFiles: SourceInput[] = []
  const localeFiles: TextInput[] = []
  const missing: string[] = []
  for (const path of project.files) {
    const style = isStylePath(path)
    const locale = detectLocaleFromPath(path) !== undefined
    if (!style && !locale && (!isCodeRel(path) || /\.d\.[cm]?ts$/i.test(path))) continue
    const code = project.readFile(path)
    if (code === undefined) {
      missing.push(path)
      continue
    }
    // Stylesheets need a compiler, so the verifiers read them through `readStyles`.
    if (style) continue
    if (locale) {
      localeFiles.push({ path, content: code })
      continue
    }
    const file = { path, code }
    codeFiles.push(file)
    if (isTsxRel(path)) tsxFiles.push(file)
  }
  return { codeFiles, tsxFiles, localeFiles, missing }
}

const fileCache = new WeakMap<object, WeakMap<object, ReturnType<typeof indexFiles>>>()
export const sourceIndex = (opts: AnalysisInput) => {
  // Restrict reuse to one explicitly shared, immutable analysis snapshot.
  if (!opts.astCache) return indexFiles(opts.project)
  const cache = fileCache.get(opts.astCache) ?? new WeakMap<object, ReturnType<typeof indexFiles>>()
  fileCache.set(opts.astCache, cache)
  const existing = cache.get(opts.project)
  if (existing) return existing
  const result = indexFiles(opts.project)
  cache.set(opts.project, result)
  return result
}

/** A stylesheet that gave no CSS, with the authored position of the reason. */
export interface StyleGap extends CssSite {
  /** Path of the stylesheet. `file` names the file with the problem, such as a partial. */
  readonly path: string
  readonly message: string
}

export interface StyleIndex {
  /** CSS of each stylesheet entry. Sass and Tailwind output keeps its authored positions in `origin`. */
  readonly files: readonly CompiledSource[]
  /** Files that did not compile, files without text, and partials that no entry loads. */
  readonly gaps: readonly StyleGap[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const loadStyles = async (opts: AnalysisInput, loadPaths: readonly string[]): Promise<StyleIndex> => {
  const { readProjectStyles } = await import("../extract/css/project-styles")
  const paths = [...new Set([...(opts.allProjectPaths ?? []), ...opts.project.files])]
  const styles = await readProjectStyles(opts.project, paths, { sassLoadPaths: loadPaths, ...(opts.signal === undefined ? {} : { signal: opts.signal }) })
  const files: readonly CompiledSource[] = [...styles.files, ...styles.unavailable.map((path) => failedSource(path, 1, "CSS source is unavailable."))]
  return {
    files,
    gaps: [
      ...styles.unusedPartials.map((path) => ({ path, file: path, line: 1, message: "No stylesheet entry loads this Sass partial, so its rules were not checked." })),
      ...files.flatMap(({ filePath, origin }) => (origin?.failure === undefined ? [] : [{ path: filePath, ...origin.failure }])),
    ],
    trustBoundary: styles.trustBoundary,
  }
}

const styleCache = new WeakMap<object, WeakMap<object, Map<string, Promise<StyleIndex>>>>()
/** Read and compile the stylesheets of a project. The verifiers of one analysis snapshot share the output. */
export const readStyles = async (opts: AnalysisInput): Promise<StyleIndex> => {
  const { sassLoadPaths } = await import("../extract/css/project-styles")
  const loadPaths = sassLoadPaths(opts.options, opts.enabledRuleIds)
  if (!opts.astCache) return await loadStyles(opts, loadPaths)
  const snapshots = styleCache.get(opts.astCache) ?? new WeakMap<object, Map<string, Promise<StyleIndex>>>()
  styleCache.set(opts.astCache, snapshots)
  const cache = snapshots.get(opts.project) ?? new Map<string, Promise<StyleIndex>>()
  snapshots.set(opts.project, cache)
  const key = JSON.stringify(loadPaths)
  const existing = cache.get(key)
  if (existing) return await existing
  const pending = loadStyles(opts, loadPaths)
  cachePromise(cache, key, pending, pending)
  return await pending
}

/** Inconclusive results for stylesheets that gave no CSS, for each enabled rule that reads styles. */
export const styleGapFindings = (opts: AnalysisInput, gaps: readonly StyleGap[], rules: Iterable<string>): ReceiptFinding[] =>
  [...new Set(rules)]
    .filter((code) => opts.enabledRuleIds.has(code))
    .flatMap((code) =>
      gaps.map(({ file, line, message }) => ({
        code,
        location: `${file}:${line}`,
        severity: "inconclusive" as const,
        level: "unverified" as const,
        message,
      }))
    )
