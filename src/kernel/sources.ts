import { detectLocaleFromPath } from "../extract/i18n-catalogs"
import type { AnalysisInput } from "./analysis"
import { isCodeRel, isCssRel, isTsxRel } from "../verify/ast-utils"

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
  const cssFiles: TextInput[] = []
  const localeFiles: TextInput[] = []
  const missing: string[] = []
  for (const path of project.files) {
    const css = isCssRel(path)
    const locale = detectLocaleFromPath(path) !== undefined
    if (!css && !locale && (!isCodeRel(path) || /\.d\.[cm]?ts$/i.test(path))) continue
    const code = project.readFile(path)
    if (code === undefined) {
      missing.push(path)
      continue
    }
    if (css || locale) {
      ;(css ? cssFiles : localeFiles).push({ path, content: code })
      continue
    }
    const file = { path, code }
    codeFiles.push(file)
    if (isTsxRel(path)) tsxFiles.push(file)
  }
  return { codeFiles, tsxFiles, cssFiles, localeFiles, missing }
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
