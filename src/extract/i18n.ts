import type { I18nVerifyInput } from "../check/i18n/types"
import { loadTypeScript, type TsModule, type TsSourceFile } from "../verify/ast-utils"
import type { ExtractI18nCatalogsResult } from "./i18n-catalogs"
import { lowerI18nProgram } from "./i18n-source"

export { detectLocaleFromPath, extractI18nCatalogs, flattenLocaleObject } from "./i18n-catalogs"
export type { DetectedLocaleCatalog, ExtractI18nCatalogsResult } from "./i18n-catalogs"
export { lowerI18nProgram } from "./i18n-source"
export type { I18nProgramOptions, LoweredI18nProgram } from "./i18n-source"

/** One concrete translation key discovered by the single-file extraction API. */
export interface I18nCallSite {
  readonly key: string
  readonly file: string
  readonly line: number
  readonly callee: string
}

export interface ExtractI18nCallsOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: TsSourceFile
  readonly ts?: TsModule
}

/** Extract finite calls from one file using the historical t/i18n/intl parameter convention. */
export const extractI18nCallSites = async (options: ExtractI18nCallsOptions): Promise<readonly I18nCallSite[]> => {
  const ts = await loadTypeScript(options.ts)
  const source = options.source ?? options.sourceFile?.text
  if (!ts || source === undefined) return []
  const model = await lowerI18nProgram({ files: [{ path: options.filePath, code: source }], ts, legacy: true })
  return model.uses.flatMap((use) => (use.site ? use.keys.map((key) => ({ key, file: use.site!.file, line: use.site!.line, callee: use.site!.callee })) : []))
}

/** Build catalog verifier input from a set of single-key translation call sites. */
export const buildI18nVerifyInput = (catalogsResult: ExtractI18nCatalogsResult, callSites: readonly I18nCallSite[]): I18nVerifyInput => ({
  sourceLocale: catalogsResult.sourceLocale,
  catalogs: catalogsResult.catalogs,
  keyUses: callSites.map(({ key, ...site }) => ({ keys: [key], site })),
  ...(catalogsResult.openObligations ? { openObligations: catalogsResult.openObligations } : {}),
})
