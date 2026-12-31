// lemmascript-exempt(io-adapter): Auto-detects locale JSON catalogs and extracts static t()/i18n.t() call sites from TS/TSX ASTs.
import type { I18nCatalogEntry, I18nLocaleCatalog, I18nVerifyInput, PluralCategory } from "../check/i18n/types"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

/** Static translation call site extracted from TS/TSX source. */
export interface I18nCallSite {
  readonly key: string
  readonly file: string
  readonly line: number
  readonly callee: string
}

/** One detected locale JSON catalog file after flattening nested objects. */
export interface DetectedLocaleCatalog {
  readonly locale: string
  readonly file: string
  readonly catalog: I18nLocaleCatalog
}

/** Result of scanning JSON files for locale catalogs. */
export interface ExtractI18nCatalogsResult {
  readonly sourceLocale: string
  readonly catalogs: Readonly<Record<string, I18nLocaleCatalog>>
  readonly detected: readonly DetectedLocaleCatalog[]
}

/** Input options for AST-based i18n call-site extraction. */
export interface ExtractI18nCallsOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: TsSourceFile
  readonly ts?: TsModule
}

const PLURAL_CATEGORIES = new Set<string>(["zero", "one", "two", "few", "many", "other"])
const LOCALE_CODE_RE = /^[a-z]{2,3}(?:-[A-Za-z0-9]{2,8})*$/
const LOCALE_DIR_FILE_RE = /(?:^|\/)(?:locales|messages|i18n|translations)\/([A-Za-z]{2,3}(?:-[A-Za-z0-9]{2,8})*)\.json$/i
const LOCALE_DIR_NS_RE = /(?:^|\/)(?:locales|messages|i18n|translations)\/([A-Za-z]{2,3}(?:-[A-Za-z0-9]{2,8})*)\/([^/]+)\.json$/i

let cachedTs: TsModule | null | undefined

const loadTs = async (override?: TsModule): Promise<TsModule | undefined> => {
  if (override !== undefined) return override
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const mod = await import("typescript")
    cachedTs = mod
    return mod
  } catch {
    cachedTs = null
    return undefined
  }
}

const lineOf = (sf: TsSourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

const isPlainObject = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v)

const isPluralMap = (obj: Record<string, unknown>): obj is Partial<Record<PluralCategory, string>> => {
  const keys = Object.keys(obj)
  return keys.length > 0 && keys.every((k) => PLURAL_CATEGORIES.has(k) && typeof obj[k] === "string")
}

/** Flatten nested JSON objects into dot-separated keys while preserving CLDR plural maps. */
export const flattenLocaleObject = (raw: Readonly<Record<string, unknown>>, prefix = ""): I18nLocaleCatalog => {
  const out: Record<string, I18nCatalogEntry> = {}
  for (const [key, value] of Object.entries(raw)) {
    const fullKey = prefix.length > 0 ? `${prefix}.${key}` : key
    if (typeof value === "string") {
      out[fullKey] = value
    } else if (isPlainObject(value)) {
      if (isPluralMap(value)) {
        out[fullKey] = value
      } else {
        Object.assign(out, flattenLocaleObject(value, fullKey))
      }
    }
  }
  return out
}

/** Detect a BCP-47 locale tag from a catalog file path (e.g. `locales/en.json`, `messages/fr-CA.json`). */
export const detectLocaleFromPath = (filePath: string): { readonly locale: string; readonly namespace?: string } | undefined => {
  const norm = filePath.replaceAll("\\", "/")
  const direct = LOCALE_DIR_FILE_RE.exec(norm)
  if (direct !== null && direct[1] !== undefined && LOCALE_CODE_RE.test(direct[1])) {
    return { locale: direct[1] }
  }
  const ns = LOCALE_DIR_NS_RE.exec(norm)
  if (ns !== null && ns[1] !== undefined && ns[2] !== undefined && LOCALE_CODE_RE.test(ns[1])) {
    return { locale: ns[1], namespace: ns[2] }
  }
  return undefined
}

/** Parse and merge locale JSON catalogs detected under `locales/`, `messages/`, `i18n/`, or `translations/`. */
export const extractI18nCatalogs = (files: readonly { readonly filePath: string; readonly content: string }[], preferredSourceLocale?: string): ExtractI18nCatalogsResult => {
  const detected: DetectedLocaleCatalog[] = []
  const merged: Record<string, Record<string, I18nCatalogEntry>> = {}

  for (const f of files) {
    const meta = detectLocaleFromPath(f.filePath)
    if (meta === undefined) continue
    let parsed: unknown
    try {
      parsed = JSON.parse(f.content)
    } catch {
      continue
    }
    if (!isPlainObject(parsed)) continue
    const catalog = flattenLocaleObject(parsed, meta.namespace ?? "")
    detected.push({ locale: meta.locale, file: f.filePath, catalog })
    const existing = merged[meta.locale] ?? {}
    Object.assign(existing, catalog)
    merged[meta.locale] = existing
  }

  const locales = Object.keys(merged).sort()
  const sourceLocale =
    preferredSourceLocale !== undefined && merged[preferredSourceLocale] !== undefined
      ? preferredSourceLocale
      : merged["en"] !== undefined
        ? "en"
        : merged["en-US"] !== undefined
          ? "en-US"
          : (locales[0] ?? "en")

  return { sourceLocale, catalogs: merged, detected }
}

const isI18nCallee = (ts: TsModule, expr: import("typescript").Expression): string | undefined => {
  if (ts.isIdentifier(expr) && expr.text === "t") return "t"
  if (ts.isPropertyAccessExpression(expr)) {
    const name = expr.name.text
    const obj = expr.expression
    if (name === "t" && ts.isIdentifier(obj) && (obj.text === "i18n" || obj.text === "i18next")) return `${obj.text}.t`
    if (name === "formatMessage" && ts.isIdentifier(obj) && obj.text === "intl") return "intl.formatMessage"
  }
  return undefined
}

/** Extract static `t("key")`, `i18n.t("key")`, and `intl.formatMessage({ id: "key" })` call sites. */
export const extractI18nCallSites = async (options: ExtractI18nCallsOptions): Promise<readonly I18nCallSite[]> => {
  const ts = await loadTs(options.ts)
  if (ts === undefined) return []
  const sf =
    options.sourceFile ??
    (options.source !== undefined
      ? ts.createSourceFile(options.filePath, options.source, ts.ScriptTarget.Latest, true, options.filePath.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
      : undefined)
  if (sf === undefined) return []

  const sites: I18nCallSite[] = []
  const visit = (node: TsNode): void => {
    if (ts.isCallExpression(node)) {
      const callee = isI18nCallee(ts, node.expression)
      const first = node.arguments[0]
      if (callee !== undefined && first !== undefined) {
        if (callee === "intl.formatMessage" && ts.isObjectLiteralExpression(first)) {
          for (const prop of first.properties) {
            if (ts.isPropertyAssignment(prop) && ts.isIdentifier(prop.name) && prop.name.text === "id") {
              if (ts.isStringLiteral(prop.initializer) || ts.isNoSubstitutionTemplateLiteral(prop.initializer)) {
                sites.push({ key: prop.initializer.text, file: options.filePath, line: lineOf(sf, prop.getStart(sf)), callee })
              }
            }
          }
        } else if (ts.isStringLiteral(first) || ts.isNoSubstitutionTemplateLiteral(first)) {
          sites.push({ key: first.text, file: options.filePath, line: lineOf(sf, first.getStart(sf)), callee })
        }
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return sites
}

/** Build an exact `I18nVerifyInput` ready for `verifyI18nCatalogs` from detected catalogs and call sites. */
export const buildI18nVerifyInput = (catalogsResult: ExtractI18nCatalogsResult, callSites: readonly I18nCallSite[]): I18nVerifyInput => {
  const keys = [...new Set(callSites.map((s) => s.key))].sort()
  return {
    sourceLocale: catalogsResult.sourceLocale,
    catalogs: catalogsResult.catalogs,
    ...(keys.length > 0 ? { dynamicKeys: [{ prefix: "", states: keys }] } : {}),
  }
}
