import { PLURAL_CATEGORIES, type I18nCatalogEntry, type I18nCatalogLookup, type I18nLocaleCatalog, type I18nOpenObligation } from "../check/i18n/types"

/** One detected locale JSON file, flattened according to its namespace. */
export interface DetectedLocaleCatalog {
  readonly locale: string
  readonly file: string
  readonly namespace?: string
  readonly catalog: I18nLocaleCatalog
}

export interface ExtractI18nCatalogsResult {
  readonly sourceLocale: string
  readonly catalogs: Readonly<Record<string, I18nLocaleCatalog>>
  readonly detected: readonly DetectedLocaleCatalog[]
  readonly lookups?: Readonly<Record<string, I18nCatalogLookup>>
  readonly openObligations?: readonly I18nOpenObligation[]
}

const PLURAL = new Set<string>(PLURAL_CATEGORIES)
const LOCALE_PATH = /(?:^|\/)(?:locales|messages|i18n|translations)\/([A-Za-z]{2,3}(?:[-_][A-Za-z0-9]{1,8})*)(?:\/(.+?))?\.json$/i

const canonicalLocale = (locale: string): string => {
  const bcp47 = locale.replaceAll("_", "-")
  try {
    return Intl.getCanonicalLocales(bcp47)[0] ?? bcp47
  } catch {
    return bcp47
  }
}

const object = (value: unknown): value is Record<string, unknown> => typeof value === "object" && value !== null && !Array.isArray(value)

const flatten = (raw: unknown, prefix: string, onProblem?: (reason: string) => void): Record<string, I18nCatalogEntry> => {
  const out = Object.create(null) as Record<string, I18nCatalogEntry>
  const enter = (value: unknown, key: string, depth: number): void => {
    if (depth > 128) {
      onProblem?.(`Catalog entry "${key}" exceeds 128 nested levels.`)
      return
    }
    if (typeof value === "string" || (key && object(value) && Object.keys(value).length > 0 && Object.keys(value).every((form) => PLURAL.has(form)))) {
      if (Object.hasOwn(out, key)) onProblem?.(`Catalog has conflicting definitions for flattened key "${key}".`)
      out[key] = value as I18nCatalogEntry
      return
    }
    if (object(value) || Array.isArray(value)) {
      for (const [field, next] of Object.entries(value)) enter(next, key ? `${key}.${field}` : field, depth + 1)
      return
    }
    onProblem?.(`Catalog entry "${key}" is not a string, plural map, or message container.`)
  }
  // A file's root is a message container even if all keys resemble plural forms.
  if (object(raw)) {
    for (const [key, value] of Object.entries(raw)) enter(value, prefix ? `${prefix}.${key}` : key, 1)
  }
  return out
}

/** Flatten nested catalog objects and arrays while preserving CLDR plural maps. */
export const flattenLocaleObject = (raw: Readonly<Record<string, unknown>>, prefix = ""): I18nLocaleCatalog => flatten(raw, prefix)

/** Discover common locale and locale/namespace JSON paths. */
export const detectLocaleFromPath = (filePath: string): { readonly locale: string; readonly namespace?: string } | undefined => {
  const matched = LOCALE_PATH.exec(filePath.replaceAll("\\", "/"))
  if (!matched?.[1]) return undefined
  const locale = canonicalLocale(matched[1])
  const namespace = matched[2]
  return namespace ? { locale, namespace } : { locale }
}

/** Parse locale JSON catalogs under locales, messages, i18n or translations. */
export const extractI18nCatalogs = (files: readonly { readonly filePath: string; readonly content: string }[], preferredSourceLocale?: string): ExtractI18nCatalogsResult => {
  const detected: DetectedLocaleCatalog[] = []
  const openObligations: I18nOpenObligation[] = []
  const merged = Object.create(null) as Record<string, Record<string, I18nCatalogEntry>>
  for (const file of files) {
    const meta = detectLocaleFromPath(file.filePath)
    if (!meta) continue
    const issue = (reason: string): void => {
      openObligations.push({ location: file.filePath, reason })
    }
    let parsed: unknown
    try {
      parsed = JSON.parse(file.content)
    } catch (error) {
      issue(`Cannot parse locale catalog for "${meta.locale}": ${String(error)}.`)
      continue
    }
    if (!object(parsed)) {
      issue(`Expected locale catalog "${meta.locale}" to contain a JSON object.`)
      continue
    }
    const prefix = meta.namespace === "translation" ? "" : (meta.namespace ?? "")
    const catalog = flatten(parsed, prefix, issue)
    detected.push({ ...meta, file: file.filePath, catalog })
    const existing = merged[meta.locale] ?? (Object.create(null) as Record<string, I18nCatalogEntry>)
    for (const [key, value] of Object.entries(catalog)) {
      if (Object.hasOwn(existing, key)) issue(`More than one locale file defines "${key}" in "${meta.locale}".`)
      existing[key] = value
    }
    merged[meta.locale] = existing
  }
  const locales = Object.keys(merged).sort()
  const sourceLocale =
    preferredSourceLocale !== undefined
      ? canonicalLocale(preferredSourceLocale)
      : Object.hasOwn(merged, "en")
        ? "en"
        : Object.hasOwn(merged, "en-US")
          ? "en-US"
          : (locales[0] ?? "en")
  return { sourceLocale, catalogs: merged, detected, ...(openObligations.length ? { openObligations } : {}) }
}

const NATIVE_PLURAL = /^(.*)_(zero|one|two|few|many|other)$/

/** Lower i18next JSON v4's suffixed forms to the shared catalog model. */
export const mergeI18nextForms = (input: ExtractI18nCatalogsResult, countKeys: ReadonlySet<string>): ExtractI18nCatalogsResult => {
  const bases = new Set(countKeys)
  const observed = new Map<string, Set<string>>()
  for (const catalog of Object.values(input.catalogs)) {
    for (const [key, value] of Object.entries(catalog)) {
      const match = NATIVE_PLURAL.exec(key)
      if (!match?.[1] || !match[2] || typeof value !== "string") continue
      const categories = observed.get(match[1]) ?? new Set()
      categories.add(match[2])
      observed.set(match[1], categories)
    }
  }
  for (const [key, forms] of observed) if (forms.has("other") && forms.size > 1) bases.add(key)
  const catalogs = Object.create(null) as Record<string, I18nLocaleCatalog>
  const lookups = Object.create(null) as Record<string, I18nCatalogLookup>
  const openObligations = [...(input.openObligations ?? [])]
  for (const [locale, catalog] of Object.entries(input.catalogs)) {
    const combined = new Map<string, I18nCatalogEntry>(Object.entries(catalog))
    const forms = new Map<string, Map<string, string>>()
    const nativePlurals = Object.create(null) as Record<string, "cardinal" | "ordinal">
    for (const [key, value] of Object.entries(catalog)) {
      const match = NATIVE_PLURAL.exec(key)
      if (!match?.[1] || !match[2] || !bases.has(match[1]) || typeof value !== "string") continue
      const entry = forms.get(match[1]) ?? new Map<string, string>()
      entry.set(match[2], value)
      forms.set(match[1], entry)
      combined.delete(key)
    }
    for (const [base, plural] of forms) {
      const previous = combined.get(base)
      if (typeof previous === "object") {
        openObligations.push({ location: `${locale}:${base}`, reason: "Both a plural map and suffixed i18next plural messages define this key." })
        continue
      }
      combined.set(base, Object.fromEntries(plural))
      nativePlurals[base] = base.endsWith("_ordinal") ? "ordinal" : "cardinal"
    }
    catalogs[locale] = Object.fromEntries(combined)
    lookups[locale] = { raw: catalog, nativePlurals }
  }
  return { ...input, catalogs, lookups, ...(openObligations.length ? { openObligations } : {}) }
}
