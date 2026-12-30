// lemmascript-exempt(io-adapter): P8a i18n verifier: dynamic state keys, CLDR plural completeness, placeholder parity, HTML/BiDi safety.
import { expandStatechart } from "../statechart/expand"
import { isI18nReportClean } from "./rules"
import type { I18nCatalogEntry, I18nFinding, I18nReport, I18nVerifyInput, PluralCategory } from "./types"

const CLDR_REQUIRED_PLURALS: Readonly<Record<string, readonly PluralCategory[]>> = {
  ar: ["zero", "one", "two", "few", "many", "other"],
  cs: ["one", "few", "many", "other"],
  cy: ["zero", "one", "two", "few", "many", "other"],
  da: ["one", "other"],
  de: ["one", "other"],
  en: ["one", "other"],
  es: ["one", "other"],
  fi: ["one", "other"],
  fr: ["one", "other"],
  he: ["one", "two", "many", "other"],
  id: ["other"],
  it: ["one", "other"],
  ja: ["other"],
  ko: ["other"],
  nb: ["one", "other"],
  nl: ["one", "other"],
  pl: ["one", "few", "many", "other"],
  pt: ["one", "other"],
  ru: ["one", "few", "many", "other"],
  sv: ["one", "other"],
  tr: ["one", "other"],
  uk: ["one", "few", "many", "other"],
  vi: ["other"],
  zh: ["other"],
}

/** Return the CLDR cardinal plural categories required for a BCP-47 locale tag. */
export const requiredCldrPlurals = (locale: string): readonly PluralCategory[] => {
  const normalized = locale.toLowerCase()
  const exact = CLDR_REQUIRED_PLURALS[normalized]
  if (exact !== undefined) return exact
  const base = normalized.split("-")[0] ?? normalized
  return CLDR_REQUIRED_PLURALS[base] ?? ["other"]
}

const RAW_HTML_PATTERN = /<\/?[a-zA-Z][a-zA-Z0-9-]*(?:\s[^>]*)?\/?>/
const UNSAFE_BIDI_PATTERN = /[\u202A-\u202E\u2066-\u2069]/

const extractPlaceholders = (text: string): string[] => {
  const found = new Set<string>()
  const braces = text.matchAll(/\{\{?\s*([A-Za-z0-9_.-]+)\s*\}?\}/g)
  for (const m of braces) {
    if (m[1] !== undefined) found.add(`{${m[1]}}`)
  }
  const printf = text.matchAll(/%(?:\d+\$)?[sdif]/g)
  for (const m of printf) {
    if (m[0] !== undefined) found.add(m[0])
  }
  return [...found].sort()
}

const checkStringSafety = (locale: string, key: string, value: string, allowHtml: ReadonlySet<string>, findings: I18nFinding[]): void => {
  if (!allowHtml.has(key) && RAW_HTML_PATTERN.test(value)) {
    findings.push({
      severity: "error",
      code: "raw-html",
      locale,
      key,
      message: `Catalog entry "${key}" in "${locale}" contains raw HTML.`,
    })
  }
  if (UNSAFE_BIDI_PATTERN.test(value)) {
    findings.push({
      severity: "error",
      code: "unsafe-bidi",
      locale,
      key,
      message: `Catalog entry "${key}" in "${locale}" contains unsafe BiDi override/isolate control characters.`,
    })
  }
}

const isPluralMap = (entry: I18nCatalogEntry): entry is Readonly<Partial<Record<PluralCategory, string>>> =>
  typeof entry === "object" && entry !== null

const entrySampleStrings = (entry: I18nCatalogEntry): string[] => (typeof entry === "string" ? [entry] : Object.values(entry).filter((v): v is string => typeof v === "string"))

const checkPlaceholderParity = (
  locale: string,
  key: string,
  sourceEntry: I18nCatalogEntry,
  targetEntry: I18nCatalogEntry,
  findings: I18nFinding[]
): void => {
  const sourcePlaceholders = new Set<string>()
  for (const s of entrySampleStrings(sourceEntry)) {
    for (const p of extractPlaceholders(s)) sourcePlaceholders.add(p)
  }
  if (typeof targetEntry === "string") {
    const targetSet = new Set(extractPlaceholders(targetEntry))
    const missing = [...sourcePlaceholders].filter((p) => !targetSet.has(p)).sort()
    const extra = [...targetSet].filter((p) => !sourcePlaceholders.has(p)).sort()
    if (missing.length > 0 || extra.length > 0) {
      findings.push({
        severity: "error",
        code: "placeholder-mismatch",
        locale,
        key,
        message: `Placeholder mismatch for "${key}" in "${locale}" (missing: [${missing.join(", ")}], extra: [${extra.join(", ")}]).`,
      })
    }
    return
  }
  for (const [cat, text] of Object.entries(targetEntry)) {
    if (typeof text !== "string") continue
    const targetSet = new Set(extractPlaceholders(text))
    const extra = [...targetSet].filter((p) => !sourcePlaceholders.has(p)).sort()
    if (extra.length > 0) {
      findings.push({
        severity: "error",
        code: "placeholder-mismatch",
        locale,
        key: `${key}.${cat}`,
        message: `Extra placeholder(s) [${extra.join(", ")}] in plural form "${cat}" for "${key}" (${locale}).`,
      })
    }
  }
  if (typeof targetEntry.other === "string") {
    const otherSet = new Set(extractPlaceholders(targetEntry.other))
    const missing = [...sourcePlaceholders].filter((p) => !otherSet.has(p)).sort()
    if (missing.length > 0) {
      findings.push({
        severity: "error",
        code: "placeholder-mismatch",
        locale,
        key: `${key}.other`,
        message: `Plural form "other" for "${key}" (${locale}) is missing placeholder(s) [${missing.join(", ")}].`,
      })
    }
  }
}

/** Verify P8a i18n catalogs across reachable state-driven keys, CLDR plurals, placeholders, raw HTML, and BiDi overrides. */
export const verifyI18nCatalogs = (input: I18nVerifyInput): I18nReport => {
  const findings: I18nFinding[] = []
  const locales = Object.keys(input.catalogs).sort()
  const allowHtml = new Set(input.allowHtmlKeys ?? [])
  const sourceCatalog = input.catalogs[input.sourceLocale] ?? {}

  // Expand dynamic keys across explicit states and/or reachable statechart nodes.
  const dynamicKeys: string[] = []
  for (const spec of input.dynamicKeys ?? []) {
    const states = new Set<string>(spec.states ?? [])
    if (spec.chart !== undefined) {
      const expanded = expandStatechart(spec.chart)
      for (const cfg of expanded.configurations) {
        for (const nodeId of cfg.activeNodes) states.add(nodeId)
      }
    }
    const suffix = spec.suffix ?? ""
    for (const st of [...states].sort()) {
      dynamicKeys.push(`${spec.prefix}${st}${suffix}`)
    }
  }
  const uniqueDynamicKeys = [...new Set(dynamicKeys)].sort()

  for (const locale of locales) {
    const catalog = input.catalogs[locale] ?? {}
    const reqPlurals = requiredCldrPlurals(locale)

    // 1. Dynamic state-driven key exhaustiveness.
    for (const key of uniqueDynamicKeys) {
      if (catalog[key] === undefined) {
        findings.push({
          severity: "error",
          code: "missing-dynamic-key",
          locale,
          key,
          message: `Dynamic state key "${key}" is missing from locale "${locale}".`,
        })
      }
    }

    // 2. Source-to-target key parity + placeholder parity.
    if (locale !== input.sourceLocale) {
      for (const [key, sourceEntry] of Object.entries(sourceCatalog)) {
        const targetEntry = catalog[key]
        if (targetEntry === undefined) {
          findings.push({
            severity: "error",
            code: "missing-locale-key",
            locale,
            key,
            message: `Key "${key}" present in source locale "${input.sourceLocale}" is missing from "${locale}".`,
          })
          continue
        }
        checkPlaceholderParity(locale, key, sourceEntry, targetEntry, findings)
      }
    }

    // 3. CLDR plural completeness + raw HTML / unsafe BiDi checks.
    for (const [key, entry] of Object.entries(catalog)) {
      if (isPluralMap(entry)) {
        for (const cat of reqPlurals) {
          const val = entry[cat]
          if (typeof val !== "string" || val.length === 0) {
            findings.push({
              severity: "error",
              code: "missing-plural-category",
              locale,
              key,
              message: `Locale "${locale}" key "${key}" is missing required CLDR plural category "${cat}".`,
            })
          }
        }
        for (const [cat, val] of Object.entries(entry)) {
          if (typeof val === "string") checkStringSafety(locale, `${key}.${cat}`, val, allowHtml, findings)
        }
      } else {
        checkStringSafety(locale, key, entry, allowHtml, findings)
      }
    }
  }

  const errorCount = findings.filter((f) => f.severity === "error").length
  return {
    ok: isI18nReportClean(errorCount),
    checkedLocales: locales,
    checkedDynamicKeys: uniqueDynamicKeys,
    findings,
  }
}
