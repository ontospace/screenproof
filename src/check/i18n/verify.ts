import { canCertifyCatalog } from "./rules"
import { expandStatechart } from "../statechart/expand"
import type { StatechartFinding } from "../statechart/types"
import { localeProfile } from "./cldr"
import { decideKeyCoverage } from "./keys"
import { parseMessage, type MessagePart } from "./message"
import { checkMessagePlurals, checkMessageSafety, comparePlaceholders } from "./message-constraints"
import {
  I18N_RULE_ID,
  PLURAL_CATEGORIES,
  type DynamicKeySpec,
  type I18nCatalogEntry,
  type I18nCatalogLookup,
  type I18nFinding,
  type I18nKeyUse,
  type I18nLocaleCatalog,
  type I18nLocaleProfile,
  type I18nReport,
  type I18nSourceSite,
  type I18nVerifyInput,
} from "./types"

export { requiredCldrPlurals } from "./cldr"

type Details = Omit<I18nFinding, "ruleId" | "severity">
type AddFinding = (details: Details, severity?: I18nFinding["severity"]) => void
type Count = (obligations: number) => void
const DEFAULT_FORM = ""

const siteLocation = (site: I18nSourceSite): string => `${site.file}:${site.line}${site.column === undefined ? "" : `:${site.column}`}`

const chartUses = (spec: DynamicKeySpec, add: AddFinding, maxConfigurations?: number): I18nKeyUse[] => {
  const use = (state: string, path?: readonly string[], provisional?: boolean): I18nKeyUse => ({
    keys: [`${spec.prefix}${state}${spec.suffix ?? ""}`],
    inputs: { state },
    ...(path ? { path } : {}),
    ...(provisional ? { provisional } : {}),
  })
  const uses = new Map((spec.states ?? []).map((state) => [state, use(state)]))
  if (!spec.chart) {
    if (uses.size === 0) {
      add({ code: "incomplete-i18n", locale: "", key: spec.prefix, message: "Dynamic key pattern has no declared states or statechart." }, "inconclusive")
    }
    return [...uses.values()]
  }

  const chartFindings: StatechartFinding[] = []
  const model = expandStatechart(spec.chart, maxConfigurations === undefined ? undefined : { maxConfigurations }, chartFindings)
  if (model.inconclusive || model.initialKey === undefined) {
    const reason = chartFindings.map((finding) => finding.message).join(" ")
    add(
      {
        code: "incomplete-i18n",
        locale: "",
        key: spec.chart.id,
        message: `Dynamic keys for statechart "${spec.chart.id}" could not be checked exhaustively. ${reason}`,
      },
      "inconclusive"
    )
  }
  if (model.initialKey === undefined) return [...uses.values()]

  const outgoing = new Map<string, (typeof model.edges)[number][]>()
  for (const edge of model.edges) {
    const list = outgoing.get(edge.fromKey) ?? []
    list.push(edge)
    outgoing.set(edge.fromKey, list)
  }

  // First prefer a witness that does not depend on an abstract guard. Then
  // include possible additional states when checking coverage.
  for (const allowOpaqueGuards of [false, true]) {
    const paths = new Map<string, readonly string[]>([[model.initialKey, []]])
    for (const [from, path] of paths) {
      for (const edge of outgoing.get(from) ?? []) {
        if ((!allowOpaqueGuards && edge.guardAbstracted) || paths.has(edge.toKey)) continue
        paths.set(edge.toKey, [...path, edge.transitionId])
      }
    }
    for (const cfg of model.configurations) {
      const path = paths.get(cfg.key)
      if (!path) continue
      for (const state of cfg.activeNodes) {
        if (!uses.has(state)) uses.set(state, use(state, path, allowOpaqueGuards))
      }
    }
    if (!model.guardAbstracted) break
  }
  return [...uses.values()]
}

const describeUse = (use: I18nKeyUse): string => (use.keys.length === 1 ? `key "${use.keys[0]}"` : `fallback keys [${use.keys.map((key) => JSON.stringify(key)).join(", ")}]`)

const checkUse = (
  locale: string,
  catalog: I18nLocaleCatalog,
  use: I18nKeyUse,
  add: AddFinding,
  lookup?: I18nCatalogLookup,
  profile?: I18nLocaleProfile,
  catalogs: Readonly<Record<string, I18nLocaleCatalog>> = {}
): boolean => {
  if (use.keys.length === 0 && !use.symbolicKeys?.length) {
    add({ code: "incomplete-i18n", locale, key: "", message: "No candidate key was supplied for this translation use." }, "inconclusive")
    return false
  }
  const accepts = (key: string): boolean => {
    if (use.api !== "i18next" || !lookup) return Object.hasOwn(catalog, key)
    const raw = Object.hasOwn(lookup.raw, key) ? lookup.raw[key] : undefined
    if (typeof raw === "string" && (raw !== "" || use.emptyStringResolves !== false)) return true
    if (!use.plural) return false
    if (use.plural === "cardinal") {
      return Object.hasOwn(catalog, key) && typeof catalog[key] === "object"
    }
    if (!profile) return false
    const native = Object.hasOwn(catalog, key + "_ordinal") ? catalog[key + "_ordinal"] : undefined
    const cardinal = Object.hasOwn(catalog, key) ? catalog[key] : undefined
    return profile.ordinal.every((category) => {
      for (const forms of [native, cardinal]) {
        if (typeof forms !== "object" || !Object.hasOwn(forms, category)) continue
        const value = forms[category]
        if (typeof value === "string" && (value !== "" || use.emptyStringResolves !== false)) return true
      }
      return false
    })
  }
  const lookupKeyLength = [...Object.keys(catalog), ...Object.keys(lookup?.raw ?? {})].reduce((longest, key) => Math.max(longest, key.length), 0)
  const model = decideKeyCoverage({ use, accepts, currentLocale: locale, catalogs, lookupKeyLength })
  if (model.status === "covered") return true
  if (model.status === "unreachable") return false
  if (model.status === "inconclusive") {
    add(
      {
        code: "incomplete-i18n",
        locale,
        key: use.keys[0] ?? "",
        message: model.reason,
        ...(use.site ? { site: use.site, location: siteLocation(use.site) } : {}),
      },
      "inconclusive"
    )
    return false
  }
  const { keys, inputs } = model
  const key = keys[0] ?? ""
  add(
    {
      code: use.provisional ? "incomplete-i18n" : "missing-dynamic-key",
      locale,
      key,
      message: use.provisional
        ? `An abstract path may reach ${describeUse({ keys })} absent from "${locale}".`
        : `Translation ${describeUse({ keys })} is absent from "${locale}".`,
      ...(use.site ? { site: use.site, location: siteLocation(use.site) } : {}),
      counterexample: JSON.stringify({ locale, keys, inputs, path: use.path ?? [], ...(use.provisional ? { provisional: true } : {}) }),
    },
    use.provisional ? "inconclusive" : "error"
  )
  return true
}

interface ParsedCatalogEntry {
  readonly plural: boolean
  readonly forms: ReadonlyMap<string, readonly MessagePart[]>
}

const formKey = (key: string, form: string): string => (form === DEFAULT_FORM ? key : `${key}.${form}`)

const checkEntry = (
  locale: string,
  key: string,
  entry: I18nCatalogEntry,
  allowHtml: ReadonlySet<string>,
  profile: I18nLocaleProfile | undefined,
  pluralType: "cardinal" | "ordinal",
  add: AddFinding,
  count: Count
): ParsedCatalogEntry => {
  const plural = typeof entry !== "string"
  const forms = new Map<string, readonly MessagePart[]>()
  const examined = (code: Details["code"], form: string, message: string, detail?: unknown, severity?: I18nFinding["severity"]): void =>
    add(
      {
        code,
        locale,
        key: formKey(key, form),
        message: `${locale}:${formKey(key, form)}: ${message}`,
        ...(detail === undefined ? {} : { counterexample: JSON.stringify(detail) }),
      },
      severity
    )
  if (plural && (!entry || typeof entry !== "object" || Array.isArray(entry))) {
    examined("incomplete-i18n", DEFAULT_FORM, "Expected a string or a CLDR plural map.", undefined, "inconclusive")
    return { plural, forms }
  }
  if (plural && profile) {
    for (const category of profile[pluralType]) {
      count(1)
      const value = Object.hasOwn(entry, category) ? entry[category] : undefined
      if (typeof value !== "string" || value.length === 0) {
        examined("missing-plural-category", DEFAULT_FORM, `Missing required CLDR plural category "${category}".`, {
          locale,
          key,
          category,
          type: pluralType,
          resolvedLocale: pluralType === "cardinal" ? profile.cardinalLocale : profile.ordinalLocale,
        })
      }
    }
  }
  const rawForms = typeof entry === "string" ? [[DEFAULT_FORM, entry] as const] : Object.entries(entry)
  for (const [form, message] of rawForms) {
    if (typeof message !== "string" || (plural && !PLURAL_CATEGORIES.some((category) => category === form))) {
      examined("invalid-message", form, "Expected a valid plural category and a string message.", { form, value: message })
      continue
    }
    const parsed = parseMessage(message)
    count(1)
    if (parsed.problem) {
      examined(
        parsed.problem.startsWith("Message nesting exceeds") || parsed.problem.startsWith("Unsupported format") ? "incomplete-i18n" : "invalid-message",
        form,
        parsed.problem,
        { message },
        parsed.problem.startsWith("Message nesting exceeds") || parsed.problem.startsWith("Unsupported format") ? "inconclusive" : "error"
      )
      continue
    }
    forms.set(form, parsed.parts)
    const safety = checkMessageSafety(parsed.parts, allowHtml.has(key) || allowHtml.has(formKey(key, form)))
    count(safety.checked)
    if (safety.incomplete) examined("incomplete-i18n", form, safety.incomplete, undefined, "inconclusive")
    if (safety.html) examined("raw-html", form, safety.html.message, safety.html.detail)
    if (safety.bidi) examined("unsafe-bidi", form, safety.bidi.message, safety.bidi.detail)
    if (!profile) continue
    const plurals = checkMessagePlurals(parsed.parts, profile)
    count(plurals.checked)
    for (const violation of plurals.violations) examined("missing-plural-category", form, violation.message, violation.detail)
  }
  return { forms, plural }
}

const checkParity = (locale: string, key: string, source: ParsedCatalogEntry, target: ParsedCatalogEntry, add: AddFinding, count: Count): void => {
  count(1)
  if (source.plural !== target.plural) {
    add({
      code: "placeholder-mismatch",
      locale,
      key,
      message: `Key "${key}" in "${locale}" has a different message kind from the source catalog.`,
      counterexample: JSON.stringify({ source: source.plural ? "plural" : "message", target: target.plural ? "plural" : "message" }),
    })
  }
  for (const [targetForm, targetParts] of target.forms) {
    const sourceForm = source.plural ? (source.forms.has(targetForm) ? targetForm : "other") : DEFAULT_FORM
    const sourceParts = source.forms.get(sourceForm)
    if (!sourceParts) continue
    const result = comparePlaceholders(sourceParts, targetParts)
    count(result.checked)
    if (result.incomplete) {
      add({ code: "incomplete-i18n", locale, key: formKey(key, targetForm), message: result.incomplete }, "inconclusive")
    }
    for (const violation of result.violations) {
      add({
        code: "placeholder-mismatch",
        locale,
        key: formKey(key, targetForm),
        message: `${locale}:${formKey(key, targetForm)}: ${violation.message}`,
        counterexample: JSON.stringify({ sourceForm, targetForm, arguments: violation.detail }),
      })
    }
  }
}

const isCatalog = (value: unknown): value is I18nLocaleCatalog => typeof value === "object" && value !== null && !Array.isArray(value)

const checkCatalogs = (
  input: I18nVerifyInput,
  add: AddFinding,
  count: Count
): {
  locales: string[]
  profiles: I18nLocaleProfile[]
  keys: string[]
} => {
  const locales = Object.keys(input.catalogs).sort()
  const allowHtml = new Set(input.allowHtmlKeys ?? [])
  const uses = [...(input.keyUses ?? [])]
  for (const spec of input.dynamicKeys ?? []) uses.push(...chartUses(spec, add, input.maxChartConfigurations))
  const keys = [...new Set(uses.flatMap((use) => use.keys))].sort()
  const profiles: I18nLocaleProfile[] = []
  const parsed = new Map<string, Map<string, ParsedCatalogEntry>>()
  const source = Object.hasOwn(input.catalogs, input.sourceLocale) ? input.catalogs[input.sourceLocale] : undefined
  if (!isCatalog(source)) {
    add({ code: "incomplete-i18n", locale: input.sourceLocale, key: "", message: `Source locale "${input.sourceLocale}" has no catalog.` }, "inconclusive")
  }

  for (const locale of locales) {
    const catalog = input.catalogs[locale]
    if (!isCatalog(catalog)) {
      add({ code: "incomplete-i18n", locale, key: "", message: `Locale "${locale}" has an invalid catalog.` }, "inconclusive")
      continue
    }
    let profile: I18nLocaleProfile | undefined
    try {
      profile = localeProfile(locale)
      profiles.push(profile)
    } catch (error) {
      add({ code: "incomplete-i18n", locale, key: "", message: String(error) }, "inconclusive")
    }
    const lookup = input.lookups && Object.hasOwn(input.lookups, locale) ? input.lookups[locale] : undefined
    for (const use of uses) {
      if (use.locales && !use.locales.includes(locale)) continue
      if (checkUse(locale, catalog, use, add, lookup, profile, input.catalogs)) count(1)
    }
    const entries = new Map<string, ParsedCatalogEntry>()
    parsed.set(locale, entries)
    for (const [key, value] of Object.entries(catalog)) entries.set(key, checkEntry(locale, key, value, allowHtml, profile, lookup?.nativePlurals[key] ?? "cardinal", add, count))
  }
  for (const use of uses) {
    const absentLocales = use.locales?.filter((locale) => !Object.hasOwn(input.catalogs, locale)) ?? []
    for (const locale of absentLocales) {
      add(
        {
          code: "incomplete-i18n",
          locale,
          key: use.keys[0] ?? "",
          message: `Translation requests locale "${locale}", which has no detected catalog.`,
          ...(use.site ? { site: use.site, location: siteLocation(use.site) } : {}),
        },
        "inconclusive"
      )
    }
  }

  const sourceEntries = parsed.get(input.sourceLocale) ?? new Map<string, ParsedCatalogEntry>()
  for (const [locale, targetEntries] of parsed) {
    if (locale === input.sourceLocale) continue
    for (const [key, sourceEntry] of sourceEntries) {
      count(1)
      const targetEntry = targetEntries.get(key)
      if (!targetEntry) {
        add({
          code: "missing-locale-key",
          locale,
          key,
          message: `Key "${key}" present in source locale "${input.sourceLocale}" is missing from "${locale}".`,
          counterexample: JSON.stringify({ locale, key, sourceLocale: input.sourceLocale }),
        })
        continue
      }
      checkParity(locale, key, sourceEntry, targetEntry, add, count)
    }
  }
  return { locales, profiles, keys }
}

/** Check coverage of translation calls, CLDR categories and message constraints over finite catalogs. */
export const verifyI18nCatalogs = (input: I18nVerifyInput): I18nReport => {
  const findings: I18nFinding[] = []
  let checkedObligations = 0
  const add: AddFinding = (details, severity = "error") => {
    findings.push({ ...details, ruleId: I18N_RULE_ID, severity })
  }
  for (const open of input?.openObligations ?? []) {
    add({ code: "incomplete-i18n", key: "", locale: "", message: open.reason, location: open.location, ...(open.site ? { site: open.site } : {}) }, "inconclusive")
  }
  const validInput = input && isCatalog(input.catalogs) && typeof input.sourceLocale === "string"
  if (!validInput) add({ code: "incomplete-i18n", key: "", locale: "", message: "Expected sourceLocale and a locale catalog map." }, "inconclusive")
  const { locales, profiles, keys } = validInput ? checkCatalogs(input, add, (count) => (checkedObligations += count)) : { locales: [], profiles: [], keys: [] }
  return {
    ok: canCertifyCatalog(
      checkedObligations,
      findings.some((finding) => finding.severity !== "warning")
    ),
    inconclusive: checkedObligations === 0 || findings.some((finding) => finding.severity === "inconclusive"),
    checkedLocales: locales,
    checkedDynamicKeys: keys,
    checkedObligations,
    localeProfiles: profiles,
    findings,
  }
}
