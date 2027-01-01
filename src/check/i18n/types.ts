// Contracts for the finite locale catalog and translation key verifier.
import type { Statechart } from "../statechart/types"

export const I18N_RULE_ID = "core/i18n-cldr"

/** CLDR plural categories, in canonical display order. */
export const PLURAL_CATEGORIES = ["zero", "one", "two", "few", "many", "other"] as const
export type PluralCategory = (typeof PLURAL_CATEGORIES)[number]

/** A catalog entry is either a message string or a CLDR cardinal plural map. */
export type I18nCatalogEntry = string | Readonly<Partial<Record<PluralCategory, string>>>
export type I18nLocaleCatalog = Readonly<Record<string, I18nCatalogEntry>>

/** Dynamic state-driven key pattern such as `prefix.${state}`. */
export interface DynamicKeySpec {
  readonly prefix: string
  readonly suffix?: string
  readonly states?: readonly string[]
  readonly chart?: Statechart
}

export interface I18nSourceSite {
  readonly file: string
  readonly line: number
  readonly callee: string
  readonly column?: number
}

/** A concrete execution of one translation call. The keys form an ordered fallback list. */
export interface I18nKeyUse {
  readonly keys: readonly string[]
  readonly api?: "i18next" | "next-intl" | "react-intl" | "ambient"
  readonly plural?: "cardinal" | "ordinal"
  readonly emptyStringResolves?: boolean
  /** Concatenation terms for fallbacks that depend on guarded, open string inputs. */
  readonly symbolicKeys?: readonly I18nKeyTerm[]
  readonly guards?: readonly I18nCatalogGuard[]
  readonly site?: I18nSourceSite
  readonly inputs?: Readonly<Record<string, string>>
  readonly path?: readonly string[]
  readonly provisional?: boolean
  readonly locales?: readonly string[]
}

export interface I18nFreeString {
  readonly input: string
  readonly excludes: readonly string[]
}

export type I18nKeyTerm = readonly (string | I18nFreeString)[]

export interface I18nCatalogGuard {
  readonly term: I18nKeyTerm
  readonly expected: boolean
  readonly locale?: string
}

export interface I18nOpenObligation {
  readonly location: string
  readonly reason: string
  readonly site?: I18nSourceSite
}

/** Exact source keys and group kind for i18next JSON v4 after normalization. */
export interface I18nCatalogLookup {
  readonly raw: I18nLocaleCatalog
  readonly nativePlurals: Readonly<Record<string, "cardinal" | "ordinal">>
}

/** Input to the catalog decision procedure. */
export interface I18nVerifyInput {
  readonly sourceLocale: string
  readonly catalogs: Readonly<Record<string, I18nLocaleCatalog>>
  readonly lookups?: Readonly<Record<string, I18nCatalogLookup>>
  readonly dynamicKeys?: readonly DynamicKeySpec[]
  readonly keyUses?: readonly I18nKeyUse[]
  readonly allowHtmlKeys?: readonly string[]
  readonly openObligations?: readonly I18nOpenObligation[]
  readonly maxChartConfigurations?: number
}

export type I18nFindingCode =
  | "missing-dynamic-key"
  | "missing-locale-key"
  | "missing-plural-category"
  | "placeholder-mismatch"
  | "invalid-message"
  | "raw-html"
  | "unsafe-bidi"
  | "incomplete-i18n"

export interface I18nFinding {
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: I18nFindingCode
  readonly ruleId: typeof I18N_RULE_ID
  readonly locale: string
  readonly key: string
  readonly message: string
  readonly location?: string
  readonly site?: I18nSourceSite
  readonly counterexample?: string
}

export interface I18nLocaleProfile {
  readonly requestedLocale: string
  readonly cardinalLocale: string
  readonly ordinalLocale: string
  readonly cardinal: readonly PluralCategory[]
  readonly ordinal: readonly PluralCategory[]
}

export interface I18nReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly checkedLocales: readonly string[]
  readonly checkedDynamicKeys: readonly string[]
  readonly checkedObligations: number
  readonly localeProfiles: readonly I18nLocaleProfile[]
  readonly findings: readonly I18nFinding[]
}
