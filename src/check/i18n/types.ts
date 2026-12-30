// lemmascript-exempt(io-adapter): Type contracts for P8a dynamic i18n key exhaustiveness, CLDR plurals, placeholder parity, HTML/BiDi safety.
import type { Statechart } from "../statechart/types"

/** CLDR cardinal plural categories. */
export type PluralCategory = "zero" | "one" | "two" | "few" | "many" | "other"

/** A catalog entry is either a plain message string or a CLDR plural map. */
export type I18nCatalogEntry = string | Readonly<Partial<Record<PluralCategory, string>>>

/** One locale's translation catalog. */
export type I18nLocaleCatalog = Readonly<Record<string, I18nCatalogEntry>>

/** Dynamic state-driven key pattern such as `prefix.${state}`. */
export interface DynamicKeySpec {
  readonly prefix: string
  readonly suffix?: string
  readonly states?: readonly string[]
  readonly chart?: Statechart
}

/** Input specification for P8a i18n verification. */
export interface I18nVerifyInput {
  readonly sourceLocale: string
  readonly catalogs: Readonly<Record<string, I18nLocaleCatalog>>
  readonly dynamicKeys?: readonly DynamicKeySpec[]
  readonly allowHtmlKeys?: readonly string[]
}

/** Machine-readable finding codes emitted by `verifyI18nCatalogs`. */
export type I18nFindingCode =
  | "missing-dynamic-key"
  | "missing-locale-key"
  | "missing-plural-category"
  | "placeholder-mismatch"
  | "raw-html"
  | "unsafe-bidi"

/** One i18n verification finding. */
export interface I18nFinding {
  readonly severity: "error" | "warning"
  readonly code: I18nFindingCode
  readonly locale: string
  readonly key: string
  readonly message: string
}

/** Result of P8a i18n verification. */
export interface I18nReport {
  readonly ok: boolean
  readonly checkedLocales: readonly string[]
  readonly checkedDynamicKeys: readonly string[]
  readonly findings: readonly I18nFinding[]
}
