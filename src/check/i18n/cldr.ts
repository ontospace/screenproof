import { PLURAL_CATEGORIES, type I18nLocaleProfile, type PluralCategory } from "./types"

/** Resolve a supported locale using the current runtime's ICU/CLDR data. */
export const localeProfile = (locale: string): I18nLocaleProfile => {
  const [canonical] = Intl.getCanonicalLocales(locale)
  if (!canonical || Intl.PluralRules.supportedLocalesOf([canonical], { localeMatcher: "lookup" }).length === 0) {
    throw new RangeError(`Intl.PluralRules has no supported data for locale "${locale}".`)
  }
  const cardinal = new Intl.PluralRules(canonical, { localeMatcher: "lookup" }).resolvedOptions()
  const ordinal = new Intl.PluralRules(canonical, { localeMatcher: "lookup", type: "ordinal" }).resolvedOptions()
  return {
    requestedLocale: canonical,
    cardinalLocale: cardinal.locale,
    ordinalLocale: ordinal.locale,
    cardinal: PLURAL_CATEGORIES.filter((category) => cardinal.pluralCategories.includes(category)),
    ordinal: PLURAL_CATEGORIES.filter((category) => ordinal.pluralCategories.includes(category)),
  }
}

/** Return the runtime's CLDR cardinal categories for a supported BCP 47 locale. */
export const requiredCldrPlurals = (locale: string): readonly PluralCategory[] => localeProfile(locale).cardinal
