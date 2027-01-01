import { expect, test } from "bun:test"
import { corePlugin, runPlugin, type VerificationReceipt } from "../src/authoring"
import { requiredCldrPlurals, verifyI18nCatalogs } from "../src/check/i18n"
import type { Statechart } from "../src/check/statechart"

const rule = "core/i18n-cldr"
const config = { extends: [], rules: { [rule]: "error" } } as const
const run = async (files: Readonly<Record<string, string>>) => runPlugin(corePlugin, files, { config })
const claims = (report: VerificationReceipt) => report.proved.filter((claim) => claim.ruleId === rule)

test("locale categories match the current ICU runtime across families and regions", () => {
  for (const locale of ["ar", "be", "br", "cy", "fr", "he", "ja", "mt", "pt-PT", "pt-BR", "sr-Latn", "sl", "zh-Hant-TW"]) {
    const runtime = new Intl.PluralRules(locale, { localeMatcher: "lookup" })
    expect([...requiredCldrPlurals(locale)].sort()).toEqual([...runtime.resolvedOptions().pluralCategories].sort())
    for (const n of [0, 1, 2, 3, 4, 5, 11, 21, 100, 1_000_000, 0.1, 1.2, 2.5]) {
      expect(requiredCldrPlurals(locale)).toContain(runtime.select(n))
    }
  }
  expect(() => requiredCldrPlurals("zz-ZZ")).toThrow(RangeError)
  const report = verifyI18nCatalogs({ sourceLocale: "en", catalogs: { en: { title: "Hello" }, "zz-ZZ": { title: "Hello" } } })
  expect(report).toMatchObject({ ok: false, inconclusive: true, localeProfiles: [expect.objectContaining({ cardinalLocale: "en" })] })
  expect(report.findings).toEqual([expect.objectContaining({ ruleId: rule, severity: "inconclusive", locale: "zz-ZZ" })])
})

test("checks every plural form, including non-other placeholder requirements in a locale absent from the old table", () => {
  const en = { one: "{count} message for {name}", other: "{count} messages for {name}" }
  const sl = { one: "{name}: {count}", two: "dve za {name}", few: "{name}: {count}", other: "{name}: {count}" }
  const broken = verifyI18nCatalogs({ sourceLocale: "en", catalogs: { en: { inbox: en }, sl: { inbox: sl } } })
  expect(broken.findings.map((f) => [f.ruleId, f.code, f.key])).toEqual([[rule, "placeholder-mismatch", "inbox.two"]])
  expect(JSON.parse(broken.findings[0]!.counterexample!)).toEqual({
    sourceForm: "other",
    targetForm: "two",
    arguments: { missing: ["{count}"], extra: [], branches: [] },
  })
  expect(verifyI18nCatalogs({ sourceLocale: "en", catalogs: { en: { inbox: en }, sl: { inbox: { ...sl, two: "{count} za {name}" } } } }).ok).toBe(true)
})

test("parses nested ICU alternatives and printf signatures, and allows argument placement changes with the same meaning", () => {
  const source = "{gender, select, a {{who} said {value, number}} other {{who} said {value, number}}} %s %d %%s"
  const safe = "{who} {gender, select, a {{value, number}} other {{value, number}}} %2$d %1$s %%d"
  const check = (target: string) => verifyI18nCatalogs({ sourceLocale: "en", catalogs: { en: { prompt: source }, de: { prompt: target } } })
  expect(check(safe).ok).toBe(true)
  const unsafe = check(safe.replace("a {{value, number}}", "a {{value, date}}"))
  expect(unsafe.findings).toEqual([expect.objectContaining({ code: "placeholder-mismatch", key: "prompt" })])
  expect(JSON.parse(unsafe.findings[0]!.counterexample!).arguments).toMatchObject({
    missing: ["{value, number}"],
    extra: ["{value, date}"],
    branches: [{ selector: ["gender", "select", 0], label: "a" }],
  })
  const printf = check(safe.replace("%2$d %1$s", "%d %s"))
  expect(JSON.parse(printf.findings[0]!.counterexample!).arguments.missing).toEqual(["%1$s", "%2$d"])
})

test("checks ICU ordinal branches, raw markup tokens, and balanced BiDi isolates independently", () => {
  const input = {
    sourceLocale: "en",
    catalogs: {
      en: {
        ordinal: "{n, selectordinal, one {#st} two {#nd} few {#rd} other {#th}}",
        notice: "{status, select, waiting {\u2068{detail}\u2069} other {\u2067{detail}\u2069}}",
        html: "2 < 3 and &lt;em&gt;",
      },
    },
  } as const
  expect(verifyI18nCatalogs(input).ok).toBe(true)
  const unsafe = verifyI18nCatalogs({
    ...input,
    catalogs: {
      en: {
        ...input.catalogs.en,
        ordinal: input.catalogs.en.ordinal.replace("few {#rd} ", ""),
        notice: input.catalogs.en.notice.replace("{detail}\u2069", "{detail}\n\u2069"),
        html: "<img title='a > b'>",
      },
    },
  })
  expect(unsafe.findings.map((finding) => finding.code)).toEqual(["missing-plural-category", "unsafe-bidi", "raw-html"])
  expect(JSON.parse(unsafe.findings[0]!.counterexample!)).toMatchObject({ type: "selectordinal", category: "few" })
  expect(JSON.parse(unsafe.findings[1]!.counterexample!)).toMatchObject({ codePoint: "U+2068", offset: 0 })
  expect(JSON.parse(unsafe.findings[2]!.counterexample!)).toMatchObject({ token: "<img title='a > b'>", offset: 0 })
  expect(verifyI18nCatalogs({ ...input, allowHtmlKeys: ["html"], catalogs: { en: { ...input.catalogs.en, html: "<em>Okay</em>" } } }).ok).toBe(true)
})

test("authored statechart reachability yields a concrete trace, and capped or abstract siblings stay open", async () => {
  const chart: Statechart = {
    id: "delivery",
    initial: "queued",
    nodes: [
      { id: "queued", kind: "atomic" },
      { id: "sent", kind: "atomic" },
      { id: "ignored", kind: "atomic" },
    ],
    transitions: [
      { id: "send-transition", from: "queued", to: "sent", kind: "normal", event: "SEND" },
      { id: "inactive", from: "queued", to: "ignored", kind: "normal", event: "FAIL", guard: "valid && !valid" },
    ],
  }
  const model = { sourceLocale: "en", catalogs: { en: { "stage.queued": "Queued", "stage.sent": "Sent" } }, dynamicKeys: [{ prefix: "stage.", chart }] }
  const valid = await run({ "delivery.i18n.json": JSON.stringify(model) })
  expect(claims(valid)).toEqual([expect.objectContaining({ ruleId: rule, subject: rule, level: "model-checked" })])
  const invalid = await run({ "delivery.i18n.json": JSON.stringify({ ...model, catalogs: { en: { "stage.queued": "Queued" } } }) })
  expect(invalid.findings).toEqual([expect.objectContaining({ code: rule, severity: "error", level: "model-checked" })])
  expect(JSON.parse(invalid.findings[0]!.counterexample!)).toMatchObject({ keys: ["stage.sent"], inputs: { state: "sent" }, path: ["send-transition"] })
  const capped = await run({ "delivery.i18n.json": JSON.stringify(model), "capped.i18n.json": JSON.stringify({ ...model, maxChartConfigurations: 1 }) })
  expect(capped.findings).toEqual([expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("maxConfigurations=1") })])
  expect(claims(capped)).toEqual([])
  const guard = { ...chart, transitions: [{ ...chart.transitions[0]!, guard: "hasPermit" }] }
  const unknown = verifyI18nCatalogs({ ...model, catalogs: { en: { "stage.queued": "Queued" } }, dynamicKeys: [{ prefix: "stage.", chart: guard }] })
  expect(unknown.findings[0]).toMatchObject({ code: "incomplete-i18n", severity: "inconclusive" })
  expect(JSON.parse(unknown.findings[0]!.counterexample!)).toMatchObject({ provisional: true, path: ["send-transition"] })
})

test("valid auto-detected catalogs cannot hide malformed files or locale merge collisions", async () => {
  const files = { "messages/en.json": '{"hello":"Hello"}', "messages/de.json": "{" }
  const bad = await run(files)
  expect(bad.findings).toEqual([expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", location: "messages/de.json" })])
  expect(claims(bad)).toEqual([])
  const duplicate = await run({ "messages/en.json": '{"common":{"hello":"Hello"}}', "messages/en/common.json": '{"hello":"Different"}' })
  expect(duplicate.findings).toEqual([
    expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("More than one locale file") }),
  ])
  expect(claims(duplicate)).toEqual([])
})
