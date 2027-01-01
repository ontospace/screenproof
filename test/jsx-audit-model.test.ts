import { describe, expect, test } from "bun:test"
import { syntax } from "../src/standard/syntax"
import { auditBundleSecurity, auditJsxDirectory, type JsxAuditOptions } from "../src/verify/jsx-audit"
import { DecisionEngine } from "../src/verify/jsx-audit/decision"
import { hasJavascriptScheme } from "../src/verify/jsx-audit/languages"
import { literal, not, op, Terms } from "../src/verify/hydration/terms"
import { findZ3Binary } from "../src/verify/smt"

const fixture = (files: Readonly<Record<string, string>>) => ({
  rootDir: "/synthetic/screenproof-audit",
  files: Object.keys(files),
  readFile: (file: string) => files[file],
})

const audit = async (sources: Readonly<Record<string, string>>, opts?: JsxAuditOptions) => {
  const project = fixture(sources)
  return auditJsxDirectory(project.rootDir, { ...opts, files: project.files, readFile: project.readFile })
}

const code = (report: Awaited<ReturnType<typeof audit>>, id: string) => report.issues.filter((issue) => issue.code === id)

describe("JSX element execution audit", () => {
  test("correlates emitted tag and props across a typed branch, a renamed factory import, and a spread", async () => {
    const source = [
      'import { createElement as build } from "react"',
      "const factory = { make: build }",
      "export function Panel({ compact }: { compact: boolean }) {",
      '  const Tag = compact ? "button" : "div"',
      '  const keyboard = compact ? {} : { ["onKey" + "Down"]() {} }',
      "  const attrs = { onClick() {}, ...keyboard }",
      "  return factory.make(Tag, attrs)",
      "}",
    ].join("\n")
    const safe = await audit({ "Panel.tsx": source })
    expect(code(safe, "non-control-click")).toEqual([])
    expect(safe.proved).toEqual(expect.arrayContaining([expect.objectContaining({ ruleId: "non-control-click", subject: "Panel.tsx:7:10", level: "model-checked" })]))

    const unsafe = await audit({ "Panel.tsx": source.replace("compact ? {} : {", "compact ? {").replace('"Down"]() {} }', '"Down"]() {} } : {}') })
    expect(code(unsafe, "non-control-click")).toEqual([
      expect.objectContaining({
        severity: "error",
        level: "model-checked",
        file: "Panel.tsx",
        line: 7,
        column: 10,
        counterexample: expect.stringContaining("false"),
        message: expect.stringContaining("<div>"),
      }),
    ])
    expect(unsafe.proved.some((claim) => claim.ruleId === "non-control-click")).toBe(false)
  })

  test("does not attribute a shadowed createElement method to React", async () => {
    const report = await audit({
      "main.tsx": [
        'import { createElement as reactElement } from "react"',
        "const fake = { createElement(_kind: string, _props: object) { return null } }",
        'export const A = () => fake.createElement("div", { onClick() {} })',
        'export const B = () => reactElement("div", { onClick() {} })',
      ].join("\n"),
    })
    expect(code(report, "non-control-click").map(({ line, column, severity }) => ({ line, column, severity }))).toEqual([{ line: 4, column: 46, severity: "error" }])
  })

  test("preserves returns, alias mutations, and own-property overwrite order", async () => {
    const source = [
      "export function View(enabled: boolean) {",
      '  const raw = { __html: "example" }',
      "  const config = { dangerouslySetInnerHTML: raw }",
      "  const renamed = config",
      "  if (!enabled) return <style {...config} />",
      "  renamed.dangerouslySetInnerHTML = null as any",
      "  return <div {...config} />",
      "}",
    ].join("\n")
    const safe = await audit({ "View.tsx": source })
    expect(code(safe, "dangerous-html")).toEqual([])
    expect(safe.proved.filter((claim) => claim.ruleId === "dangerous-html").map(({ line }) => line)).toEqual([5, 7])
    const unsafe = await audit({ "View.tsx": source.replace("null as any", "raw") })
    expect(code(unsafe, "dangerous-html")).toEqual([
      expect.objectContaining({ severity: "error", level: "model-checked", file: "View.tsx", line: 7, column: 15, counterexample: expect.stringContaining("true") }),
    ])

    const unreachable = await audit({ "View.tsx": `export function View() { if (false) return <div dangerouslySetInnerHTML={{ __html: "x" }} />; return null }` })
    expect(code(unreachable, "dangerous-html")).toEqual([])
    expect(unreachable.proved.some((claim) => claim.ruleId === "dangerous-html")).toBe(false)
  })

  test("distinguishes absent props, rename-preserving aliases, and unmodeled spread effects", async () => {
    const source = [
      "export const Unknown = (extra: unknown) => <div onClick={() => {}} {...extra as object} />",
      "export const Safe = () => <div onClick={() => {}} onClick={undefined} />",
      "export const Companion = () => <div onClick={() => {}} onKeyDown={() => {}} />",
    ].join("\n")
    const report = await audit({ "View.tsx": source }, { enabledRuleIds: new Set(["non-control-click"]) })
    expect(code(report, "non-control-click")).toEqual([expect.objectContaining({ severity: "inconclusive", level: "unverified", line: 1 })])
    expect(report.proved).toEqual([])
    expect(report.coveredRuleIds).toEqual([])
  })

  test("asks real SMT whether a guarded symbolic URL can enter the scheme language", async () => {
    const solver = findZ3Binary()
    expect(solver).toBeDefined()
    const source = [
      "export function Link(destination: string) {",
      "  const selected = destination",
      '  if (!destination.startsWith("https:")) return null',
      "  return <a href={selected}>Link</a>",
      "}",
    ].join("\n")
    const opts = { z3Path: solver, enabledRuleIds: new Set(["javascript-url"]) }
    const safe = await audit({ "Link.tsx": source }, opts)
    expect(code(safe, "javascript-url")).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ ruleId: "javascript-url", subject: "Link.tsx:4:10", level: "smt-proved" })])

    const unsafe = await audit({ "Link.tsx": source.replace("!destination", "destination") }, opts)
    expect(code(unsafe, "javascript-url")).toEqual([
      expect.objectContaining({ severity: "error", level: "smt-proved", line: 4, column: 13, counterexample: expect.stringContaining("enters the javascript: scheme") }),
    ])
    const terms = new Terms()
    const url = terms.variable("String", "destination")
    const https = op("Bool", "str.prefixof", (prefix, actual) => String(actual).startsWith(String(prefix)), literal("https:"), url)
    const engine = new DecisionEngine({ z3Path: solver })
    const rejected = await engine.decide([https], undefined, url)
    expect(rejected.query?.includes("(str.in_re v0 (re.++")).toBe(true)
    expect(rejected.query?.includes('(str.prefixof "https:" v0)')).toBe(true)
    expect(rejected).toMatchObject({ status: "unsat", level: "smt-proved" })
    const accepted = await engine.decide([not(https)], undefined, url)
    expect(accepted).toMatchObject({ status: "sat", level: "smt-proved" })
    if (accepted.status === "sat") {
      const input = String(accepted.assignment.get(url.id))
      expect(new URL(input).protocol).toBe("javascript:")
      expect(hasJavascriptScheme(input)).toBe(true)
    }
  }, 15_000)

  test("reports unavailable or cancelled symbolic analysis without a proof from a successful sibling", async () => {
    const project = fixture({ "Link.tsx": 'export const Known = () => <a href="https://example.invalid"/>\nexport const Other = (href: string) => <a href={href}/>' })
    const enabledRuleIds = new Set(["javascript-url"])
    const report = await syntax.inspect({ project, enabledRuleIds, jsx: { z3Path: "/synthetic/missing/z3" } })
    expect(report.findings).toEqual([expect.objectContaining({ code: "javascript-url", severity: "inconclusive", level: "unverified", location: "Link.tsx:2" })])
    expect(report.proved).toEqual([])
    expect(report.coveredRuleIds.has("javascript-url")).toBe(false)
    const cancelled = await syntax.inspect({ project, enabledRuleIds, signal: AbortSignal.abort() })
    expect(cancelled.findings).toEqual([expect.objectContaining({ code: "javascript-url", severity: "inconclusive", message: expect.stringContaining("cancelled") })])
    expect(cancelled.proved).toEqual([])
  })
})

describe("JSX module and browser artifact audit", () => {
  test("traces runtime imports through an entry, excludes type-only and impossible edges, and reports exact findings", async () => {
    const sources = {
      "main.tsx": [
        'import type { Types } from "./Types"',
        'import "./Entry"',
        "export function preload(usePrimary: boolean) {",
        '  const link = usePrimary ? "./Loaded.js" : "./Other"',
        '  if (false) return import("./Never")',
        "  return import(link)",
        "}",
      ].join("\n"),
      "Entry.ts": 'export { value } from "./Value"\nimport "blocked-lib/internal"',
      "Value.ts": "export const value = 1",
      "Types.tsx": "export type Types = { name: string }",
      "Loaded.tsx": "export const App = () => <button />",
      "Other.tsx": "export const App = () => <span />",
      "Never.tsx": "export const App = () => <span />",
    }
    const report = await audit(sources, { forbiddenImports: ["blocked-lib"] })
    expect(report.reachableFiles).toEqual(["Entry.ts", "Loaded.tsx", "Other.tsx", "Value.ts", "main.tsx"])
    expect(report.deadFiles).toEqual(["Never.tsx", "Types.tsx"])
    expect(code(report, "forbidden-import")).toEqual([
      expect.objectContaining({ file: "Entry.ts", line: 2, column: 8, level: "static-ir-proved", counterexample: expect.stringContaining("blocked-lib/internal") }),
    ])
    expect(code(report, "dead-component")).toHaveLength(2)
    expect(report.proved.find(({ subject, ruleId }) => ruleId === "dead-component" && subject === "Loaded.tsx")?.detail).toContain('main.tsx --"./Loaded.js"--> Loaded.tsx')
  })

  test("does not conclude deadness through an unresolved dynamic import", async () => {
    const report = await audit(
      {
        "main.tsx": "export function load(spec: unknown) { return import(String(spec)) }",
        "Maybe.tsx": "export const View = () => <div />",
      },
      { forbiddenImports: ["blocked-lib"] }
    )
    expect(report.deadFiles).toEqual([])
    expect(code(report, "dead-component")).toEqual([expect.objectContaining({ severity: "inconclusive", level: "unverified" })])
    expect(code(report, "forbidden-import")).toEqual([expect.objectContaining({ severity: "inconclusive", level: "unverified" })])
  })

  test("distinguishes parsed HTML contexts, CSP declarations, escaped CSS operands, and raw token languages", async () => {
    const marker = "AKIAXXXXXXXXXXXXXXXX"
    const report = await auditBundleSecurity([
      {
        path: "clean.HTML",
        content:
          '<!doctype html><html><head><meta content="default-src \'self\'" http-equiv=Content-Security-Policy></head><body><!-- <script>comment</script> --><script type="application/ld+json">{}</script><template><script>template</script></template><script src="app.js"></script><a href="https://example.invalid">See</a></body></html>',
      },
      {
        path: "bad.html",
        content:
          '<html><head><title>Title</title></head><body><meta http-equiv="Content-Security-Policy" content="default-src none"><script data-label="src=app.js">/* fixture */</script><a href="Jav&#97;Scrip&#x74;&colon;noop">See</a></body></html>',
      },
      { path: "style.css", content: "/* url(javascript:comment) */ .view { background: url(j\\61 vascript:noop) }" },
      { path: "clean.js", content: 'const ordinary = "https://example.invalid/" + "javascript:literal"' },
      { path: "demo.js", content: `const planted = "${marker}"` },
    ])
    expect(report.issues.map(({ code: id, file }) => [id, file])).toEqual([
      ["inline-script", "bad.html"],
      ["javascript-url", "bad.html"],
      ["missing-csp", "bad.html"],
      ["javascript-url", "style.css"],
      ["leaked-secret", "demo.js"],
    ])
    expect(JSON.stringify(report)).not.toContain(marker)
    expect(report.issues.every(({ level }) => level === "static-ir-proved")).toBe(true)
    expect(
      report.proved
        .filter(({ file }) => file === "clean.HTML")
        .map(({ ruleId }) => ruleId)
        .sort()
    ).toEqual(["inline-script", "javascript-url", "leaked-secret", "missing-csp"])
  })

  test("keeps branch-budget a precise opt-in source diagnostic", async () => {
    const source = 'type Hint = { optional?: string }; const a = "if while ? &&"; export const View = (active: boolean) => active && <div />'
    const report = await audit({ "View.tsx": source }, { maxTsxBranches: 0, enabledRuleIds: new Set(["branch-budget"]) })
    expect(report.issues).toEqual([
      expect.objectContaining({ code: "branch-budget", severity: "warning", level: "unverified", message: expect.stringContaining("1 branch nodes") }),
    ])
    expect(report.proved).toEqual([])
  })
})
