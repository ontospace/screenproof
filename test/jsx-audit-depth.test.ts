import { describe, expect, test } from "bun:test"
import { syntax } from "../src/standard/syntax"
import { auditBundleSecurity, auditJsxDirectory, type JsxAuditOptions } from "../src/verify/jsx-audit"
import { findZ3Binary } from "../src/verify/smt"

const project = (files: Readonly<Record<string, string>>) => ({
  rootDir: "/synthetic/screenproof-jsx-depth",
  files: Object.keys(files),
  readFile: (file: string) => files[file],
})

const audit = async (files: Readonly<Record<string, string>>, options?: JsxAuditOptions) => {
  const snapshot = project(files)
  return auditJsxDirectory(snapshot.rootDir, { ...options, files: snapshot.files, readFile: snapshot.readFile })
}

describe("JSX snapshots and runtime entry states", () => {
  test("resolves the runtime factory through a re-export but checks the effective prop assignment", async () => {
    const factory = 'export { createElement as mount } from "react"'
    const consumer = 'import { mount as show } from "./factory"; export const Panel = () => show("div", { onClick() {} });'
    const unsafe = await audit({ "factory.ts": factory, "view.ts": consumer }, { enabledRuleIds: new Set(["non-control-click"]) })
    const safe = await audit({ "factory.ts": factory, "view.ts": consumer.replace('"div"', '"button"') }, { enabledRuleIds: new Set(["non-control-click"]) })
    expect(unsafe.issues).toEqual([expect.objectContaining({ code: "non-control-click", severity: "error", file: "view.ts", level: "static-ir-proved" })])
    expect(safe.issues).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ ruleId: "non-control-click", level: "static-ir-proved" })])
  })

  test("checks shared record writes made by a public call before an imported component runs", async () => {
    const view = 'import { settings as current } from "./settings"\nexport const Link = () => <a {...current} />'
    const initial = 'export const settings = { href: "https://example.invalid" }\n'
    const unsafe = await audit({ "view.tsx": view, "settings.ts": initial + 'export const update = () => { settings.href = "javascript:example" }' })
    expect(unsafe.issues).toEqual([
      expect.objectContaining({
        code: "javascript-url",
        severity: "error",
        file: "view.tsx",
        line: 2,
        level: "static-ir-proved",
        counterexample: expect.stringContaining("Calls: settings.ts:2:"),
      }),
    ])
    const safe = await audit({ "view.tsx": view, "settings.ts": initial + 'export const update = () => { settings.href = "https://second.invalid" }' })
    expect(safe.issues).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ ruleId: "javascript-url", level: "static-ir-proved" })])
  })

  test("tracks optional-chain exits, property deletions, and different computed rest exclusions", async () => {
    const source = [
      "export const Fallback = () => {",
      "  const absent = null as { inner: { href: string } } | null",
      '  const display = absent?.inner.href ?? "https://example.invalid"',
      "  return <a href={display} />",
      "}",
      "export const Link = (remove: boolean) => {",
      '  const source = { href: "javascript:example", extra: "x" }',
      '  const key = remove ? "href" : "extra"',
      "  const { [key]: discarded, ...rest } = source;",
      "  return <a {...rest} />",
      "}",
    ].join("\n")
    const unsafe = await audit({ "View.tsx": source }, { enabledRuleIds: new Set(["javascript-url"]) })
    expect(unsafe.issues).toEqual([
      expect.objectContaining({ code: "javascript-url", level: "model-checked", line: 10, column: 13, counterexample: expect.stringContaining("false") }),
    ])
    expect(unsafe.proved).toEqual([expect.objectContaining({ ruleId: "javascript-url", line: 4, level: "static-ir-proved" })])
    const safe = await audit(
      { "View.tsx": source.replace("  return <a {...rest} />", "  delete rest.href\n  return <a {...rest} />") },
      { enabledRuleIds: new Set(["javascript-url"]) }
    )
    expect(safe.issues).toEqual([])
  })

  test("does not make a reachable click from an array hole or an unused local function", async () => {
    const source = [
      "export function List() {",
      "  const unused = () => <div onClick={() => {}} />",
      '  return [, "listed"].map((value) => value ? <button onClick={() => {}} /> : <div onClick={() => {}} />)',
      "}",
    ].join("\n")
    const safe = await audit({ "View.tsx": source }, { enabledRuleIds: new Set(["non-control-click"]) })
    expect(safe.issues).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ ruleId: "non-control-click", level: "static-ir-proved" })])
    const unsafe = await audit({ "View.tsx": source.replace('[, "listed"]', '[undefined, "listed"]') }, { enabledRuleIds: new Set(["non-control-click"]) })
    expect(unsafe.issues).toEqual([expect.objectContaining({ code: "non-control-click", severity: "error", line: 3, level: "static-ir-proved" })])
  })

  test("passes emitted JSX children to a local component as effective props", async () => {
    const source =
      'function Trigger({ children }: { children?: unknown }) { return <div onClick={() => {}} role={children ? "button" : undefined} /> }\n' +
      "export const Panel = () => <Trigger children={undefined}>\n  Start\n</Trigger>"
    const safe = await audit({ "View.tsx": source }, { enabledRuleIds: new Set(["non-control-click"]) })
    expect(safe.issues).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ ruleId: "non-control-click", level: "static-ir-proved", line: 1 })])
    const unsafe = await audit({ "View.tsx": source.replace("  Start", "  {/* empty */}") }, { enabledRuleIds: new Set(["non-control-click"]) })
    expect(unsafe.issues).toEqual([expect.objectContaining({ code: "non-control-click", severity: "error", level: "static-ir-proved", line: 1 })])
  })

  test("keeps budget exhaustion and unresolved getters outside proved", async () => {
    const source = "export const Box = (flag: boolean) => flag ? <button onClick={() => {}} /> : <div onClick={() => {}} />"
    const limited = await audit({ "View.tsx": source }, { maxStates: 1, enabledRuleIds: new Set(["non-control-click"]) })
    expect(limited.issues).toEqual(
      expect.arrayContaining([
        expect.objectContaining({ code: "non-control-click", severity: "inconclusive", level: "unverified", message: expect.stringContaining("bound") }),
        expect.objectContaining({ code: "non-control-click", severity: "error", level: "model-checked" }),
      ])
    )
    expect(limited.proved).toEqual([])

    const unresolved = await audit(
      { "View.tsx": 'export const Link = () => <a {...{ get href() { return "https://example.invalid" } }} />' },
      { enabledRuleIds: new Set(["javascript-url"]) }
    )
    expect(unresolved.issues).toEqual([
      expect.objectContaining({ code: "javascript-url", severity: "inconclusive", level: "unverified", message: expect.stringContaining("getter") }),
    ])
    expect(unresolved.proved).toEqual([])
  })

  test("does not conclude module deadness from a capped snapshot", async () => {
    const partial = await syntax.inspect({
      project: project({ "main.tsx": "export const A = () => <div />", "Extra.tsx": "export const B = () => <div />" }),
      capHit: "max-files",
      enabledRuleIds: new Set(["dead-component"]),
    })
    expect(partial.findings).toEqual([expect.objectContaining({ code: "dead-component", severity: "inconclusive", level: "unverified" })])
    expect(partial.proved).toEqual([])
  })

  test("decides the forbidden module language on dynamic arguments", async () => {
    const solver = findZ3Binary()
    expect(solver).toBeDefined()
    const source = 'export function load(moduleId: string) { if (!moduleId.startsWith("approved/")) return null; return import(moduleId) }'
    const options = { enabledRuleIds: new Set(["forbidden-import"]), forbiddenImports: ["deprecated"], z3Path: solver }
    const safe = await audit({ "load.ts": source }, options)
    expect(safe.issues).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ ruleId: "forbidden-import", level: "smt-proved" })])
    const unsafe = await audit({ "load.ts": source.replace("approved/", "deprecated/") }, options)
    expect(unsafe.issues).toEqual([expect.objectContaining({ code: "forbidden-import", severity: "error", level: "smt-proved", message: expect.stringContaining("deprecated/") })])
  }, 15_000)
})

describe("HTML and artifact language contexts", () => {
  test("handles duplicate HTML attrs, escaped script state, and tag-specific URL sinks", async () => {
    const safe = await auditBundleSecurity([
      {
        path: "example.html",
        content:
          '<head><script src="app.js"><!--<script><a href="javascript:sentinel"></script>--></script>' +
          '<meta http-equiv="Content-Security-Policy" content="default-src \'self\'"></head><body><div data="javascript:ordinary-text"></div>' +
          '<a href="https://example.invalid/?label=&copy;" HREF="javascript:ignored">See</a><svg><text><![CDATA[<a href="javascript:inert">]]></text></svg>',
      },
    ])
    expect(safe.issues).toEqual([])
    expect(safe.proved.map(({ ruleId }) => ruleId).sort()).toEqual(["inline-script", "javascript-url", "leaked-secret", "missing-csp"])
    const unsafe = await auditBundleSecurity([
      { path: "example.html", content: '<body><img srcset="safe.png 1x, javascript:sentinel 2x">', headers: { "CONTENT-SECURITY-POLICY": " ; " } },
    ])
    expect(unsafe.issues.map(({ code, level }) => [code, level])).toEqual([
      ["javascript-url", "static-ir-proved"],
      ["missing-csp", "static-ir-proved"],
    ])
  })

  test("keeps unmodeled HTML contexts outside claims", async () => {
    const report = await auditBundleSecurity([{ path: "legacy.html", content: "<svg><script>run()</script></svg>" }])
    expect(report.issues.map(({ code, severity, level }) => [code, severity, level]).sort()).toEqual([
      ["inline-script", "inconclusive", "unverified"],
      ["javascript-url", "inconclusive", "unverified"],
      ["missing-csp", "inconclusive", "unverified"],
    ])
    expect(report.proved).toEqual([expect.objectContaining({ ruleId: "leaked-secret", level: "static-ir-proved" })])
  })

  test("reads frames from the browser tree of a frameset document", async () => {
    const audit = async (url: string) => await auditBundleSecurity([{ path: "legacy.html", content: `<frameset><frame src="${url}"></frameset>` }], new Set(["javascript-url"]))
    expect(await audit("old.html")).toMatchObject({ issues: [], proved: [{ ruleId: "javascript-url", level: "static-ir-proved" }] })
    expect(await audit("java&Tab;script:x")).toMatchObject({ issues: [{ code: "javascript-url", severity: "error", line: 1 }], proved: [] })
  })

  test("lowers static inline script and stylesheet operands without treating comments as URLs", async () => {
    const safe = await auditBundleSecurity([{ path: "safe.html", content: '<style>/* url(javascript:comment) */</style><script>/* "javascript:comment" */</script>' }])
    expect(safe.issues.some(({ code }) => code === "javascript-url")).toBe(false)
    const unsafe = await auditBundleSecurity([
      { path: "unsafe.html", content: '<style>main { background: url(javascript:sentinel) }</style><script>const value = "java" + "script:sentinel"</script>' },
    ])
    expect(unsafe.issues.filter(({ code }) => code === "javascript-url")).toEqual([
      expect.objectContaining({ severity: "error", level: "static-ir-proved", counterexample: expect.stringContaining("Embedded HTML asset operand") }),
      expect.objectContaining({ severity: "error", level: "static-ir-proved", counterexample: expect.stringContaining("Embedded HTML asset operand") }),
    ])
  })
})
