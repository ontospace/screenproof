import { describe, expect, test } from "bun:test"
import type { LinearSpec } from "../src/check/layout/constraints"
import { replayLinearWitness, type LinearWitness } from "../src/check/layout/linear-proof"
import { criticalRule, expansionRule, reflowRule } from "../src/extract/css/reflow/obligations"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { a11yStrictPlugin } from "../src/plugins/a11y-strict"
import { reflowAnalysis } from "../src/plugins/reflow-analysis"
import { verifyEngineReceipt } from "../src/receipt"

const html = (css: string, body: string): string => `<!doctype html><html><head><style>
html { font: 16px/20px monospace; }
body { margin: 0; }
${css}
</style></head><body>
${body}
</body></html>`

const project = (files: Readonly<Record<string, string>>) => ({
  rootDir: "/css-reflow-fixture",
  files: Object.keys(files),
  readFile: (file: string) => files[file],
})

const audit = (markup: string, code: string, factor?: number, maxStates?: number) =>
  reflowAnalysis.run({
    project: project({ "index.html": markup }),
    enabledRuleIds: new Set([code]),
    ...(factor === undefined ? {} : { options: new Map([[code, { expansionFactor: factor }]]) }),
    ...(maxStates === undefined ? {} : { maxStates }),
  })

const witnessOf = (finding: { readonly counterexample?: string; readonly meta?: Readonly<Record<string, unknown>> }) => {
  const witness = JSON.parse(finding.counterexample!) as {
    readonly viewport: { readonly vw: string; readonly vh: string }
    readonly assignment: LinearWitness
    readonly violated: string
    readonly target: string
    readonly container: string
  }
  expect(replayLinearWitness(finding.meta?.spec as LinearSpec, witness.assignment)).toEqual({ feasible: true, violated: [witness.violated] })
  return witness
}

describe("CSS document reflow and clipping proof", () => {
  test("distinguishes a min-width media condition from an element minimum at 320px", async () => {
    const check = (css: string) =>
      runRules({
        target: "minimum width fixture",
        project: project({ "index.html": html(css, '<main id="card"></main>') }),
        config: defineConfig({ rules: { [reflowRule]: "error" } }),
        builtInPlugins: [a11yStrictPlugin],
      })
    const at = (width: number) => `@media (min-width: ${width}px) { #card { width: 480px } }`

    for (const css of [at(1100), at(321)]) {
      const safe = await check(css)
      expect(safe.findings).toEqual([])
      expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: reflowRule, level: "interval-proved", subject: "index.html:6 (#card)" }))
    }

    for (const css of ["#card { min-width: 1100px }", at(320)]) {
      const overflow = await check(css)
      expect(overflow.proved).not.toContainEqual(expect.objectContaining({ ruleId: reflowRule, subject: "index.html:6 (#card)" }))
      expect(overflow.findings).toMatchObject([{ code: reflowRule, severity: "error", level: "interval-proved", location: "index.html:6 (#card)" }])
      expect(witnessOf(overflow.findings[0]!)).toMatchObject({ viewport: { vw: "320" }, target: "#card", container: "the viewport" })
    }
  })

  test("checks author layout at 320px, including incoming rules at the exact media threshold", async () => {
    const style = `@media (width <= 320px) {
      #check { width: min(400px, 100%); padding-inline: 12px; box-sizing: border-box; }
    }
    @media (width > 320px) { #check { width: 600px; } }`
    const body = '<main id="check"></main>'
    const safe = await audit(html(style, body), reflowRule)
    expect(safe.findings).toEqual([])
    const claim = safe.proved.find(({ subject }) => subject === "index.html:9 (#check)")
    expect(claim).toMatchObject({ ruleId: reflowRule, level: "interval-proved" })
    expect(verifyEngineReceipt(claim?.receipts?.[0], reflowRule, ["interval"])).toMatchObject({ ok: true, meta: { assertionCount: 2, status: "proved" } })
    const unsafe = await audit(html(style.replace("border-box", "content-box"), body), reflowRule)
    const fail = unsafe.findings.find(({ severity }) => severity === "error")!
    expect(fail).toMatchObject({ code: reflowRule, location: "index.html:9 (#check)", level: "interval-proved" })
    expect(verifyEngineReceipt(fail.receipt, reflowRule, ["interval"])).toMatchObject({ ok: true, meta: { assertionCount: 1, status: "sat", projection: "violated" } })
    expect(witnessOf(fail)).toMatchObject({ viewport: { vw: "320" }, target: "#check", container: "the viewport" })
  })

  test("solves nowrap flex sizes and real wrapping instead of flagging authored widths", async () => {
    const style = `.row { display: flex; gap: 20px; }
    .row > div { flex: 0 0 170px; height: 20px; }`
    const body = '<main class="row"><div id="earlier"></div><div id="later"></div></main>'
    const unsafe = await audit(html(style, body), reflowRule)
    const failure = unsafe.findings.find(({ severity, location }) => severity === "error" && location.includes("#later"))!
    expect(failure).toMatchObject({ code: reflowRule, level: "interval-proved" })
    expect(witnessOf(failure)).toMatchObject({ target: "#later", viewport: { vw: "320" } })
    const wrapped = await audit(html(style.replace("display: flex", "display: flex; flex-flow: row wrap"), body), reflowRule)
    expect(wrapped.findings).toEqual([])
    expect(wrapped.proved).toContainEqual(expect.objectContaining({ ruleId: reflowRule, subject: expect.stringContaining("#later") }))
    const shrink = await audit(html(style.replace("0 0 170px", "0 1 170px"), body), reflowRule)
    expect(shrink.findings).toEqual([])
    expect(shrink.proved).toContainEqual(expect.objectContaining({ ruleId: reflowRule, subject: expect.stringContaining("#later") }))
  })

  test("checks the configured expansion interval against actual label content and resolved character units", async () => {
    const source = html("#label { inline-size: 6ch; white-space: nowrap; overflow: hidden; }", '<div id="label">ABC12</div>')
    const safe = await audit(source, expansionRule, 1.1)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: expansionRule, subject: expect.stringContaining("#label"), detail: expect.stringContaining("1.1") }))
    const unsafe = await audit(source, expansionRule, 1.4)
    const failure = unsafe.findings.find(({ severity }) => severity === "error")!
    expect(failure).toMatchObject({ code: expansionRule, level: "interval-proved", location: expect.stringContaining("#label") })
    expect(witnessOf(failure)).toMatchObject({ target: "#label", container: "#label" })
    const renamed = await audit(source.replaceAll("label", "summary").replace("inline-size: 6ch;", "width: calc(2ch + 4ch);"), expansionRule, 1.4)
    expect(renamed.findings.find(({ severity }) => severity === "error")?.location).toContain("#summary")
    const zeroSize = await audit(source.replace("inline-size: 6ch;", "inline-size: 0; font-size: 0;"), expansionRule, 1.4)
    expect(zeroSize.findings).toEqual([])
  })

  test("checks marked critical fields through cascaded inline importance and descendant text", async () => {
    const css = `@layer defaults {
      #amount { width: 5ch !important; white-space: nowrap; overflow: clip; text-overflow: ellipsis; }
    }`
    const body = '<div id="amount" data-screenproof-critical="money" style="width:8ch !important"><span>$84.95</span></div>'
    const safe = await audit(html(css, body), criticalRule)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: criticalRule, level: "interval-proved", subject: expect.stringContaining("#amount") }))
    const unsafe = await audit(html(css, body.replace("8ch !important", "8ch")), criticalRule)
    const failure = unsafe.findings.find(({ severity }) => severity === "error")!
    expect(failure).toMatchObject({ code: criticalRule, level: "interval-proved" })
    expect(witnessOf(failure)).toMatchObject({ target: "#amount", container: "#amount" })
    const unmarked = await audit(html(css, body.replace(' data-screenproof-critical="money"', "").replace("8ch !important", "8ch")), criticalRule)
    expect(unmarked.findings).toEqual([])
    expect(unmarked.proved).toEqual([])
  })

  test("reports unresolved layout, missing documents, and exhausted media scope as incomplete", async () => {
    const opt = await audit(html("#sample { width: 10cqw; }", '<div id="sample"></div>'), reflowRule)
    expect(opt.proved).toEqual([])
    expect(opt.findings).toContainEqual(expect.objectContaining({ code: reflowRule, level: "unverified", severity: "inconclusive", message: expect.stringContaining("10cqw") }))
    const capped = await audit(html("@media (width < 480px) {#sample { width:20px }}", '<div id="sample"></div>'), reflowRule, undefined, 1)
    expect(capped.proved).toEqual([])
    expect(capped.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", message: expect.stringContaining("state budget") }))
    const cssOnly = await reflowAnalysis.run({ project: project({ "only.css": ".bare { min-width: 460px }" }), enabledRuleIds: new Set([reflowRule]) })
    expect(cssOnly.proved).toEqual([])
    expect(cssOnly.findings).toContainEqual(expect.objectContaining({ location: "only.css", severity: "inconclusive" }))
    const cancelled = await reflowAnalysis.run({
      project: project({ "index.html": html("", "<div></div>") }),
      enabledRuleIds: new Set([reflowRule]),
      signal: AbortSignal.abort(),
    })
    expect(cancelled.proved).toEqual([])
    expect(cancelled.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", message: expect.stringContaining("cancelled") }))
  })
})

test("keeps bounded local scrolling separate from viewport overflow and respects RTL inline origin", async () => {
  const scroll = html("#pane { width: 200px; overflow: auto; } #wide { width: 350px; height: 20px; }", '<main id="pane"><div id="wide"></div></main>')
  const safe = await audit(scroll, reflowRule)
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: reflowRule, subject: expect.stringContaining("#pane") }))
  const unsafe = await audit(scroll.replace("overflow: auto", "overflow: visible"), reflowRule)
  expect(witnessOf(unsafe.findings.find(({ severity }) => severity === "error")!)).toMatchObject({ target: "#wide" })

  const rtl = html("html { direction:rtl; } #action { width: 90px; margin-inline-start: 250px; }", '<div role="button" id="action"></div>')
  const clipped = await audit(rtl, reflowRule)
  expect(witnessOf(clipped.findings.find(({ severity }) => severity === "error")!)).toMatchObject({ target: "#action" })
  const moved = await audit(rtl.replace("250px", "200px"), reflowRule)
  expect(moved.findings).toEqual([])
  expect(moved.proved).toContainEqual(expect.objectContaining({ ruleId: reflowRule, subject: expect.stringContaining("#action") }))
})

test("uses computed line breaks to find vertical loss from a line clamp", async () => {
  const markup = html(
    "#legal { width: 7ch; overflow: hidden; display: -webkit-box; -webkit-box-orient: vertical; -webkit-line-clamp: 1; }",
    '<div id="legal" data-screenproof-critical="legal">ALPHA BETA</div>'
  )
  const result = await audit(markup, criticalRule)
  const finding = result.findings.find(({ severity }) => severity === "error")!
  expect(finding).toMatchObject({ code: criticalRule, level: "interval-proved", location: expect.stringContaining("#legal") })
  expect(witnessOf(finding)).toMatchObject({ target: "#legal" })
  const roomy = await audit(markup.replace("-line-clamp: 1", "-line-clamp: 2"), criticalRule)
  expect(roomy.findings).toEqual([])
  expect(roomy.proved).toContainEqual(expect.objectContaining({ ruleId: criticalRule, subject: expect.stringContaining("#legal") }))
})

test("uses the option from explicit rule configuration at the public check entry point", async () => {
  const source = html("#label { width: 6ch; white-space: nowrap; overflow: hidden; }", '<div id="label">ABC12</div>')
  const check = (expansionFactor: number) =>
    runRules({
      target: "configured localization fixture",
      project: project({ "configuration.html": source }),
      config: defineConfig({ rules: { [expansionRule]: ["error", { expansionFactor }] } }),
      builtInPlugins: [a11yStrictPlugin],
    })
  const safe = await check(1.1)
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(
    expect.objectContaining({ ruleId: expansionRule, file: "configuration.html", subject: expect.stringContaining("#label"), level: "interval-proved" })
  )
  const narrow = await check(1.4)
  expect(narrow.findings).toContainEqual(expect.objectContaining({ code: expansionRule, severity: "error", level: "interval-proved", location: expect.stringContaining("#label") }))
  expect(narrow.proved).toEqual([])
})

test("reflows explicit grid tracks and checks projected JSX branches", async () => {
  const css = "#grid { display:grid; grid-template-columns: repeat(2, 170px); gap:10px; } #grid > div {height:20px}"
  const body = '<main id="grid"><div id="left"></div><div id="right"></div></main>'
  const unsafe = await audit(html(css, body), reflowRule)
  const overflow = unsafe.findings.find(({ severity, location }) => severity === "error" && location.includes("#right"))!
  expect(witnessOf(overflow)).toMatchObject({ target: "#right" })
  const safe = await audit(html(css.replace("170px", "minmax(0, 1fr)"), body), reflowRule)
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: reflowRule, subject: expect.stringContaining("#right") }))

  const jsx = `export function Price({long}: {long:boolean}) {
    return <div id="price" data-screenproof-critical="money" style={{width:"6ch",fontFamily:"monospace",fontSize:16,lineHeight:"20px",overflow:"hidden",whiteSpace:"nowrap"}}>{long ? "1234567" : "1234"}</div>
  }`
  const mount = (code: string) => reflowAnalysis.run({ project: project({ "price.tsx": code }), enabledRuleIds: new Set([criticalRule]) })
  const clipped = await mount(jsx)
  const finding = clipped.findings.find(({ severity }) => severity === "error")!
  expect(finding).toMatchObject({ code: criticalRule, level: "interval-proved", location: "price.tsx:2 (#price)" })
  expect(witnessOf(finding)).toMatchObject({ target: "#price" })
  expect(JSON.parse(finding.counterexample!)).toHaveProperty("renderInputs")
  expect(clipped.proved).toEqual([])
  const fits = await mount(jsx.replace("1234567", "12345"))
  expect(fits.findings).toEqual([])
  expect(fits.proved).toContainEqual(expect.objectContaining({ ruleId: criticalRule, subject: "price.tsx:2 (#price)" }))
})

test("uses a live stylesheet dependency and a direction-specific inherited indent", async () => {
  const check = (indent: number) =>
    reflowAnalysis.run({
      project: project({
        "index.html":
          '<!doctype html><html dir="RTL"><head><link rel="stylesheet" href="page.css"></head><body><div id="item" data-screenproof-critical="legal">ABCDEF</div></body></html>',
        "page.css": '@import "details.css";',
        "details.css": `body { margin:0; font:16px/20px monospace } [dir=rtl]:dir(rtl) body { text-indent: ${indent}ch; } #item { width:8ch; overflow:clip; white-space:nowrap }`,
      }),
      onlyFiles: new Set(["details.css"]),
      enabledRuleIds: new Set([criticalRule]),
    })
  const failed = await check(3)
  const failure = failed.findings.find(({ severity }) => severity === "error")!
  expect(failure).toMatchObject({ code: criticalRule, location: "index.html:1 (#item)", level: "interval-proved" })
  expect(witnessOf(failure)).toMatchObject({ target: "#item", container: "#item" })
  const safe = await check(2)
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: criticalRule, subject: "index.html:1 (#item)" }))
})

test("resolves child margin collapse before checking the clipping edge", async () => {
  const css = "#clip { width:12ch; height:27px; overflow:hidden; } #text { margin: 12px 0 0; }"
  const body = '<main id="clip"><p id="text" data-screenproof-critical="legal">TERMS</p></main>'
  const clipped = await audit(html(css, body), criticalRule)
  const finding = clipped.findings.find(({ severity }) => severity === "error")!
  expect(witnessOf(finding)).toMatchObject({ target: "#text", container: "#clip" })
  const merged = await audit(html(css.replace("overflow:hidden", "overflow:clip"), body), criticalRule)
  expect(merged.findings).toEqual([])
  expect(merged.proved).toContainEqual(expect.objectContaining({ ruleId: criticalRule, subject: expect.stringContaining("#text") }))
})

test("checks physical clipping of a native input from its authored outer box", async () => {
  const css = "main { width:100px; overflow:hidden; } input { display:block; width:140px; height:24px; }"
  const body = '<main id="panel"><input id="search" aria-label="Search"></main>'
  const clipped = await audit(html(css, body), reflowRule)
  const finding = clipped.findings.find(({ severity }) => severity === "error")!
  expect(witnessOf(finding)).toMatchObject({ target: "#search", container: "#panel" })
  const fits = await audit(html(css.replace("140px", "100%;box-sizing:border-box"), body), reflowRule)
  expect(fits.findings).toEqual([])
  expect(fits.proved).toContainEqual(expect.objectContaining({ ruleId: reflowRule, subject: expect.stringContaining("#search") }))
})

test("uses emergency line breaks in intrinsic flex sizing", async () => {
  const css = `#row { display:flex; }
    #fixed { flex: 0 0 150px; height:20px; }
    #wrap { flex: 1 1 0; font:inherit; }`
  const body = '<main id="row"><div id="fixed"></div><div id="wrap" data-screenproof-text-cell="8">ABCDEFGHIJKLMNOPQRSTUVWXYZ123456789</div></main>'
  const overflow = await audit(html(css, body), reflowRule)
  expect(overflow.findings).toContainEqual(expect.objectContaining({ severity: "error", level: "interval-proved", location: expect.stringContaining("#wrap") }))
  const safe = await audit(html(css.replace("font:inherit", "font:inherit;overflow-wrap:anywhere"), body), reflowRule)
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: reflowRule, subject: expect.stringContaining("#wrap") }))
})

test("checks keyboard focus states and requires hit-testing evidence for pointer-only divergences", async () => {
  const css = "button { display:block; font:inherit; width: 220px; height: 24px; white-space: nowrap; } button:focus { width: 400px; }"
  const body = '<button id="entry">ABC</button>'
  const focused = await audit(html(css, body), reflowRule)
  const finding = focused.findings.find(({ severity }) => severity === "error")!
  expect(witnessOf(finding)).toMatchObject({ target: "#entry" })
  expect(JSON.parse(finding.counterexample!)).toMatchObject({ interaction: { focused: "#entry", focusVisible: true } })
  expect(focused.proved.some(({ subject }) => subject.includes("#entry"))).toBe(false)
  const hovered = await audit(html(css.replace(":focus", ":hover"), body), reflowRule)
  expect(hovered.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified", message: expect.stringContaining("hit-testing") }))
  expect(hovered.findings.some(({ severity }) => severity === "error")).toBe(false)
})
