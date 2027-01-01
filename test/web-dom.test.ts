import { describe, expect, test } from "bun:test"
import type { AnalysisInput, AnalysisReport } from "../src/kernel/analysis"
import { domRules, runDom } from "../src/frameworks/web/dom"
import { FIXED, FOCUS, LIVE, SHADOW, WAIT } from "../src/frameworks/web/dom/model"
import { sourceBatch } from "../src/standard/define"
import { verifyEngineReceipt } from "../src/receipt"

const plugin = sourceBatch("web-dom-test", domRules, "source", runDom)
const run = async (files: Readonly<Record<string, string>>, code: string, options: Partial<AnalysisInput> = {}): Promise<AnalysisReport> =>
  plugin.rules
    .find((item) => item.id === code)!
    .analysis!.run({
      project: { rootDir: "/web-fixture", files: Object.keys(files), readFile: (path) => files[path] },
      enabledRuleIds: new Set([code]),
      bayleafBackend: "native",
      timeoutMs: 15_000,
      ...options,
    })

const html = (markup: string, css = "", js = ""): string =>
  `<!doctype html><html><head><style>${css}</style></head><body>${markup}${js === "" ? "" : `<script type="module">${js}</script>`}</body></html>`
const direct = async (code: string, markup: string, css = "", js = "", options: Partial<AnalysisInput> = {}): Promise<AnalysisReport> =>
  run({ "index.html": html(markup, css, js) }, code, options)

const witness = (report: AnalysisReport, code: string): Record<string, unknown> => {
  const hit = report.findings.find((finding) => finding.code === code && finding.severity !== "inconclusive")
  expect(hit?.level).toBe(code === WAIT ? "bounded-model-checked" : "smt-proved")
  expect(hit?.location).toMatch(/index\.html:\d+|view\.tsx:\d+/)
  expect(verifyEngineReceipt(hit?.receipt, code, [code === WAIT ? "model-checker" : "bayleaf"]).ok).toBe(true)
  const evidence = JSON.parse(hit!.counterexample!) as Record<string, unknown>
  expect(typeof evidence.engine).toBe("string")
  return evidence
}

const proved = (report: AnalysisReport, code: string, level = "smt-proved"): void => {
  expect(report.findings).toEqual([])
  expect(report.proved.some((item) => item.ruleId === code && item.level === level && item.subject.includes(":"))).toBe(true)
  expect(report.coveredRuleIds.has(code)).toBe(true)
  expect(report.proved.filter((item) => item.ruleId === code).every((item) => verifyEngineReceipt(item.receipt, code, [code === WAIT ? "model-checker" : "bayleaf"]).ok)).toBe(true)
}

describe("web DOM kernel: source projections", () => {
  test("changes the fixed box's actual ancestor through hover and cascade", async () => {
    const markup = '<section id="wrap"><div id="fixed"></div></section>'
    const unsafe = await direct(FIXED, markup, "#fixed { position: fixed } #wrap:hover { transform: translateX(1px) }")
    const trace = witness(unsafe, FIXED)
    expect(trace.constraint).toContain("StableFixedOwner")
    expect(trace.model).toMatchObject({ from: "viewport", to: "#wrap", element: "#fixed", change: "hover #wrap" })
    const safe = await direct(FIXED, markup, "#fixed { position: fixed } #wrap:hover { will-change: opacity }")
    proved(safe, FIXED)
    const persistent = await direct(FIXED, markup, "#fixed { position: fixed } #wrap { will-change: transform } #wrap:hover { transform: translateX(1px) }")
    proved(persistent, FIXED)
  }, 60_000)

  test("follows keyframe properties to the active ancestor and reports a dynamic stylesheet gap", async () => {
    const markup = '<section id="wrap"><div id="fixed"></div></section>'
    const common = "#fixed { position: fixed } #wrap { animation: settle 100ms }"
    const animated = await direct(FIXED, markup, common + "@keyframes settle { from { transform: none } to { transform: translateX(1px) } }")
    expect(witness(animated, FIXED).model).toMatchObject({ from: "#wrap", to: "viewport", change: "animation end at 100ms" })
    const inertAnimation = await direct(FIXED, markup, common + "@keyframes settle { from { opacity: 0 } to { opacity: 1 } }")
    proved(inertAnimation, FIXED)
    const unknown = await direct(FIXED, markup, "#fixed { position: fixed } @supports (custom: value) { #wrap:hover { transform: translateX(1px) } }")
    expect(unknown.findings.some((finding) => finding.code === FIXED && finding.severity === "inconclusive")).toBe(true)
    expect(unknown.proved).toEqual([])
  }, 60_000)

  test("separates aria-hidden from keyboard and programmatic focus eligibility", async () => {
    const unsafe = await direct(FOCUS, '<section id="hidden" aria-hidden="true"><div aria-hidden="false"><button id="control" tabindex="-1">Action</button></div></section>')
    expect(witness(unsafe, FOCUS).model).toMatchObject({ control: "#control", ariaHidden: ["#hidden"], inert: [], explicit: true })
    const visibility = await direct(
      FOCUS,
      '<section id="hidden" aria-hidden="true"><button id="visible">Action</button></section>',
      "#hidden { visibility: hidden } #visible { visibility: initial }"
    )
    expect(witness(visibility, FOCUS).model).toMatchObject({ control: "#visible", rendered: true })
    const safe = await direct(FOCUS, '<section id="hidden" aria-hidden="true" inert><button id="control">Action</button></section>')
    proved(safe, FOCUS)
    const fixture = '<main><button id="background">Background</button></main><div id="active" role="dialog" aria-modal="true"><button>OK</button></div>'
    const modal = await direct(FOCUS, fixture)
    expect(witness(modal, FOCUS).model).toMatchObject({ control: "#background", overlay: "#active" })
    proved(await direct(FOCUS, fixture.replace("<main>", "<main inert>")), FOCUS)
  }, 60_000)

  test("treats a native modal as implicitly inert and a custom covering dialog as below it", async () => {
    const markup = '<button id="background">A</button><dialog id="native" aria-modal="true"><button>B</button></dialog>'
    const show = 'const nativeDialog = document.getElementById("native"); nativeDialog.showModal();'
    proved(await direct(FOCUS, markup, "", show), FOCUS)
    const custom = '<section id="custom" role="dialog" aria-modal="true"><button id="wanted">C</button></section>'
    const stacked = await direct(FOCUS, markup + custom, "#custom { position: fixed; inset: 0; z-index: 9999 }", `${show} document.getElementById("wanted").focus()`)
    const row = stacked.findings.find((item) => item.message.includes("cannot cover"))
    expect(row?.level).toBe("smt-proved")
    expect(row?.meta?.model).toMatchObject({ foreground: "#custom", background: "#native", foregroundLayer: 0, backgroundLayer: 1 })
  }, 60_000)

  test("lowers JSX props, helper calls, inline styles and branches", async () => {
    const source = `
function Panel({ paused }: { paused: boolean }) {
  return <article className="panel" aria-hidden={true} inert={paused}><button id="action">Press</button></article>
}
export function App() { const flag = true; return <Panel paused={flag} /> }
`
    const safe = await run({ "view.tsx": source }, FOCUS)
    proved(safe, FOCUS)
    const unsafe = await run({ "view.tsx": source.replace("const flag = true", "const flag = false") }, FOCUS)
    expect(witness(unsafe, FOCUS).model).toMatchObject({ control: "#action", inert: [] })
  }, 60_000)

  test("replays an open shadow click through a document listener and a composed path", async () => {
    const markup = '<div id="host"></div><aside id="popup">Open</aside>'
    const source = `
const container = document.getElementById("host")
const scope = container.attachShadow({ mode: "open" })
const boundary = document.createElement("section")
const control = document.createElement("button")
control.id = "inside"
boundary.append(control)
scope.append(boundary)
const popup = document.getElementById("popup")
function dismiss() { popup.hidden = true }
document.addEventListener("click", (event) => { if (!boundary.contains(event.target)) dismiss() })
control.click()
`
    const report = await direct(SHADOW, markup, "", source)
    const evidence = witness(report, SHADOW)
    expect(evidence.model).toMatchObject({ original: "#inside", target: "#host", originalTargetEffects: [], observedEffects: ["#popup attribute hidden = "] })
    const safe = await direct(SHADOW, markup, "", source.replace("boundary.contains(event.target)", "event.composedPath().includes(boundary)"))
    proved(safe, SHADOW)
    const hostSafe = await direct(SHADOW, markup, "", source.replace("boundary.contains(event.target)", "container.contains(event.target)"))
    expect(hostSafe.findings.filter((item) => item.severity !== "inconclusive")).toEqual([])
  }, 60_000)

  test("tracks child identities through aliases, calls, skips and snapshots", async () => {
    const markup = '<ul id="list"><li id="a">A</li><li id="b">B</li><li id="c">C</li><li id="d">D</li></ul>'
    const code = `
const owner = document.getElementById("list")
const group = owner.children
function clear(entry) { entry.remove() }
for (let cursor = 0; cursor < group.length; cursor++) {
  const current = group[cursor]
  if (current.id === "never") continue
  clear(current)
}
`
    const unsafe = await direct(LIVE, markup, "", code)
    expect(witness(unsafe, LIVE).model).toMatchObject({ owner: "#list", visited: ["#a", "#c"], final: ["#b", "#d"] })
    const safe = await direct(LIVE, markup, "", code.replace("owner.children", "Array.from(owner.children)"))
    proved(safe, LIVE)
    const backward = await direct(LIVE, markup, "", code.replace("let cursor = 0; cursor < group.length; cursor++", "let cursor = group.length - 1; cursor >= 0; cursor--"))
    expect(backward.findings).toEqual([])
    const noMutation = await direct(LIVE, markup, "", code.replace("clear(current)", "if (false) clear(current)"))
    expect(noMutation.findings).toEqual([])
  }, 60_000)

  test("uses implied document containers and an unbraced live collection loop", async () => {
    const report = await run(
      {
        "index.html": `<!doctype html>
<ul id="list"><li id="able">A</li><li id="bake">B</li><li id="cake">C</li></ul>
<script type="module">
const owner = document.getElementById("list")
const items = owner.children
for (let i = 0; i < items.length; i++) items[i].remove()
</script>`,
      },
      LIVE
    )
    expect(witness(report, LIVE).model).toMatchObject({ owner: "#list", visited: ["#able", "#cake"], final: ["#bake"] })
  }, 60_000)

  test("finds a concrete skip for a typed caller-supplied DOM receiver", async () => {
    const report = await run(
      {
        "clean.ts": `export function sweep(parent: HTMLElement) {
        const items = parent.children
        for (let n = 0; n < items.length; n += 1) parent.removeChild(items[n])
      }`,
      },
      LIVE
    )
    const row = report.findings.find((item) => item.code === LIVE && item.severity === "error")
    expect(row?.level).toBe("bounded-model-checked")
    expect(row?.meta?.model).toMatchObject({ scenario: "call sweep with 2 children" })
  }, 60_000)

  test("holds an end-event wait only when a reduced-motion schedule can settle it", async () => {
    const markup = '<div id="pane"></div>'
    const css = "#pane { opacity: 1; transition: opacity 20ms } #pane.out { opacity: 0 }"
    const wait = `
const pane = document.getElementById("pane")
void pane.offsetWidth
const complete = new Promise((resolve) => pane.addEventListener("transitionend", resolve, { once: true }))
pane.classList.add("out")
await complete
`
    const broken = await direct(WAIT, markup, css + "@media (prefers-reduced-motion: reduce) { #pane { transition-duration: 0s } }", wait)
    const evidence = witness(broken, WAIT)
    expect(evidence).toMatchObject({ engine: "exact-dbm", reduced: true, outcome: "stranded", unboundedDelay: true, normalMotion: { outcome: "settled" } })
    const delayed = await direct(WAIT, markup, css + "@media (prefers-reduced-motion: reduce) { #pane { transition-duration: 0s; transition-delay: 10ms } }", wait)
    proved(delayed, WAIT, "bounded-model-checked")
    const rescued = await direct(
      WAIT,
      markup,
      css + "@media (prefers-reduced-motion: reduce) { #pane { transition: none } }",
      wait.replace("await complete", "await Promise.race([complete, new Promise((done) => setTimeout(done, 30))])")
    )
    proved(rescued, WAIT, "bounded-model-checked")
    const animation =
      "@keyframes fade { from { opacity: 1 } to { opacity: 0 } } #pane.out { animation: fade 20ms } @media (prefers-reduced-motion: reduce) { #pane.out { animation-duration: 0s; animation-delay: 4ms } }"
    const zeroAnimation = await direct(WAIT, markup, animation, wait.replace("transitionend", "animationend"))
    proved(zeroAnimation, WAIT, "bounded-model-checked")
    const display = "#pane.out {display:none} #pane {transition: display 0s 10ms allow-discrete}"
    proved(await direct(WAIT, markup, display, wait), WAIT, "bounded-model-checked")
  }, 60_000)

  test("explores click-driven style changes and a corrected non-containing filter", async () => {
    const markup = '<button id="toggle">Toggle</button><section id="parent"><div id="fixed"></div></section>'
    const script = `
const wrapper = document.getElementById("parent")
const toggle = document.getElementById("toggle")
toggle.addEventListener("click", () => { wrapper.classList.toggle("effect") })
`
    const style = "#fixed { position:fixed } #parent.effect { filter: blur(0px); transition: filter 100ms }"
    const broken = await direct(FIXED, markup, style, script)
    expect(witness(broken, FIXED).model).toMatchObject({ from: "viewport", to: "#parent", change: "DOM style update" })
    const safe = await direct(FIXED, markup, style.replace("blur(0px)", "blur(apple)"), script)
    proved(safe, FIXED)
  }, 60_000)

  test("compares a viewport dialog against a live popover stack", async () => {
    const markup = '<div id="pin" popover="manual">A</div><div id="float" role="dialog" aria-modal="true"><button id="focus">B</button></div>'
    const css = "#float { position: fixed; inset: 0; z-index: 999999 }"
    const script = 'document.getElementById("pin").showPopover(); document.getElementById("focus").focus()'
    const report = await direct(FOCUS, markup, css, script)
    const cover = report.findings.find((item) => item.message.includes("cannot cover"))
    expect(cover?.meta?.model).toMatchObject({ foreground: "#float", background: "#pin", foregroundLayer: 0, backgroundLayer: 1 })
    const intentional = await direct(FOCUS, markup.replace('role="dialog" aria-modal="true"', 'role="complementary"'), css, script)
    expect(intentional.findings).toEqual([])
  }, 60_000)

  test("does not classify arbitrary target-dependent document listeners as outside clicks", async () => {
    const markup = '<div id="host"><template shadowrootmode="open"><section id="boundary"><button id="button">A</button></section></template></div><output id="status"></output>'
    const script = `
const host = document.getElementById("host")
const inside = host.shadowRoot.getElementById("button")
const boundary = host.shadowRoot.getElementById("boundary")
const output = document.getElementById("status")
document.addEventListener("click", (evt) => { if (evt.target.id === "host") output.textContent = "host" })
inside.click()
`
    const arbitrary = await direct(SHADOW, markup, "", script)
    expect(arbitrary.findings).toEqual([])
    const broken = await direct(SHADOW, markup, "", script.replace('evt.target.id === "host"', "!boundary.contains(evt.target)"))
    expect(witness(broken, SHADOW).model).toMatchObject({ original: "#button", target: "#host" })
  }, 60_000)

  test("lowers length-minus-one, item(), and cuts two loop witnesses at separate columns", async () => {
    const code = `export function sweep(first: HTMLElement, second: HTMLElement){ for(let i=0;i<=first.children.length-1;i++){first.children.item(i).remove()} for(let i=0;i<second.children.length;i++){second.children[i].remove()} }`
    const result = await run({ "clean.ts": code }, LIVE)
    const hits = result.findings.filter((item) => item.code === LIVE && item.severity === "error")
    expect(hits).toHaveLength(2)
    expect(new Set(hits.map((item) => item.column)).size).toBe(2)
    expect(result.proved).toEqual([])
  }, 60_000)

  test("models the zero-duration computed-style branch before registering an optional wait", async () => {
    const markup = '<div id="pane"></div>'
    const css = "#pane { opacity: 1; transition: opacity 20ms } #pane.out { opacity: 0 } @media (prefers-reduced-motion: reduce) {#pane { transition-duration: 0s }}"
    const script = `
const pane = document.getElementById("pane")
const duration = parseFloat(getComputedStyle(pane).transitionDuration)
if (duration > 0) {
  const complete = new Promise((resolve) => pane.addEventListener("transitionend", resolve, { once: true }))
  pane.classList.add("out")
  await complete
} else pane.classList.add("out")
`
    const report = await direct(WAIT, markup, css, script)
    expect(report.findings).toEqual([])
  }, 60_000)

  test("leaves Bayleaf-unavailable projections inconclusive", async () => {
    const child = Bun.spawn(
      [
        process.execPath,
        "-e",
        `
      import { domRules, runDom } from "./src/frameworks/web/dom"
      import { sourceBatch } from "./src/standard/define"
      const code = "web/dom-toplayer-focus-trap"
      const plugin = sourceBatch("missing-bayleaf", domRules, "source", runDom)
      const project = { rootDir: "/", files: ["index.html"], readFile: () => '<!doctype html><main aria-hidden="true"><button>hello</button></main>' }
      const result = await plugin.rules.find((rule) => rule.id === code).analysis.run({
        project, enabledRuleIds: new Set([code]), bayleafBackend: "native"
      })
      console.log(JSON.stringify(result))
    `,
      ],
      {
        env: { ...process.env, BAYLEAF_PATH: "/nonexistent/screenproof-dom-bayleaf" },
        stdout: "pipe",
        stderr: "pipe",
      }
    )
    const output = await new Response(child.stdout).text()
    expect(await child.exited).toBe(0)
    const report = JSON.parse(output) as AnalysisReport
    expect(report.proved).toEqual([])
    expect(report.findings).toContainEqual(
      expect.objectContaining({
        code: FOCUS,
        level: "unverified",
        severity: "inconclusive",
        message: expect.stringContaining("native bayleaf binary not found"),
      })
    )
  }, 30_000)

  test("reports disabled, aborted, unsupported, and scoped evidence independently", async () => {
    const markup = '<div aria-hidden="true"><button>Action</button></div>'
    const disabled = await direct(FOCUS, markup, "", "", { skipProve: true })
    expect(disabled.findings).toContainEqual(expect.objectContaining({ code: FOCUS, severity: "inconclusive", level: "unverified" }))
    expect(disabled.proved).toEqual([])
    const cancelled = await direct(FOCUS, markup, "", "", { signal: AbortSignal.abort() })
    expect(cancelled.findings).toContainEqual(expect.objectContaining({ code: FOCUS, severity: "inconclusive" }))
    expect(cancelled.proved).toEqual([])
    const unknown = await direct(FOCUS, markup, "", 'document.getElementById("unavailable").focus()')
    expect(unknown.findings.some((item) => item.severity === "inconclusive")).toBe(true)
    expect(unknown.proved).toEqual([])
    const filtered = await direct(FOCUS, markup, "", "", { onlyFiles: new Set(["another.html"]) })
    expect(filtered.findings).toEqual([])
    expect(filtered.proved).toEqual([])
  }, 60_000)
})
