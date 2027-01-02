import { describe, expect, test } from "bun:test"
import { join } from "node:path"
import { runJs, jsRules } from "../src/frameworks/web/js"
import { LIFECYCLE } from "../src/frameworks/web/js/model"
import { domRules, runDom } from "../src/frameworks/web/dom"
import { FIXED } from "../src/frameworks/web/dom/model"
import { RACE } from "../src/frameworks/web/loop/model"
import { webFrameworkPlugin } from "../src/frameworks/web/plugin"
import type { AnalysisInput, AnalysisReport } from "../src/kernel/analysis"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { DEEP_PLUGINS } from "../src/standard/deep"
import { sourceBatch } from "../src/standard/define"

type Files = Readonly<Record<string, string | undefined>>
// The compilers load from the packages of the project root.
const rootDir = join(import.meta.dir, "..")
const project = (files: Files) => ({ rootDir, files: Object.keys(files), readFile: (path: string) => files[path] })
const check = async (files: Files, rule: string, options: Readonly<Record<string, unknown>> = {}) =>
  runRules({ target: "verifier stylesheets", project: project(files), config: defineConfig({ rules: { [rule]: ["error", options] } }), builtInPlugins: DEEP_PLUGINS })
const input = (files: Files, code: string): AnalysisInput => ({ project: project(files), enabledRuleIds: new Set([code]), bayleafBackend: "native", timeoutMs: 15_000 })
const definite = <T extends { readonly severity: string }>(findings: readonly T[]): readonly T[] => findings.filter(({ severity }) => severity !== "inconclusive")
const open = <T extends { readonly severity: string }>(findings: readonly T[]): readonly T[] => findings.filter(({ severity }) => severity === "inconclusive")

describe("deep/jank reads Sass", () => {
  const rule = "deep/jank/layout-triggering-animation"
  const partial = (property: string) => `// Motion tokens\n$speed: 200ms;\n\n@mixin move {\n  transition: ${property} $speed ease;\n}\n`
  const entry = `@use "motion";\n\n.panel {\n  .card {\n    @include motion.move;\n  }\n}\n`

  test("reports the line of the partial that wrote the declaration", async () => {
    const unsafe = await check({ "app.scss": entry, "_motion.scss": partial("left") }, rule)
    expect(definite(unsafe.findings).map(({ code, location }) => ({ code, location }))).toEqual([{ code: rule, location: "_motion.scss:5" }])
    expect(unsafe.trustBoundary.some(({ surface }) => surface === "sass-embedded")).toBe(true)
    const safe = await check({ "app.scss": entry, "_motion.scss": partial("opacity") }, rule)
    expect(safe.findings).toEqual([])
  }, 60_000)

  test("uses the sassLoadPaths option of the rule", async () => {
    const files = { "app.scss": entry, "design/_motion.scss": partial("left") }
    expect(definite((await check(files, rule, { sassLoadPaths: ["design"] })).findings).map(({ location }) => location)).toEqual(["design/_motion.scss:5"])
    const missing = await check(files, rule)
    expect(definite(missing.findings)).toEqual([])
    expect(open(missing.findings).some(({ location }) => location === "app.scss:1")).toBe(true)
  }, 60_000)

  test("reports files that give no CSS as inconclusive", async () => {
    const report = await check({ "broken.scss": ".a {\n  color: $none;\n}\n", "gone.scss": undefined, "_alone.scss": partial("left") }, rule)
    expect(definite(report.findings)).toEqual([])
    expect(
      open(report.findings)
        .map(({ location }) => location)
        .toSorted()
    ).toEqual(["_alone.scss:1", "broken.scss:2", "gone.scss:1"])
    expect(report.proved.filter(({ ruleId }) => ruleId?.startsWith("deep/jank/"))).toEqual([])
  }, 60_000)
})

describe("deep/systems reads compiled and global stylesheets", () => {
  const rule = "deep/systems/css-fixed-trapped-in-transform"
  const page = (outer: string, head = "") => `${head}export const Page = () => (
  <div className="${outer}">
    <div className="fixed top-0">Confirm</div>
  </div>
)
`
  test("gives a definite verdict for Tailwind classes that the component does not import", async () => {
    const files = (outer: string) => ({ "app.css": '@import "tailwindcss";', "page.tsx": page(outer) })
    const unsafe = await check(files("translate-y-2"), rule)
    expect(unsafe.findings.map(({ code, location, severity }) => ({ code, location, severity }))).toEqual([{ code: rule, location: "page.tsx:3", severity: "error" }])
    const safe = await check(files("relative"), rule)
    expect(safe.findings).toEqual([])
    expect(safe.proved.some(({ subject, property }) => subject === "page.tsx" && property === "symbolic-css")).toBe(true)
    expect(safe.trustBoundary.some(({ surface }) => surface === "tailwindcss")).toBe(true)
  }, 60_000)

  test("reads an imported Sass file, and a failed one blocks the proof", async () => {
    const files = (effect: string) => ({
      "page.tsx": page("shell", 'import "./page.scss"\n'),
      "page.scss": `$shift: 1px;\n.shell {\n  ${effect};\n}\n.fixed { position: fixed; }\n.top-0 { top: 0; }\n`,
    })
    const unsafe = await check(files("transform: translateY($shift)"), rule)
    expect(definite(unsafe.findings).map(({ location }) => location)).toEqual(["page.tsx:4"])
    const safe = await check(files("color: red"), rule)
    expect(safe.findings).toEqual([])
    expect(safe.proved.some(({ property }) => property === "symbolic-css")).toBe(true)
    const failed = await check(files("color: $none"), rule)
    expect(definite(failed.findings)).toEqual([])
    expect(open(failed.findings).some(({ message }) => message.includes("page.scss"))).toBe(true)
    expect(failed.proved.some(({ property }) => property === "symbolic-css")).toBe(false)
  }, 60_000)
})

describe("the web DOM verifier reads Sass", () => {
  const run = async (files: Files): Promise<AnalysisReport> =>
    sourceBatch("scss-dom", domRules, "source", runDom)
      .rules.find(({ id }) => id === FIXED)!
      .analysis!.run(input(files, FIXED))
  const html = '<!doctype html><html><head><link rel="stylesheet" href="app.scss"></head><body><section id="wrap"><div id="fixed"></div></section></body></html>'
  const sheet = (hover: string) => `$shift: 1px;\n\n#fixed { position: fixed; }\n#wrap {\n  &:hover { ${hover}; }\n}\n`

  test("decides the containing block from nested rules", async () => {
    const unsafe = await run({ "index.html": html, "app.scss": sheet("transform: translateX($shift)") })
    expect(definite(unsafe.findings).map(({ code, location }) => ({ code, file: location.split(":")[0] }))).toEqual([{ code: FIXED, file: "index.html" }])
    const safe = await run({ "index.html": html, "app.scss": sheet("will-change: opacity") })
    expect(safe.findings).toEqual([])
    expect(safe.proved.some(({ ruleId, level }) => ruleId === FIXED && level === "smt-proved")).toBe(true)
  }, 60_000)

  test("reports the authored line of a stylesheet gap", async () => {
    const files = { "index.html": html, "app.scss": '@use "parts";\n', "_parts.scss": "$a: 1px;\n\n.x {\n  color: $missing;\n}\n" }
    const report = await run(files)
    expect(definite(report.findings)).toEqual([])
    expect(report.proved).toEqual([])
    expect(report.findings.map(({ location }) => location)).toContain("_parts.scss:4")
  }, 60_000)

  test("does not ignore a script import without CSS", async () => {
    const script = 'import "./theme.scss"; const node = document.createElement("div"); node.style.position = "fixed"; document.body.append(node); node.focus();'
    const report = await run({
      "index.html": html.replace("</body>", '<script type="module" src="main.ts"></script></body>'),
      "app.scss": sheet("will-change: opacity"),
      "main.ts": script,
    })
    expect(report.proved).toEqual([])
    expect(open(report.findings).some(({ message }) => message.includes("./theme.scss"))).toBe(true)
  }, 60_000)
})

describe("the web event loop verifier reads Sass", () => {
  const run = async (files: Files): Promise<AnalysisReport> =>
    webFrameworkPlugin.verify({
      project: project(files),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: Object.keys(files),
      enabledRuleIds: new Set([RACE]),
      bayleafBackend: "native",
      timeoutMs: 15_000,
    })
  const files = (style: string) => ({
    "index.html":
      '<!doctype html><html><head><link rel="stylesheet" href="app.scss"><script type="module" src="./main.ts"></script></head><body><div class="dialog"><input id="field"><button id="go" type="button">Go</button></div></body></html>',
    "main.ts": `const input = document.querySelector(".dialog > input")!; const button = document.querySelector(".dialog button")!;
    input.focus();
    input.addEventListener("blur", () => button.remove());
    button.addEventListener("click", () => console.log("clicked"));`,
    "app.scss": `$shade: green;\n\n.dialog {\n  > button { ${style}; }\n}\n`,
  })

  test("uses nested rules for the visibility of an event target", async () => {
    const visible = await run(files("color: $shade"))
    expect(definite(visible.findings).map(({ code, location }) => ({ code, file: location.split(":")[0] }))).toEqual([{ code: RACE, file: "main.ts" }])
    const hidden = await run(files("display: none"))
    expect(hidden.findings).toEqual([])
  }, 60_000)

  test("reports the authored line of a failed file", async () => {
    const report = await run(files("color: $none"))
    expect(definite(report.findings)).toEqual([])
    expect(report.proved).toEqual([])
    expect(report.findings.map(({ location }) => location)).toContain("app.scss:4")
  }, 60_000)
})

test("the web JavaScript verifier accepts a Sass import and reports a missing module", async () => {
  const run = sourceBatch("scss-js", jsRules, "source", runJs).rules[0]!.analysis!.run
  const source = (path: string) => `import "${path}"\nconst date = new Date(2024, 0, 31)\nexport const month = () => date.getMonth()\n`
  const gap = ({ findings }: AnalysisReport): boolean => findings.some(({ message }) => message.includes("is unavailable for runtime initialization"))
  expect(gap(await run(input({ "main.ts": source("./app.scss"), "app.scss": ".a { color: red; }" }, LIFECYCLE)))).toBe(false)
  const missing = await run(input({ "main.ts": source("./missing") }, LIFECYCLE))
  expect(gap(missing)).toBe(true)
}, 60_000)
