import { describe, expect, test } from "bun:test"
import { lowerCssBundle } from "../src/extract/css"
import { checkCssFocusClearance } from "../src/extract/css/focus"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { a11yStrictPlugin } from "../src/plugins/a11y-strict"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"

const rule = "a11y/focus-not-obscured"
const project = (source: string) => ({
  rootDir: "/screenproof-focus-fixture",
  files: ["focus.css"],
  readFile: (file: string) => (file === "focus.css" ? source : undefined),
})
const check = async (css: string) => runAutoExtractAudit({ project: project(css), enabledRuleIds: new Set([rule]) })
const pluginCheck = async (css: string) =>
  runRules({
    target: "focus fixture",
    project: project(css),
    config: defineConfig({ rules: { [rule]: "error" } }),
    builtInPlugins: [a11yStrictPlugin],
  })

describe("CSS pinned-edge geometry", () => {
  test("proves viewport-relative content-box clearance with CSS shorthands and a root-only declaration", async () => {
    const css = `
      :root { --strip: calc(40px + 5vh); scroll-padding: calc(var(--strip) + 10px) 0; }
      .bar { position: sticky; inset: 0 auto auto; height: var(--strip); padding: 4px 0; border-top: solid 2px black; }
    `
    for (const result of [await check(css), await pluginCheck(css)]) {
      expect(result.findings).toEqual([])
      expect(result.proved).toEqual([expect.objectContaining({ ruleId: rule, level: "interval-proved", property: expect.stringContaining("alignment") })])
    }
    const altered = await check(css.replace("+ 10px", "+ 9px"))
    expect(altered.proved).toEqual([])
    const finding = altered.findings[0]!
    expect(finding).toMatchObject({ code: rule, severity: "warning", level: "interval-proved", location: "focus.css:3 (.bar) scroll-padding-top" })
    expect(finding.counterexample).toContain("vh=")
  })

  test("uses only the corresponding scrollport and handles bottom-edge and responsive clearance", async () => {
    const css = `
      .outer { scroll-padding-bottom: 500px; }
      footer { position: fixed; bottom: 4px; height: 56px; }
      :root { scroll-padding-bottom: 60px; }
      @media (max-width: 600px) {
        :root { scroll-padding-bottom: 44px; }
        footer { height: 40px; }
      }
    `
    const result = await check(css)
    expect(result.findings).toEqual([])
    expect(result.proved[0]).toMatchObject({ ruleId: rule, level: "interval-proved" })
    const wrongContainer = await check(css.replace("scroll-padding-bottom: 44px", "scroll-padding-bottom: 43px"))
    const failure = wrongContainer.findings.find((finding) => finding.severity === "warning")!
    expect(failure).toMatchObject({ code: rule, level: "interval-proved", location: expect.stringContaining("scroll-padding-bottom") })
    expect(failure.counterexample).toContain("width")
    const models = lowerCssBundle([{ filePath: "focus.css", source: css }], { rules: new Set(["focus"]) })
    expect(models.focus.every((focus) => checkCssFocusClearance(focus).status === "proved")).toBe(true)
  })

  test("superseding positioning stays out of findings, and unknown layout cannot earn a claim", async () => {
    const overridden = await pluginCheck(".bar {position:fixed;top:0;height:66px} .bar {position:static}")
    expect(overridden.findings).toEqual([])
    expect(overridden.proved).toEqual([])
    const opaque = await check(".bar {position:fixed; top:0; height:auto} :root {scroll-padding-top:120px}")
    expect(opaque.proved).toEqual([])
    expect(opaque.findings).toContainEqual(
      expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("automatic height") })
    )
  })
})

test("clips a piecewise height against the correct viewport and preserves an invalid negative declaration's fallback", async () => {
  const css = `
    @media (min-height: 500px) {
      :root { scroll-padding-top: min(80px, 10vh); }
      .bar { position: fixed; top: 0; height: clamp(40px, 10vh, 80px); height: -2px; }
    }
  `
  const result = await check(css)
  expect(result.findings).toEqual([])
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: rule, level: "interval-proved" }))
  const failure = await check(css.replace("clamp(40px, 10vh, 80px)", "clamp(40px, 10vh, 90px)"))
  expect(failure.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "warning", level: "interval-proved", counterexample: expect.stringContaining("vh=") }))
})

test("enforces the orientation guard on affine viewport lengths", async () => {
  const css = `
    @media (orientation: portrait) {
      :root { scroll-padding-top: 10vh; }
      header { position: fixed; top: 0; height: 10vw; }
    }
  `
  const safe = await check(css)
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: rule, level: "interval-proved" }))
  const altered = await check(css.replace("orientation: portrait", "orientation: landscape"))
  expect(altered.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "warning", counterexample: expect.stringContaining("orientation=landscape") }))
})
