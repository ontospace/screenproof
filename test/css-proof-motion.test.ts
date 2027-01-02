import { describe, expect, test } from "bun:test"
import { analyzeMotionFlash, checkReducedMotionNeutralized, computeCssSpecificity } from "../src/check/motion"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { a11yStrictPlugin } from "../src/plugins/a11y-strict"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"

const rule = "a11y/motion-flash"
const cssProject = (source: string) => ({
  rootDir: "/screenproof-motion-fixture",
  files: ["motion.css"],
  readFile: (file: string) => (file === "motion.css" ? source : undefined),
})
const check = async (source: string) => runAutoExtractAudit({ project: cssProject(source), enabledRuleIds: new Set([rule]) })
const pluginCheck = async (source: string) =>
  runRules({
    target: "motion fixture",
    project: cssProject(source),
    config: defineConfig({ rules: { [rule]: "error" } }),
    builtInPlugins: [a11yStrictPlugin],
  })
const strobe = `
  @keyframes blink {
    from, 25%, 50%, 75%, to { background-color: #000; }
    12.5%, 37.5%, 62.5%, 87.5% { background-color: #fff; }
    25.0% { background-color: #000 !important; }
  }
`

describe("CSS motion compiler", () => {
  test("lowers each use of one keyframe definition and includes the exact temporal witness", async () => {
    const css = `${strobe}
      .quiet { animation: blink 2s linear infinite; }
      .quick { animation-name: blink; animation-duration: .8s; animation-iteration-count: infinite; }
      @media screen and (prefers-reduced-motion: reduce) { :is(.quiet, .quick) { animation: none !important; } }
    `
    for (const result of [await check(css), await pluginCheck(css)]) {
      expect(result.proved).toEqual([])
      const violations = result.findings.filter((finding) => finding.severity === "error")
      expect(violations).toContainEqual(expect.objectContaining({ code: rule, level: "interval-proved", location: expect.stringContaining(".quick") }))
      const hazard = violations.find((finding) => finding.location.includes(".quick"))!
      const witness = JSON.parse(hazard.counterexample!)
      expect(witness).toMatchObject({ flashes: 4, durationMs: 800, iterationCount: "infinite" })
      expect(witness.transitions).toHaveLength(8)
      expect(violations.every((finding) => !finding.message.includes("reduced-motion cascade"))).toBe(true)
    }
  })

  test("respects no-preference on the animation use, its keyframes, or both", async () => {
    const guard = (css: string) => `@media (prefers-reduced-motion: no-preference) { ${css} }`
    const use = ".fixed { animation: blink 5s 1 linear both; }"
    for (const audit of [check, pluginCheck]) {
      for (const css of [strobe + guard(use), use + guard(strobe), guard(use + strobe)]) {
        const safe = await audit(css)
        expect(safe.findings).toEqual([])
        expect(safe.proved).toEqual([expect.objectContaining({ ruleId: rule, subject: rule, level: "interval-proved" })])
      }

      const unguarded = await audit(use + strobe)
      expect(unguarded.proved).toEqual([])
      expect(unguarded.findings).toMatchObject([{ code: rule, location: "motion.css:1 (.fixed)", severity: "error", level: "static-ir-proved" }])
      expect(JSON.parse(unguarded.findings[0]!.counterexample!)).toMatchObject({
        environment: expect.stringContaining("motion=reduce"),
        animation: [{ name: "blink", duration: 5000, play: "running" }],
      })

      const fast = await audit(guard(use.replace("5s", "800ms") + strobe))
      expect(fast.proved).toEqual([])
      expect(fast.findings).toMatchObject([{ code: rule, severity: "error", level: "interval-proved", meta: { environment: expect.stringContaining("motion=no-preference") } }])
      expect(JSON.parse(fast.findings[0]!.counterexample!)).toMatchObject({ flashes: 4, durationMs: 800 })
    }
  })

  test("keeps unused keyframes out of findings and proofs", async () => {
    const unused = await pluginCheck(strobe)
    expect(unused.findings).toEqual([])
    expect(unused.proved).toEqual([])
  })

  test("unrelated, losing, or positive-duration overrides do not neutralize a running animation", async () => {
    const css = `${strobe}
      #danger { animation: blink 500ms steps(1,end) infinite !important; }
      @media (prefers-reduced-motion: reduce) {
        .unrelated { animation: none !important; }
        #danger { animation-duration: 0.01ms; animation-iteration-count: 1 !important; }
      }
    `
    const result = await check(css)
    expect(result.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "error", level: "static-ir-proved", message: expect.stringContaining("still runs") }))
    expect(computeCssSpecificity(":where(#outer) :is(.plain, #chosen):not([data-off])")).toEqual([1, 1, 0])
    expect(
      checkReducedMotionNeutralized([
        { selector: ".active", inReducedMotionMedia: false, animation: "pulse 500ms infinite" },
        { selector: ".separate", inReducedMotionMedia: true, animation: "none" },
      ]).neutralized
    ).toBe(false)
  })

  test("resolves fractional cycles and negative delay, with no extra full iteration", () => {
    const keyframes = [0, 12.5, 25, 37.5, 50, 62.5, 75, 87.5, 100].map((offset, i) => ({ offset, luminance: i % 2 }))
    const strobing = { name: "finite", durationMs: 800, iterationCount: 1, keyframes }
    expect(analyzeMotionFlash(strobing)).toMatchObject({ status: "refuted", general: { lower: 4 } })
    expect(analyzeMotionFlash({ ...strobing, iterationCount: 0.25 })).toMatchObject({ status: "proved", general: { lower: 1, upper: 1 } })
    expect(analyzeMotionFlash({ ...strobing, delayMs: -600 })).toMatchObject({ status: "proved", general: { lower: 1 } })
  })

  test("unmodeled opacity backing and mixed interpolation remain inconclusive", async () => {
    const css = `
      @keyframes fade { from { opacity: 0 } to { opacity: 1 } }
      .fade { animation: fade 200ms alternate infinite; }
      @media (prefers-reduced-motion: reduce) { .fade { animation: none; } }
    `
    const result = await check(css)
    expect(result.proved).toEqual([])
    expect(result.findings).toContainEqual(
      expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("opaque animated surface") })
    )
  })
})

test("checks distinct WCAG red flashes with discrete easing", async () => {
  const redBlue = `
    @keyframes strobe {
      0%,25%,50%,75%,100% { background: red }
      12.5%,37.5%,62.5%,87.5% { background: blue }
    }
    .sample { animation: strobe 800ms steps(1,end) 1 both; }
    @media (prefers-reduced-motion: reduce) { .sample { animation: none } }
  `
  const result = await pluginCheck(redBlue)
  const red = result.findings.find((finding) => finding.message.includes("red flashes"))!
  expect(red).toMatchObject({ code: rule, severity: "error", level: "interval-proved" })
  expect(JSON.parse(red.counterexample!)).toMatchObject({ kind: "red", flashes: 4 })
  const endingBeforeFirstPaint = await check(redBlue.replace("800ms steps", "800ms -1s steps"))
  expect(endingBeforeFirstPaint.findings).toEqual([])
  expect(endingBeforeFirstPaint.proved).toContainEqual(expect.objectContaining({ ruleId: rule, level: "interval-proved" }))
})

test("reports when a modern interpolation space needs an actual paint model", async () => {
  const css = `
    @keyframes chroma { from { background: color(srgb 0 0 0) } to { background: red } }
    .sample { animation: chroma 120ms alternate infinite; }
    @media (prefers-reduced-motion: reduce) { .sample { animation: none; } }
  `
  const result = await check(css)
  expect(result.proved).toEqual([])
  expect(result.findings.some((finding) => finding.level === "unverified" && finding.message.includes("interpolated paint"))).toBe(true)
  expect(result.findings.some((finding) => finding.severity === "error")).toBe(false)
})

test("uses a completed portable trace for the independently authored motion model", async () => {
  const receipt = await runRules({
    target: "portable motion fixture",
    project: {
      rootDir: "/motion",
      files: ["motion.json"],
      readFile: () =>
        JSON.stringify({
          name: "blink",
          durationMs: 500,
          iterationCount: 1,
          keyframes: [
            { offset: 0, luminance: 0 },
            { offset: 100, luminance: 1 },
          ],
        }),
    },
    config: defineConfig({ rules: { [rule]: "error" } }),
    builtInPlugins: [a11yStrictPlugin],
  })
  expect(receipt.findings).toEqual([])
  expect(receipt.proved).toContainEqual(expect.objectContaining({ ruleId: rule, level: "interval-proved" }))
})

test("composites opacity keyframes over their demonstrated root backdrop", async () => {
  const css = `
    :root { background: black }
    @keyframes mask {
      0%, 25%, 50%, 75%, 100% { opacity: 0; }
      12.5%, 37.5%, 62.5%, 87.5% { opacity: 1; }
    }
    body > span.mask { background: white; animation: mask 800ms steps(1,end) both; }
    @media (prefers-reduced-motion: reduce) { body > span.mask { animation: none; } }
  `
  const raised = await check(css)
  expect(raised.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "error", level: "interval-proved", location: expect.stringContaining("[opacity]") }))
  const stationary = await check(css.replace("opacity: 1", "opacity: 0"))
  expect(stationary.findings).toEqual([])
  expect(stationary.proved).toContainEqual(expect.objectContaining({ ruleId: rule, level: "interval-proved" }))
})
