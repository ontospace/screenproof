import { describe, expect, test } from "bun:test"
import { lowerCssBundle } from "../src/extract/css"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { a11yStrictPlugin } from "../src/plugins/a11y-strict"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"

const rule = "a11y/contrast"
const project = (entries: Readonly<Record<string, string>>) => ({
  rootDir: "/screenproof-css-fixture",
  files: Object.keys(entries),
  readFile: (path: string) => entries[path],
})
const check = async (css: string) =>
  runAutoExtractAudit({
    project: project({ "paint.css": css }),
    enabledRuleIds: new Set([rule]),
  })
const pluginCheck = async (entries: Readonly<Record<string, string>>) =>
  runRules({
    target: "stylesheet fixture",
    project: project(entries),
    config: defineConfig({ rules: { [rule]: "error" } }),
    builtInPlugins: [a11yStrictPlugin],
  })

describe("CSS contrast compiler", () => {
  test("considers per-property importance, cascade layer order, and the exact rule in both entry points", async () => {
    const safe = `
      @layer foundation, skin;
      @layer foundation { .notice { color: black !important; background: white; } }
      @layer skin { .notice { color: #aaa !important; background-color: white; } }
      .notice { color: #bbb; }
    `
    for (const result of [await check(safe), await pluginCheck({ "paint.css": safe })]) {
      expect(result.findings).toEqual([])
      expect(result.proved).toEqual([expect.objectContaining({ ruleId: rule, subject: rule, level: "interval-proved" })])
    }
    const failed = await check(safe.replace("color: black !important", "color: black"))
    expect(failed.proved).toEqual([])
    expect(failed.findings).toEqual([expect.objectContaining({ code: rule, severity: "error", level: "interval-proved", location: "paint.css:4 (.notice)" })])
    expect(JSON.parse(failed.findings[0]!.counterexample!)).toMatchObject({ foreground: "#aaa", background: "white" })
  })

  test("resolves embedded var fallbacks, case-sensitive names, and inheritance before child substitution", async () => {
    const css = `
      :root { --Channels: 0 0 0; --stored: rgb(var(--Channels)); }
      span.label { --Channels: 170 170 170; color: var(--stored); background: var(--canvas, white); }
      .badge { --cycle: var(--cycle, #aaa); color: var(--cycle, #111); background: white; }
    `
    const result = await check(css)
    expect(result.findings).toEqual([])
    expect(result.proved[0]).toMatchObject({ ruleId: rule, level: "interval-proved" })
    const unsafe = await check(css.replace("color: var(--stored)", "color: rgb(var(--Channels))"))
    expect(unsafe.findings.some((finding) => finding.level === "interval-proved" && finding.severity === "error" && finding.location.includes(".label"))).toBe(true)
  })

  test("partitions viewports and theme matches without allowing one safe pair to hide an unsupported backdrop", async () => {
    const css = `
      :root { --ink: #111; }
      :root[data-theme=dark] { --ink: #aaa; }
      .copy { color: var(--ink); background: white; }
      @media (width > 700px) and (prefers-color-scheme: dark) {
        .copy { background-image: linear-gradient(white, black); }
      }
      .other { color: black; background: white; }
    `
    const result = await check(css)
    expect(result.proved).toEqual([])
    const fail = result.findings.find((finding) => finding.severity === "error")!
    expect(fail).toMatchObject({ code: rule, level: "interval-proved" })
    expect(fail.counterexample).toContain("data-theme=dark")
    expect(result.findings).toContainEqual(
      expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("background image") })
    )
  })

  test("does not treat an input file enumeration as a browser stylesheet load order", async () => {
    const result = await pluginCheck({
      "a.css": ".label { color: #aaa; background: #fff }",
      "b.css": ".label { color: #000; background: #fff }",
    })
    expect(result.proved).toEqual([])
    expect(result.findings.every((finding) => finding.severity === "inconclusive" && finding.level === "unverified")).toBe(true)
    expect(result.findings.some((finding) => finding.message.includes("order"))).toBe(true)
    const declaredOrder = lowerCssBundle(
      [
        { filePath: "a.css", source: ".label{color:#aaa;background:#fff}" },
        { filePath: "b.css", source: ".label{color:#000;background:#fff}" },
      ],
      { rules: new Set(["contrast"]) }
    )
    expect(declaredOrder.contrast.map(({ input }) => input.foreground)).toEqual(["#000"])
  })

  test("keeps a CSS pass from discharging a failing authored contrast model", async () => {
    const result = await pluginCheck({
      "style.css": ".text { color: #111; background: #fff; }",
      "contrast.json": JSON.stringify({ pairs: [{ id: "text", foreground: "#aaa", background: "#fff" }] }),
    })
    expect(result.findings).toContainEqual(expect.objectContaining({ code: rule, location: "contrast.json:text", severity: "error" }))
  })
})

test("lowers HSL and HWB channels without guessing the CSS initial system color", async () => {
  const safe = await check(".text { color: hsl(-.5turn 0% 2%); background: hwb(200deg 100% 0%) }")
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: rule, level: "interval-proved" }))
  const failed = await check(".text { color: hsl(120 0% 70%); background: hwb(200deg 100% 0%) }")
  expect(failed.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "error", level: "interval-proved" }))
  const initial = await check(":root {color: #aaa} .text { color: initial; background: #fff; }")
  expect(initial.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("system paint") }))
  expect(initial.findings.some((finding) => finding.location.includes(".text") && finding.severity === "error")).toBe(false)
})

test("replays a non-important cascade layer rollback and discards infeasible ancestry", async () => {
  const result = await check(`
    @layer first, second;
    @layer first { .brand { color: #000; background: #fff; } }
    @layer second { .brand { color: #aaa; color: revert-layer; } }
    #one#two > .brand { color: #aaa !important; background: #fff; }
  `)
  expect(result.findings).toEqual([])
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: rule, level: "interval-proved" }))
})

test("unknown imports invalidate source coverage rather than certifying the read subset", async () => {
  const result = await pluginCheck({ "style.css": '@import "missing.css"; .brand { color: #000; background: #fff; }' })
  expect(result.proved).toEqual([])
  expect(result.findings).toEqual([expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("missing.css") })])
})

test("does not award a CSS claim when source traversal hits a configured limit or is cancelled", async () => {
  const css = ".safe {color:#111;background:#fff}.maybe{color:#aaa;background:#fff}.override{color:#222}"
  const limited = await runAutoExtractAudit({
    project: project({ "paint.css": css }),
    maxStates: 2,
    enabledRuleIds: new Set([rule]),
  })
  expect(limited.proved).toEqual([])
  expect(limited.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("budget") }))
  const cancelled = await runAutoExtractAudit({
    project: project({ "paint.css": css }),
    signal: AbortSignal.abort(),
    enabledRuleIds: new Set([rule]),
  })
  expect(cancelled.proved).toEqual([])
  expect(cancelled.findings).toEqual([expect.objectContaining({ code: rule, severity: "inconclusive", level: "unverified", message: expect.stringContaining("cancelled") })])
})

test("checks the painted text fill independently of the underlying color declaration", async () => {
  const result = await check(".copy { color:#111; background:#fff; -webkit-text-fill-color:#aaa }")
  const finding = result.findings.find((item) => item.severity === "error")!
  expect(finding).toMatchObject({ code: rule, level: "interval-proved" })
  expect(JSON.parse(finding.counterexample!)).toMatchObject({ foreground: "#aaa", background: "#fff" })
})

test("uses the computed color for currentColor while text fill paints the glyph", async () => {
  const css = ".copy { color:#000; background:currentColor; -webkit-text-fill-color:#fff }"
  const safe = await check(css)
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: rule, level: "interval-proved" }))
  const failed = await check(css.replace("color:#000", "color:#fff"))
  expect(JSON.parse(failed.findings[0]!.counterexample!)).toMatchObject({ foreground: "#fff", background: "#fff" })
})
