import { describe, expect, test } from "bun:test"
import { runZ3Smt2 } from "../src/verify/smt"
import { checkCss, summary } from "./css-rules-support"

const rule = "css/unsatisfiable-condition"
const wrap = (condition: string) => `\n@${condition} { a { color: red } }`

describe(rule, () => {
  test("reports nested range conditions that no viewport satisfies", async () => {
    const result = await checkCss(rule, `@media (min-width: 768px) {\n  @media (width < 768px) {\n    a { color: red }\n  }\n}`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toEqual({ conflict: ["@media (min-width: 768px)", "@media (width < 768px)"] })
    expect(result.proved).toEqual([])
    const safe = await checkCss(rule, `@media (min-width: 768px) {\n  @media (width <= 768px) {\n    a { color: red }\n  }\n}`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ ruleId: rule, file: "a.css", level: "smt-proved" })])
  })

  test.each([
    "media (600px <= width <= 400px)",
    "media (orientation: portrait) and (min-aspect-ratio: 16/9)",
    "media screen and (prefers-color-scheme: dark) and (prefers-color-scheme: light)",
    "media (pointer: fine) and (any-pointer: none)",
    "media (min-width: 40em) and (max-width: 30rem)",
    "media (min-resolution: 2dppx) and (max-resolution: 96dpi)",
    "media (color-gamut: p3) and (not (color-gamut: srgb))",
    "media (min-width: 101vw)  and (min-width: 1px)",
    "container card (min-width: 400px) and (max-width: 300px)",
    "container (inline-size > 50rem) and (inline-size < 20rem)",
    "supports (display: grid) and (not (display: grid))",
    "media tv",
  ])("refutes @%s", async (condition) => {
    expect(summary(await checkCss(rule, wrap(condition)))).toEqual(["error a.css:2 smt-proved"])
  })

  test.each([
    "media (400px <= width <= 600px)",
    "media (orientation: landscape) and (min-aspect-ratio: 16/9)",
    "media (pointer: fine) and (any-pointer: coarse)",
    // A reader can choose an initial font size of 10px.
    "media (min-width: 40em) and (max-width: 600px)",
    "media tv, (min-width: 1px)",
    "media not print and (min-width: 1px)",
    "container (inline-size > 50rem) and (height < 20rem)",
    "supports (display: grid) or (not (display: grid))",
  ])("accepts @%s", async (condition) => {
    const result = await checkCss(rule, wrap(condition))
    expect(result.findings).toEqual([])
    expect(result.proved).toHaveLength(1)
  })

  test("keeps independent containers apart", async () => {
    const nested = (outer: string, inner: string) => `@container ${outer} {\n@container ${inner} { a { color: red } } }`
    expect((await checkCss(rule, nested("card (width > 400px)", "page (width < 300px)"))).findings).toEqual([])
    expect(summary(await checkCss(rule, nested("card (width > 400px)", "card (width < 300px)")))).toEqual(["error a.css:2 smt-proved"])
  })

  test("joins an import condition with the conditions of the imported file", async () => {
    const files = (media: string) => ({ "a.css": `@import "b.css" ${media};`, "b.css": `\n@media (min-width: 900px) { a { color: red } }` })
    expect(summary(await checkCss(rule, files("(max-width: 800px)")))).toEqual(["error b.css:2 smt-proved"])
    expect((await checkCss(rule, files("(max-width: 1000px)"))).findings).toEqual([])
  })

  test("names a construct without a model, and still uses the other constraints", async () => {
    const open = await checkCss(rule, wrap("media (shape: round)"))
    expect(summary(open)).toEqual(["inconclusive a.css:2 unverified"])
    expect(open.findings[0]!.message).toContain("'shape'")
    expect(summary(await checkCss(rule, wrap("media (width > calc(1px + 2em))")))).toEqual(["inconclusive a.css:2 unverified"])
    expect(summary(await checkCss(rule, wrap("media (shape: round) and (width < 0px)")))).toEqual(["error a.css:2 smt-proved"])
  })

  test("is inconclusive when the solver is unavailable or interrupted", async () => {
    const css = wrap("media (min-width: 1px)")
    const timeout = (async () => ({ status: "timeout", durationMs: 0, assertionCount: 0, solverVersionTag: "test" })) as typeof runZ3Smt2
    const result = await checkCss(rule, css, "app", timeout)
    expect(summary(result)).toEqual(["inconclusive a.css:2 unverified"])
    expect(result.proved).toEqual([])
  })
})
