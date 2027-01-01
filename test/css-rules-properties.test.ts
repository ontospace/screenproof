import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

describe("css/property-syntax", () => {
  const rule = "css/property-syntax"
  const register = (syntax: string, initial: string) => `@property --x { syntax: "${syntax}"; inherits: false; initial-value: ${initial} }\n`

  test("reports a value outside the registered grammar", async () => {
    const result = await checkCss(rule, `${register("<length>", "0px")}.a { --x: red }`)
    expect(summary(result)).toEqual(["error a.css:2 static-ir-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toEqual({ property: "--x", syntax: "<length>", value: "red" })
    const safe = await checkCss(rule, `${register("<length>", "0px")}.a { --x: 2em }\n.b { --x: inherit }`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("reads lists, alternatives and colors", async () => {
    expect((await checkCss(rule, `${register("<color>#", "red")}.a { --x: red, oklch(60% 0.2 20) }`)).findings).toEqual([])
    expect(summary(await checkCss(rule, `${register("small | <integer>", "1")}.a { --x: small }\n.a { --x: 1.5 }`))).toEqual(["error a.css:3 static-ir-proved"])
  })

  test("reports a registration that browsers ignore", async () => {
    expect(summary(await checkCss(rule, register("<length>", "red")))).toEqual(["error a.css:1 static-ir-proved"])
    expect(summary(await checkCss(rule, `@property --x { syntax: "<length>"; inherits: false }`))).toEqual(["error a.css:1 static-ir-proved"])
    expect((await checkCss(rule, `@property --x { syntax: "*"; inherits: false }`)).findings).toEqual([])
  })

  test("is inconclusive for a computed value", async () => {
    expect(summary(await checkCss(rule, `${register("<length>", "0px")}.a { --x: var(--y) }`))).toEqual(["inconclusive a.css:2 unverified"])
  })
})

describe("css/layer-order", () => {
  const rule = "css/layer-order"
  const layers = (base: string, theme: string) => `@layer base, theme;\n@layer base { ${base} }\n@layer theme { ${theme} }`

  test("reports an important declaration that loses to an earlier layer", async () => {
    const result = await checkCss(rule, layers(".a { color: red !important }", ".a:hover { color: blue !important }"))
    expect(summary(result)).toEqual(["error a.css:3 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toMatchObject({ element: ".a:hover", wins: "a.css:2", loses: "a.css:3" })
    for (const css of [
      layers(".a { color: red }", ".a { color: blue }"),
      layers(".a { color: red !important }", ".a { color: blue }"),
      layers(".a { color: red !important }", ".b { color: blue !important }"),
      layers("@media (width < 1px) { .a { color: red !important } }", "@media (width > 1px) { .a { color: blue !important } }"),
    ])
      expect((await checkCss(rule, css)).findings).toEqual([])
  })

  test("includes unlayered rules and shorthands", async () => {
    expect(summary(await checkCss(rule, `@layer x { .a { margin: 0 !important } }\n.a { margin-top: 1px !important }`))).toEqual(["error a.css:2 smt-proved"])
  })

  test("is inconclusive when another file names layers", async () => {
    const files = { "a.css": layers(".a { color: red !important }", ".a { color: blue !important }"), "b.css": "@layer theme, base;" }
    expect(summary(await checkCss(rule, files))).toEqual(["inconclusive a.css:3 unverified"])
  })
})

describe("css/ineffective-property", () => {
  const rule = "css/ineffective-property"

  test("reports an offset of a static box", async () => {
    const result = await checkCss(rule, `.a {\n  position: static;\n  top: 1px;\n}`)
    expect(summary(result)).toEqual(["error a.css:3 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toEqual({ element: ".a", property: "top", because: "position: static", at: "a.css:2" })
    const safe = await checkCss(rule, `.a { position: static; top: 1px }\n@media (width > 600px) { .a { position: sticky } }`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("reads the mode from the cascade", async () => {
    expect(summary(await checkCss(rule, `.a { display: block }\n.a.b { flex-wrap: wrap }`))).toEqual(["error a.css:2 smt-proved"])
    expect(summary(await checkCss(rule, `@media (width > 600px) { .a { display: flex } }\n.a { grid-template-columns: 1fr; display: block }`))).toEqual([
      "error a.css:2 smt-proved",
    ])
    expect((await checkCss(rule, `.a { display: block; flex-wrap: wrap }\n.a.open { display: flex }`)).findings).toEqual([])
    // No rule sets the display, so the element type decides.
    expect((await checkCss(rule, `.a { flex-wrap: wrap }`)).findings).toEqual([])
  })

  test("is inconclusive for a computed mode", async () => {
    expect(summary(await checkCss(rule, `.a { position: static; top: 1px }\n@media (width > 1px) { .a { position: var(--p) } }`))).toEqual(["inconclusive a.css:1 unverified"])
  })
})
