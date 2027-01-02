import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

const rule = "css/overridden-declaration"
const check = async (css: string) => checkCss(rule, css)

describe(rule, () => {
  test("reports a declaration that a later rule always overrides", async () => {
    const result = await check(`.a { color: red }\n.a { color: blue }`)
    expect(summary(result)).toEqual(["error a.css:1 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toMatchObject({ element: ".a", winners: [{ at: "a.css:2", selector: ".a", value: "blue" }] })
    const safe = await check(`.a { color: red }\n@media (min-width: 1px) { .a { color: blue } }`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("joins several conditional rules that cover every environment", async () => {
    const pair = (max: string) => `.a { color: red }\n@media (width >= 600px) { .a { color: blue } }\n@media (max-width: ${max}) { .a { color: green } }`
    expect(summary(await check(pair("600px")))).toEqual(["error a.css:1 smt-proved"])
    expect((await check(pair("599px"))).findings).toEqual([])
  })

  test("follows importance, layers, specificity and shorthands", async () => {
    expect(summary(await check(`.a { color: red !important }\n.a { color: blue }`))).toEqual(["error a.css:2 smt-proved"])
    expect(summary(await check(`@layer base, theme;\n@layer theme { .a { color: red } }\n@layer base { #b.a { color: blue } .a { color: blue } }`))).toEqual([
      "error a.css:3 smt-proved",
      "error a.css:3 smt-proved",
    ])
    expect(summary(await check(`@layer base, theme;\n@layer theme { .a { color: red !important } }\n@layer base { .a { color: blue !important } }`))).toEqual([
      "error a.css:2 smt-proved",
    ])
    expect(summary(await check(`.a.a { color: red }\n.a { color: blue }`))).toEqual(["error a.css:2 smt-proved"])
    expect(summary(await check(`.a { margin-top: 1px }\n.a { margin: 2px }`))).toEqual(["error a.css:1 smt-proved"])
    expect((await check(`.a { margin: 2px }\n.a { margin-top: 1px }`)).findings).toEqual([])
  })

  test("follows selector containment only in the proved direction", async () => {
    expect(summary(await check(`main .a:hover { color: red }\n:is(.a, .b):hover { color: blue !important }`))).toEqual(["error a.css:1 smt-proved"])
    expect((await check(`.a { color: red }\n.a:hover { color: blue }`)).findings).toEqual([])
    expect((await check(`.a, .b { color: red }\n.a { color: blue }`)).findings).toEqual([])
    expect((await check(`.a { color: red }\n.a::before { color: blue }`)).findings).toEqual([])
  })

  test("keeps fallback values and invalid winners out of findings", async () => {
    expect((await check(`.a { height: 100vh; height: 100dvh }`)).findings).toEqual([])
    expect((await check(`.a { color: red; color: oklch(60% 0.2 20) }`)).findings).toEqual([])
    expect((await check(`.a { color: red }\n.a { color: 12px }`)).findings).toEqual([])
    expect(summary(await check(`.a { width: 1px; width: 2px }`))).toEqual(["error a.css:1 smt-proved"])
  })

  test("is inconclusive when 'revert-layer' or another sheet can change the order", async () => {
    expect(summary(await check(`.a { color: red }\n.a { color: blue }\n.b { color: revert-layer }`))).toEqual(["inconclusive a.css:1 unverified"])
    const layered = await checkCss(rule, { "a.css": `@layer x { .a { color: red } }\n@layer y { .a { color: blue } }`, "b.css": `@layer y, x;` })
    expect(layered.findings.filter(({ severity }) => severity !== "inconclusive")).toEqual([])
  })
})
