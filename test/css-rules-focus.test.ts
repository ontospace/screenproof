import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

const rule = "css/focus-indicator"
const check = async (css: string) => checkCss(rule, css)

describe(rule, () => {
  test("reports a removed outline without a replacement", async () => {
    const result = await check(`\n.a:focus { outline: none }`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(result.findings[0]!.message).toContain("2.4.7")
    expect(JSON.parse(result.findings[0]!.counterexample!)).toMatchObject({ element: ".a:focus", state: "keyboard focus" })
    const safe = await check(`.a:focus { outline: none; box-shadow: 0 0 0 2px blue }`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("reads each way to remove the outline", async () => {
    for (const css of ["outline: 0", "outline-style: none", "outline-width: 0px", "outline: 2px solid transparent", "outline: solid 0"])
      expect(summary(await check(`button:focus-visible { ${css} }`))).toEqual(["error a.css:1 smt-proved"])
    expect((await check(`button:focus-visible { outline: 2px solid blue }`)).findings).toEqual([])
    expect((await check(`button:focus-visible { outline: 2px solid var(--ring) }`)).findings).toEqual([])
  })

  test("joins the styles of both focus states", async () => {
    expect((await check(`.a:focus { outline: none }\n.a:focus-visible { outline: 3px solid blue }`)).findings).toEqual([])
    expect(summary(await check(`.a:focus { outline: none }\n@media (width > 600px) { .a:focus-visible { outline: 3px solid blue } }`))).toEqual(["error a.css:1 smt-proved"])
  })

  test("leaves out an element that only a script can focus", async () => {
    expect((await check(`h1[tabindex="-1"]:focus { outline: none }`)).findings).toEqual([])
    expect(summary(await check(`h1[tabindex="0"]:focus { outline: none }`))).toEqual(["error a.css:1 smt-proved"])
  })

  test("accepts an outline that only pointer focus removes", async () => {
    expect((await check(`.a:focus:not(:focus-visible) { outline: none }`)).findings).toEqual([])
  })

  test("does not accept a replacement equal to the resting style", async () => {
    expect(summary(await check(`.a { border: 1px solid red }\n.a:focus { outline: none; border: 1px solid red }`))).toEqual(["error a.css:2 smt-proved"])
  })

  test("reports an outline below the minimum area", async () => {
    const result = await check(`.a:focus { outline: 1px solid blue }`)
    expect(result.findings[0]!.message).toContain("2.4.13")
    expect(JSON.parse(result.findings[0]!.counterexample!)).toMatchObject({ width: "1px" })
  })

  test("is inconclusive for computed values and for an indicator on another element", async () => {
    expect(summary(await check(`.a:focus { outline: var(--ring) }`))).toEqual(["inconclusive a.css:1 unverified"])
    expect(summary(await check(`input:focus { outline: none }\ninput:focus + label { color: red }`))).toEqual(["inconclusive a.css:1 unverified"])
  })
})
