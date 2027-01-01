import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

const rule = "css/breakpoint-gap"
const pair = (first: string, second: string, selector = ".a") => `@media (${first}) { .a { color: red } }\n@media (${second}) { ${selector} { color: blue } }`
const check = async (css: string) => checkCss(rule, css)

describe(rule, () => {
  test("reports the width that two adjacent ranges leave uncovered", async () => {
    const result = await check(pair("max-width: 767px", "min-width: 768px"))
    expect(summary(result)).toEqual(["error a.css:2 interval-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toEqual({ element: ".a", property: "color", width: "767.5px", ranges: ["a.css:1", "a.css:2"] })
    const safe = await check(pair("width < 768px", "width >= 768px"))
    expect(safe.findings).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ level: "interval-proved" })])
  })

  test("reports one shared width, and a width between two open ranges", async () => {
    expect(JSON.parse((await check(pair("max-width: 768px", "min-width: 768px"))).findings[0]!.counterexample!).width).toBe("768px")
    expect(JSON.parse((await check(pair("width < 768px", "width > 768px"))).findings[0]!.counterexample!).width).toBe("768px")
    expect(JSON.parse((await check(pair("200px <= width <= 47.95em", "min-width: 48em").replace("200px", "20em"))).findings[0]!.counterexample!).width).toBe("47.975em")
  })

  test("accepts spacing, distant ranges, a base style and other selectors", async () => {
    for (const css of [
      pair("max-width: 767.98px", "min-width: 768px"),
      pair("max-width: 500px", "min-width: 768px"),
      `.a { color: green }\n${pair("max-width: 767px", "min-width: 768px")}`,
      pair("max-width: 767px", "min-width: 768px", ".b"),
      pair("max-width: 767px", "min-width: 768px) and (orientation: portrait"),
      pair("max-width: 1024px", "max-width: 768px"),
    ])
      expect((await check(css)).findings).toEqual([])
  })

  test("is inconclusive for ranges in different units", async () => {
    expect(summary(await check(pair("max-width: 767px", "min-width: 48em")))).toEqual(["inconclusive a.css:1 unverified"])
  })
})
