import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

const rule = "css/impossible-selector"
const check = async (selector: string) => checkCss(rule, `\n${selector} { color: red }`)

describe(rule, () => {
  test("reports two different ids and names the conflict", async () => {
    const result = await check(".x #a#b:hover")
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toEqual({ selector: ".x #a#b:hover", conflict: ["#a", "#b"] })
    const safe = await check(".x #a.b:hover")
    expect(safe.findings).toEqual([])
    expect(safe.proved).toEqual([expect.objectContaining({ level: "smt-proved" })])
  })

  test.each([
    ":not(*)",
    `[a="x"][a="y"]`,
    `[a="x"][a^="y"]`,
    `[lang|="en"][lang$="fr"][lang="en"]`,
    `[class="x"].y`,
    `#a[id="b"]`,
    ".a:not(.a)",
    ".a:not(.b, .a)",
    "a:is(b, i)",
    `[a*=""]`,
    "a:nth-child(0)",
    "a:nth-child(2n):nth-child(2n+1)",
    "a:first-child:nth-child(n+2)",
    "b + a:first-child",
    "div > :root",
    "input:enabled:disabled",
    "a:link:visited",
    "a:has(> #x#y)",
    "a:has(> b):not(:has(> b))",
    `#a[id^="b"]`,
  ])("refutes %s", async (selector) => {
    expect(summary(await check(selector))).toEqual(["error a.css:2 smt-proved"])
  })

  test.each([
    `[a="x"][a="X" i]`,
    `[a^="x"][a$="y"]`,
    `[class="x y"].y`,
    ".a.b",
    "a:not(.a):is(.b, .c)",
    "a:nth-child(2n):nth-child(3n)",
    "b + a:last-child",
    "a:first-of-type:nth-child(3)",
    "a::before",
    "a:has(> b):not(:has(> i))",
    "div:has(> h1):has(> h2)",
    "a:has(> #x):has(> #y)",
    "form:has([type=text]):has([type=file])",
    ".x :where(:not(pre) > code)",
    "[href]:not([href='#'])",
    `[type="text"]:focus:focus-visible`,
  ])("accepts %s", async (selector) => {
    expect((await check(selector)).findings).toEqual([])
  })

  test("finds one impossible selector in a list and in a large group", async () => {
    const rules = Array.from({ length: 100 }, (_, index) => `.c${index}, #x.c${index} { color: red }`)
    rules[70] = ".ok, #a#b { color: red }"
    expect(summary(await checkCss(rule, rules.join("\n")))).toEqual(["error a.css:71 smt-proved"])
  })

  test("is inconclusive for a selector without a model, unless the rest conflicts", async () => {
    const open = await check("a:nth-child(2n of .b)")
    expect(summary(open)).toEqual(["inconclusive a.css:2 unverified"])
    expect(open.findings[0]!.message).toContain(":nth-child")
    expect(summary(await check("#a#b:nth-child(2n of .b)"))).toEqual(["error a.css:2 smt-proved"])
  })
})
