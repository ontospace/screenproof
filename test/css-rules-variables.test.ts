import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

describe("css/undefined-variable", () => {
  const rule = "css/undefined-variable"

  test("reports a name without a definition, and accepts a definition in scope or a fallback", async () => {
    const result = await checkCss(rule, `:root { --ink: red }\n.a { color: var(--inc) }`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toMatchObject({ variable: "--inc", element: ".a" })
    for (const css of [
      `:root { --ink: red }\n.a { color: var(--ink) }`,
      `.a { color: var(--inc, red) }`,
      `.card { --ink: red }\n.card .a:hover { color: var(--ink) }`,
      `@property --ink { syntax: "<color>"; inherits: true; initial-value: red }\n.a { color: var(--ink) }`,
    ]) {
      const safe = await checkCss(rule, css)
      expect(safe.findings).toEqual([])
    }
    expect((await checkCss(rule, `:root { --ink: red }\n.a { color: var(--ink) }`)).proved).toHaveLength(1)
  })

  test("finds the environment where a conditional definition is absent", async () => {
    const result = await checkCss(rule, `@media (prefers-color-scheme: dark) { html { --ink: white } }\n.a { color: var(--ink) }`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!).environment).toContain("prefers-color-scheme=light")
    const split = `@media (width >= 600px) { :root { --gap: 2px } }\n@media (width < 600px) { :root { --gap: 1px } }\n.a { gap: var(--gap) }`
    expect((await checkCss(rule, split)).findings).toEqual([])
    expect(summary(await checkCss(rule, `:root { --ink: initial }\n.a { color: var(--ink) }`))).toEqual(["error a.css:2 smt-proved"])
  })

  test("reads a nested fallback only when its guard is absent", async () => {
    expect((await checkCss(rule, `:root { --a: red }\n.a { color: var(--a, var(--b)) }`)).findings).toEqual([])
    expect(summary(await checkCss(rule, `.a { color: var(--a, var(--b)) }`))).toEqual(["error a.css:1 smt-proved"])
  })

  test("is inconclusive when the element tree, a script or a library decides", async () => {
    const scoped = await checkCss(rule, `.theme { --ink: red }\n.a { color: var(--ink) }`)
    expect(summary(scoped)).toEqual(["inconclusive a.css:2 unverified"])
    expect(scoped.findings[0]!.message).toContain("element tree")
    const script = await checkCss(rule, { "a.css": `.a { width: var(--w) }`, "a.ts": `element.style.setProperty("--w", "1px")` })
    expect(summary(script)).toEqual(["inconclusive a.css:1 unverified"])
    expect(summary(await checkCss(rule, `.a { width: var(--w) }`, "library"))).toEqual(["inconclusive a.css:1 unverified"])
    expect(summary(await checkCss(rule, `@import "missing.css";\n.a { width: var(--w) }`))).not.toContain("error a.css:2 smt-proved")
  })
})

describe("css/variable-cycle", () => {
  const rule = "css/variable-cycle"

  test("reports a cycle on one element, and accepts the same names on different elements", async () => {
    const result = await checkCss(rule, `:root {\n  --a: calc(var(--b) + 1px);\n  --b: var(--c);\n  --c: var(--a);\n}`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toMatchObject({ element: ":root", cycle: ["--a at a.css:2", "--b at a.css:3", "--c at a.css:4"] })
    const safe = await checkCss(rule, `:root { --a: var(--b); --b: 1px }\n.x { --b: var(--a) }`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
    expect(summary(await checkCss(rule, `.x { --self: var(--self) }`))).toEqual(["error a.css:1 smt-proved"])
  })

  test("needs one environment for the whole cycle", async () => {
    const pair = (second: string) => `@media (width < 600px) { .x { --a: var(--b) } }\n@media (${second}) { .x { --b: var(--a) } }`
    expect((await checkCss(rule, pair("width >= 600px"))).findings).toEqual([])
    expect(summary(await checkCss(rule, pair("width >= 500px")))).toEqual(["error a.css:1 smt-proved"])
    expect((await checkCss(rule, `.x { --a: var(--b); --b: var(--a) }\n.x { --b: 1px }`)).findings).toEqual([])
  })

  test("is inconclusive for a reference inside a fallback", async () => {
    expect(summary(await checkCss(rule, `.x { --a: var(--z, var(--b)); --b: var(--a) }`))).toContain("inconclusive a.css:1 unverified")
  })
})
