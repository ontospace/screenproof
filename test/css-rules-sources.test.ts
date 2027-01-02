import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

describe("authored positions of css rules", () => {
  test("reports the line of the .scss source, not of the compiled CSS", async () => {
    const source = (inner: string) =>
      `// A comment that the compiler removes.\n$wide: 768px;\n\n.card {\n  color: red;\n\n  @media (min-width: $wide) {\n    @media (${inner}) {\n      color: blue;\n    }\n  }\n}\n`
    const result = await checkCss("css/unsatisfiable-condition", { "a.scss": source("max-width: $wide - 1") })
    expect(summary(result)).toHaveLength(1)
    expect(result.findings[0]).toMatchObject({ severity: "error", level: "smt-proved" })
    expect(result.findings[0]!.location).toBe("a.scss:8")
    const safe = await checkCss("css/unsatisfiable-condition", { "a.scss": source("max-width: $wide + 1") })
    expect(safe.findings).toEqual([])
  })

  test("reports a declaration in a partial at its own line", async () => {
    const files = { "a.scss": `@use "part";\n`, "_part.scss": `$ink: red;\n\n.a {\n  color: var(--gone);\n}\n` }
    expect(summary(await checkCss("css/undefined-variable", files))).toEqual(["error _part.scss:4 smt-proved"])
  })

  test("reports a declaration in a component style block", async () => {
    const source = (name: string) => `<template><p class="a">x</p></template>\n<style scoped>\n.a {\n  color: var(${name});\n}\n.a { --ink: red }\n</style>\n`
    expect(summary(await checkCss("css/undefined-variable", { "A.vue": source("--gone") }))).toEqual(["error A.vue:4 smt-proved"])
    expect((await checkCss("css/undefined-variable", { "A.vue": source("--ink") })).findings).toEqual([])
  })

  test("is inconclusive for a stylesheet that does not compile", async () => {
    expect(summary(await checkCss("css/undefined-variable", { "a.scss": `.a { color: $missing }` }))).toEqual(["inconclusive a.scss:1 unverified"])
  })
})
