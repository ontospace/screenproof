import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

describe("css/scheme-contrast", () => {
  const rule = "css/scheme-contrast"
  const dark = (css: string) => `\n@media (prefers-color-scheme: dark) { ${css} }`

  test("reports a dark color over the light background that stays", async () => {
    const result = await checkCss(rule, `.a { color: #111; background: #fff }${dark(".a { color: #eee }")}`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    const witness = JSON.parse(result.findings[0]!.counterexample!)
    expect(witness).toMatchObject({ element: ".a", foreground: "#eee", background: "#fff" })
    expect(witness.environment).toContain("prefers-color-scheme=dark")
    const safe = await checkCss(rule, `.a { color: #111; background: #fff }${dark(".a { color: #eee; background: #111 }")}`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("follows variables and light-dark()", async () => {
    const themed = (background: string) =>
      `:root { --ink: #111; --paper: #fff }${dark(`:root { --ink: #eee; --paper: ${background} }`)}\n.a { color: var(--ink); background-color: var(--paper) }`
    expect(summary(await checkCss(rule, themed("#ddd")))).toEqual(["error a.css:3 smt-proved"])
    expect((await checkCss(rule, themed("#000"))).findings).toEqual([])
    const mixed = (scheme: string) => `:root { color-scheme: ${scheme} }\n.a { color: light-dark(#111, #eee); background: #fff }`
    expect(summary(await checkCss(rule, mixed("light dark")))).toEqual(["error a.css:2 smt-proved"])
    expect((await checkCss(rule, mixed("light"))).findings).toEqual([])
  })

  test("checks author colors that forced-colors mode keeps", async () => {
    const forced = (adjust: string) => `.a { color: #111; background: #fff }\n@media (forced-colors: active) { .a { forced-color-adjust: ${adjust}; color: #ffe } }`
    const result = await checkCss(rule, forced("none"))
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(result.findings[0]!.counterexample).toContain("forced-colors=active")
    expect((await checkCss(rule, forced("auto"))).findings).toEqual([])
  })

  test("is inconclusive for an image or a value from another element", async () => {
    expect(summary(await checkCss(rule, `.a { color: #111; background: #fff }${dark(".a { color: #eee; background: url(a.png) }")}`))).toEqual(["inconclusive a.css:1 unverified"])
    expect(summary(await checkCss(rule, `.a { color: #111; background: #fff }\n.t { --c: red }${dark(".a { color: var(--c) }")}`))).toEqual(["inconclusive a.css:1 unverified"])
  })
})

describe("css/undefined-font", () => {
  const rule = "css/undefined-font"
  const face = (name: string, extra = "font-display: optional") => `@font-face { font-family: ${name}; src: url(a.woff2); ${extra} }\n`

  test("reports a family without a source", async () => {
    const result = await checkCss(rule, `${face('"Acme Sans"')}.a { font-family: "Acme Sanz", Arial, sans-serif }`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toMatchObject({ family: "Acme Sanz", element: ".a" })
    const safe = await checkCss(rule, `${face('"Acme Sans"')}.a { font: 12px/1.5 Acme Sans, Arial, sans-serif }`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("reads a family from a variable, and a font service in another file", async () => {
    expect(summary(await checkCss(rule, `:root { --f: Acme, serif }\n.a { font-family: var(--f) }`))).toEqual(["error a.css:2 smt-proved"])
    const linked = { "a.css": `.a { font-family: "Open Sans", serif }`, "index.html": `<link href="https://fonts.example/css?family=Open+Sans">` }
    expect(summary(await checkCss(rule, linked))).toEqual(["inconclusive a.css:1 unverified"])
  })

  test("does not guess the layout shift without font metrics", async () => {
    expect(summary(await checkCss(rule, `${face("Acme", "font-display: swap")}.a { font-family: Acme, serif }`))).toEqual(["inconclusive a.css:1 unverified"])
  })
})
