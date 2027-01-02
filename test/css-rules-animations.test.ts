import { describe, expect, test } from "bun:test"
import { checkCss, summary } from "./css-rules-support"

describe("css/undefined-animation", () => {
  const rule = "css/undefined-animation"
  const frames = (name: string) => `@keyframes ${name} { to { opacity: 0 } }`

  test("reports a name without keyframes, and accepts the same name with them", async () => {
    const result = await checkCss(rule, `${frames("fade")}\n.a { animation: 1s ease-in fadee }\n.b { animation-name: fade }`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect(JSON.parse(result.findings[0]!.counterexample!)).toMatchObject({ animation: "fadee", element: ".a" })
    const safe = await checkCss(rule, `${frames("fade")}\n.a { animation: 1s ease-in fade, none }`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("finds the environment without keyframes", async () => {
    const css = `@media (width > 600px) { ${frames("slide")} }\n`
    const result = await checkCss(rule, `${css}.a { animation: slide 1s }`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    expect((await checkCss(rule, `${css}@media (width > 700px) { .a { animation: slide 1s } }`)).findings).toEqual([])
  })

  test("reports unused keyframes only in a closed project", async () => {
    const unused = await checkCss(rule, `\n${frames("old")}`)
    expect(unused.findings).toEqual([expect.objectContaining({ location: "a.css:2", message: "No declaration uses @keyframes 'old'." })])
    expect(summary(await checkCss(rule, frames("old"), "library"))).toEqual(["inconclusive a.css:1 unverified"])
    expect(summary(await checkCss(rule, { "a.css": frames("old"), "a.ts": `el.style.animationName = "old"` }))).toEqual(["inconclusive a.css:1 unverified"])
  })

  test("reads names and times through variables", async () => {
    const css = (name: string) => `${frames("fade")}\n:root { --time: 1s; --motion: ${name} }\n.a { animation: var(--motion) var(--time) }`
    expect((await checkCss(rule, css("fade"))).findings).toEqual([])
    expect(summary(await checkCss(rule, css("gone")))).toContain("error a.css:3 smt-proved")
  })

  test("is inconclusive for a computed name", async () => {
    expect(summary(await checkCss(rule, `.a { animation: var(--motion) }`))).toEqual(["inconclusive a.css:1 unverified"])
  })
})

describe("css/infinite-animation-motion", () => {
  const rule = "css/infinite-animation-motion"
  const spin = `@keyframes spin { to { rotate: 1turn } }\n`
  const reduce = (css: string) => `\n@media (prefers-reduced-motion: reduce) { ${css} }`

  test("reports an endless animation that reduced motion does not stop", async () => {
    const result = await checkCss(rule, `${spin}.a { animation: spin 1s infinite }`)
    expect(summary(result)).toEqual(["error a.css:2 smt-proved"])
    const witness = JSON.parse(result.findings[0]!.counterexample!)
    expect(witness).toMatchObject({ element: ".a", animation: "spin" })
    expect(witness.environment).toContain("prefers-reduced-motion=reduce")
    const safe = await checkCss(rule, `${spin}.a { animation: spin 1s infinite }${reduce(".a { animation: none }")}`)
    expect(safe.findings).toEqual([])
    expect(safe.proved).toHaveLength(1)
  })

  test("accepts each way to stop the animation", async () => {
    for (const css of [
      `.a { animation: spin 1s infinite }${reduce("* { animation-duration: 0s !important }")}`,
      `.a { animation: spin 1s infinite }${reduce("*, ::before { animation-iteration-count: 1 !important }")}`,
      `.a { animation: spin 1s infinite }${reduce(".a { animation-play-state: paused }")}`,
      `@media (prefers-reduced-motion: no-preference) { .a { animation-name: spin; animation-duration: 1s; animation-iteration-count: infinite } }`,
      `.a { animation: spin 1s 3 }`,
    ])
      expect((await checkCss(rule, spin + css)).findings).toEqual([])
  })

  test("finds an override that loses or covers only some widths", async () => {
    expect(summary(await checkCss(rule, `${spin}#x.a { animation: spin 1s infinite }${reduce(".a { animation: none }")}`))).toEqual(["error a.css:2 smt-proved"])
    const partial = `${spin}.a { animation-name: spin; animation-duration: 1s;\nanimation-iteration-count: infinite }\n@media (prefers-reduced-motion) and (width > 600px) { .a { animation: none } }`
    expect(summary(await checkCss(rule, partial))).toEqual(["error a.css:3 smt-proved"])
  })

  test("reads the time through a variable", async () => {
    const css = (time: string) => `${spin}:root { --time: 1s }\n.a { animation: spin var(--time) infinite }${reduce(`:root { --time: ${time} }`)}`
    expect((await checkCss(rule, css("0s"))).findings).toEqual([])
    expect(summary(await checkCss(rule, css("2s")))).toEqual(["error a.css:3 smt-proved"])
  })

  test("is inconclusive for computed values", async () => {
    expect(summary(await checkCss(rule, `${spin}.a { animation: spin var(--time) infinite }`))).toEqual(["inconclusive a.css:2 unverified"])
  })
})
