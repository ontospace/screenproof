import { describe, expect, test } from "bun:test"
import { parseColor } from "../src/check/color/parse"
import { flashSignal } from "../src/check/motion/signal"
import { cssLength } from "../src/extract/css/lengths"
import { parseStylesheets, tokenizeCss } from "../src/extract/css/syntax"
import { createsFixedBlock } from "../src/frameworks/web/dom/fixed-values"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"
import { verifySystemsDeep } from "../src/verify/deep/systems/index"

const rule = "a11y/contrast"
const audit = async (css: string) =>
  runAutoExtractAudit({
    project: { rootDir: "/screenproof-css-fixture", files: ["paint.css"], readFile: () => css },
    enabledRuleIds: new Set([rule]),
  })

const proves = async (css: string): Promise<void> => {
  const result = await audit(css)
  expect(result.findings).toEqual([])
  expect(result.proved).toEqual([expect.objectContaining({ ruleId: rule, level: "interval-proved" })])
}
const fails = async (css: string, location: string): Promise<void> => {
  const result = await audit(css)
  expect(result.proved).toEqual([])
  expect(result.findings).toEqual([expect.objectContaining({ code: rule, severity: "error", level: "interval-proved", location })])
}
const inconclusive = async (css: string, reason: string): Promise<void> => {
  const result = await audit(css)
  expect(result.proved).toEqual([])
  expect(result.findings.length).toBeGreaterThan(0)
  for (const finding of result.findings) expect(finding).toMatchObject({ severity: "inconclusive", level: "unverified" })
  expect(result.findings.some(({ message }) => message.includes(reason))).toBe(true)
}

describe("typed CSS front end", () => {
  test("lowers nested rules with the specificity of their parent list", async () => {
    const nested = (ink: string) => `.card {\n  background: white;\n  color: black;\n  &.note { color: ${ink}; background: white; }\n}`
    await proves(nested("#111"))
    await fails(nested("#aaa"), "paint.css:4 (.card.note)")
    // The list gives each branch the specificity of #id, so the later class rule loses.
    const list = (ink: string) => `#id, .a {\n  &.b { color: ${ink}; background: white; }\n}\n.a.b.c { color: black; background: white; }`
    await proves(list("#111"))
    expect((await audit(list("#aaa"))).findings.some(({ severity, location }) => severity === "error" && location.includes(".a.b"))).toBe(true)
    // Declarations after a nested rule keep their authored order.
    await proves(".x { color: #aaa; .y { top: 0 } color: #111; background: white; }")
    await fails(".x { color: #111; .y { top: 0 } color: #aaa; background: white; }", "paint.css:1 (.x)")
  })

  test("keeps nested @starting-style out of the settled style", () => {
    const sheet = parseStylesheets([{ filePath: "a.css", source: ".a { opacity: 1; @starting-style { opacity: 0 } }" }])
    expect(sheet.issues).toEqual([])
    expect(sheet.rules.map((item) => [item.selector[0]?.text, item.opaque.map(({ text }) => text), item.declarations[0]?.value[0]?.value])).toEqual([
      [".a", [], "1"],
      [".a", ["@starting-style"], "0"],
    ])
  })

  test("audits nested @starting-style as a conditional style", async () => {
    await inconclusive(".a { color: black; background: white; @starting-style { color: #aaa; } }", "@starting-style")
    await proves(".a { color: black; background: white; @starting-style { top: 0; } }")
  })

  test("a namespace limits which rules reach an element", async () => {
    const css = (second: string) =>
      `@namespace s url(http://www.w3.org/2000/svg);\n@namespace t url(${second});\ns|p { color: #aaa; background: white; }\nt|p { color: black; background: white; }`
    await proves(css("http://www.w3.org/2000/svg"))
    await fails(css("http://www.w3.org/1998/Math/MathML"), "paint.css:3 (s|p)")
  })

  test("resolves namespaces against HTML elements", async () => {
    const css = (url: string) => `@namespace n url(${url});\np { color: black; background: white; }\nn|p { color: #aaa; background: white; }`
    await fails(css("http://www.w3.org/1999/xhtml"), "paint.css:3 (n|p)")
    await inconclusive("p { color: black; background: white; }\nmissing|p { color: #aaa; background: white; }", "missing")
  })

  test("keeps the declarations around custom property blocks and adjacent delimiters", async () => {
    for (const before of ["--x:{a:b};", "--tw: ;", "width:calc(2.50px*3);", "--x:{a:b};--tw: ;width:calc(2.50px*3);", "--y:hover{c:d};", "content:'}';"]) {
      await proves(`.b {${before}color: #111; background: white }`)
      await fails(`.b {${before}color: #aaa; background: white }`, "paint.css:1 (.b)")
    }
  })

  test("reads exact lexemes and source lines from the tokenizer", () => {
    expect(tokenizeCss("2.50px*3").map(({ value }) => value)).toEqual(["2.50", "px", "*", "3"])
    const sheet = parseStylesheets([
      { filePath: "a.css", source: ".a { --x:{a:b}; --tw: ;\n  color: rgb(0 0 0 / 0.12345678901)\n    !important;\n  .b { top: 1px }\n  left: 2.50px }" },
    ])
    expect(sheet.issues).toEqual([])
    const read = sheet.rules.map((item) => [
      item.selector[0]!.text,
      item.declarations.map(({ property, value, important, line }) => [property, value.map(({ text }) => text).join(""), important, line]),
    ])
    expect(read).toEqual([
      [
        ".a",
        [
          ["--x", "{a:b}", false, 1],
          ["--tw", "", false, 1],
          ["color", "rgb(0 0 0 / 0.12345678901)", true, 2],
        ],
      ],
      [".a .b", [["top", "1px", false, 4]]],
      [".a", [["left", "2.50px", false, 5]]],
    ])
  })

  test("drops only the declaration or rule that CSS discards", async () => {
    for (const bad of ["*zoom:1;", "top 0;", "color:#fff !ie;", "color:#fff)x;", "{color:#fff}", "b:hover[x=1]{color:#fff}"]) {
      await proves(`.b {${bad}color: #111; background: white }`)
      await fails(`.b {${bad}color: #aaa; background: white }`, "paint.css:1 (.b)")
    }
    await proves(".b { color: #111; {color:#fff} background: white }")
    await fails(".b { color: #aaa; {color:#fff} background: white }", "paint.css:1 (.b)")
    // A stray brace joins the next selector, so CSS discards that rule too.
    for (const bad of ["a[x=1] { color: #fff }", "} .b { color: #fff }", ", .b { color: #fff }", "@import 'late.css';"]) {
      await proves(`.b { color: #111; background: white }\n${bad}\n.c { top: 0 }`)
      await fails(`.c { top: 0 }\n${bad}\n.b { color: #aaa; background: white }`, "paint.css:3 (.b)")
    }
  })

  test("keeps the keyframe blocks and declarations around a malformed part", () => {
    const sheet = parseStylesheets([{ filePath: "a.css", source: "@keyframes k { from { *zoom: 1; top: 0.50px } 1x { top: 9px } 50.5%, to { top: 2px } }" }])
    expect(sheet.issues).toEqual([])
    expect(
      sheet.keyframes.map(({ name, opaque, frames }) => [name, opaque, frames.map((frame) => [frame.offsets, frame.declarations.map(({ value }) => value[0]!.text)])])
    ).toEqual([
      [
        "k",
        [],
        [
          [["from"], ["0.50"]],
          [["50.5%", "to"], ["2"]],
        ],
      ],
    ])
  })

  test("limits an unsupported selector to the properties of its rule", async () => {
    const sheet = (ink: string, other: string) => `.b { color: ${ink}; background: white }\n.b >> .c { ${other} }`
    await proves(sheet("#111", "top: 0"))
    await fails(sheet("#aaa", "top: 0"), "paint.css:1 (.b)")
    await proves(".b { color: #111; background: white }\n:host(.c) { top: 0 }")
    await inconclusive(sheet("#111", "color: #fff"), "the unsupported selector '.b >> .c'")
  })

  test("names unknown at-rules, and proves nothing from them", async () => {
    const safe = ".a { color: black; background: white; }"
    await proves(safe)
    await proves(safe.slice(0, -1))
    await inconclusive(`@tailwind base;\n${safe}`, "@tailwind")
    await inconclusive(`.a { @apply ink; color: black; background: white; }`, "@apply")
    await inconclusive(`@media (width >) { .a { color: #aaa; } }\n${safe}`, "width >")
  })

  test("decides contrast for modern color functions", async () => {
    const paint = (ink: string) => `.a { color: ${ink}; background: white; }`
    for (const ink of ["oklch(0.4 0.05 250)", "oklab(40% 0.02 -0.02)", "color-mix(in srgb, black 80%, white)", "rgb(from #111 r g b)"]) await proves(paint(ink))
    for (const ink of ["oklch(0.8 0.05 250)", "oklab(80% 0.02 -0.02)", "color-mix(in srgb, black 20%, white)", "rgb(from #aaa r g b)"]) await fails(paint(ink), "paint.css:1 (.a)")
    await inconclusive(paint("light-dark(black, white)"), "color scheme")
    await inconclusive(paint("oklch(0.7 0.4 150)"), "gamut")
  })

  test("keeps authored channels that lightningcss rounds to eight bits", () => {
    const color = parseColor("rgb(0 0 0 / 50%)")
    const alpha = color.ok ? color.value.a : undefined
    expect(alpha!.lo).toBeLessThanOrEqual(0.5)
    expect(alpha!.hi).toBeGreaterThanOrEqual(0.5)
    expect(alpha!.hi - alpha!.lo).toBeLessThan(1e-12)
    const mixed = parseColor("color-mix(in srgb, red, blue)")
    expect(mixed.ok && mixed.value.r.lo <= 0.5 && mixed.value.r.hi >= 0.5).toBe(true)
  })

  test("interpolates only legacy colors in sRGB", () => {
    for (const color of ["#123", "red", "rgb(1 2 3)", "hsl(20 50% 50%)"]) expect(flashSignal(color)?.nativeSrgb).toBe(true)
    for (const color of ["oklch(0.5 0.05 20)", "color-mix(in srgb, red, blue)", "rgb(from red r g b)", "rgb(none 0 0)"]) expect(flashSignal(color)?.nativeSrgb).toBe(false)
  })

  test("uses exact calc() decimals and rejects unitless lengths", () => {
    const read = (text: string) => cssLength(tokenizeCss(text), "vw", true)
    expect(read("calc(0.1px + 0.2px)")).toMatchObject({ kind: "value", value: [{ expression: { kind: "const", value: 0.3 } }] })
    expect(read("calc(1.00000001px + 1vw)")).toMatchObject({ value: [{ expression: { left: { value: 1.00000001 } } }] })
    for (const text of ["calc(1000000px + 0.01px)", "calc(100% / 3)", "calc(1in + 1px)", "calc(pi * 1px)"]) expect(read(text).kind).toBe("unknown")
    expect(createsFixedBlock("transform", tokenizeCss("translate(10px)"))).toMatchObject({ kind: "value", value: true })
    expect(createsFixedBlock("transform", tokenizeCss("translate(10, 10px)")).kind).toBe("invalid")
    expect(createsFixedBlock("transform", tokenizeCss("perspective(none)"))).toMatchObject({ kind: "value", value: true })
    expect(createsFixedBlock("filter", tokenizeCss("blur(-1px)")).kind).toBe("invalid")
  })

  test("the symbolic layout rules read nesting, range media, and calc products from the shared model", async () => {
    const source = 'export const Card = () => <section className="box"><button className="control">Go</button></section>'
    const css = (factor: number) =>
      `.box { width: 200px; overflow-x: hidden; @media (400px <= width <= 500px) { .control { width: calc(${factor} * 100px); } } } .control { width: 80px; }`
    const broken = await verifySystemsDeep({ source, css: css(3), fileName: "card.tsx" })
    const clip = broken.reports.symbolicCss.findings.find(({ code }) => code === "css-overflow-clip")
    expect(clip).toMatchObject({ level: "smt-proved", selector: "button.control" })
    expect(clip!.witness!.vw).toBeGreaterThanOrEqual(400)
    expect(clip!.witness!.vw).toBeLessThanOrEqual(500)
    const safe = await verifySystemsDeep({ source, css: css(2), fileName: "card.tsx" })
    expect(safe.reports.symbolicCss.findings).toEqual([])
    expect(safe.proved).toContain("symbolic-css")
  })
})
