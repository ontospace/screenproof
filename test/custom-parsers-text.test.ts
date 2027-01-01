import { describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { dirname, join } from "node:path"
import { scanProjectFiles } from "../src/bin/fs-scan"
import { renderHtmlReport } from "../src/browser/html-report"
import { verifyI18nCatalogs } from "../src/check/i18n"
import { navRules, runNav } from "../src/frameworks/web/nav"
import { NAVIGATION } from "../src/frameworks/web/nav/model"
import { matchGlob } from "../src/kernel/define"
import { sourceBatch } from "../src/standard/define"
import { readCounterexampleBindings } from "../src/verify/counterexample-bindings"
import { verifyJsdocContracts } from "../src/verify/jsdoc-contracts"
import { formatReactiveCounterexample } from "../src/verify/symbolic-reactive"
import { verifyTaintHygiene } from "../src/verify/taint/index"

describe("SVG mark of the HTML report", () => {
  const BUILT_IN = "#2DD4BF"
  const svg = (content: string, attributes = "") => `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 9 9"${attributes}>${content}</svg>`
  const header = (svgMark: string) => renderHtmlReport({ title: "Mark", svgMark })

  test("keeps an allowed tree and escapes each value one time", () => {
    const html = header(svg(`\n  <g class='a "b"'><path d="M0 0 L9 9"/></g>\n`, ` data-name="a &amp; b"`))
    expect(html).not.toContain(BUILT_IN)
    expect(html).toContain(`data-name="a &amp; b"`)
    expect(html).toContain(`<g class="a &quot;b&quot;"><path d="M0 0 L9 9"></path></g>`)
  })

  const rejected: Readonly<Record<string, string>> = {
    "script element": svg("<script>alert(1)</script>"),
    "nested script element": svg("<g><g><SCRIPT href='x'/></g></g>"),
    "prefixed script element": svg(`<s:script xmlns:s="http://www.w3.org/2000/svg">alert(1)</s:script>`),
    "event handler": svg("", ` onload="alert(1)"`),
    "mixed case event handler": svg("", ` OnLoad="alert(1)"`),
    "javascript URL": svg(`<rect fill="javascript:alert(1)"/>`),
    "javascript URL with references": svg(`<rect fill="java&#x73;cript&#58;alert(1)"/>`),
    "javascript URL with control characters": svg(`<rect fill="java&#9;scr&#10;ipt:alert(1)"/>`),
    "link element": svg(`<a href="https://x.test"><rect/></a>`),
    "use element": svg(`<use href="#x"/>`),
    "style attribute": svg(`<rect style="fill:red"/>`),
    "url function": svg(`<rect fill="url(https://x.test/a)"/>`),
    "foreign object": svg("<foreignObject><p>x</p></foreignObject>"),
    "foreign namespace": `<svg xmlns="http://www.w3.org/1999/xhtml"><rect/></svg>`,
    "text content": svg("text"),
    "character data section": svg("<![CDATA[<script>alert(1)</script>]]>"),
    comment: svg("<!-- --><rect/>"),
    "processing instruction": svg("<?xml-stylesheet href='x'?>"),
    "declared entity": `<!DOCTYPE svg [<!ENTITY x "javascript:alert(1)">]>${svg(`<rect fill="&x;"/>`)}`,
    "undeclared entity": svg(`<rect class="&x;"/>`),
    "markup in a value": svg(`<rect class="&lt;script&gt;"/>`),
    "missing end tag": `<svg><g></svg>`,
    "duplicate attribute": svg(`<rect class="a" class="b"/>`),
    "attribute without a value": svg("<rect class/>"),
    "content after the root": `${svg("<rect/>")}<script>alert(1)</script>`,
    "other root": `<g><rect/></g>`,
    empty: "",
    "deep nesting": svg(`${"<g>".repeat(50_000)}${"</g>".repeat(50_000)}`),
  }
  for (const [name, payload] of Object.entries(rejected))
    test(`uses the built-in mark for: ${name}`, () => {
      const html = header(payload)
      expect(html === renderHtmlReport({ title: "Mark", svgMark: "prism" }) || html.includes(BUILT_IN)).toBe(true)
      expect(html).not.toMatch(/<script|alert\(1\)|onload|foreignObject|x\.test/i)
    })
})

describe("HTML in messages", () => {
  const findings = (message: string) => verifyI18nCatalogs({ sourceLocale: "en", catalogs: { en: { key: message } } }).findings.filter(({ code }) => code === "raw-html")

  test("reports the exact token of the HTML tokenizer", () => {
    for (const [message, offset, token] of [
      [`Go <a title="x>y" href=z>now</a>`, 3, `<a title="x>y" href=z>`],
      ["One\r\n😀 <b>two", 8, "<b>"],
      ["End </b >", 4, "</b >"],
      ["Note <!-- hidden -->", 5, "<!-- hidde"],
    ] as const) {
      const [found] = findings(message)
      expect(JSON.parse(found!.counterexample!)).toMatchObject({ offset, token })
    }
  })

  test("accepts text that is not a tag", () => {
    for (const message of ["1 < 2 and 3 > 2", "a <b", "<3", "</>"]) expect(findings(message)).toEqual([])
  })
})

test("an HTML link location comes from the parsed tree", async () => {
  const plugin = sourceBatch("custom-parser-nav", navRules, "source", runNav)
  // The line holds the text `<a` in an attribute value and in a comment before the link.
  const html = `<!doctype html><html><head><base href="https://inside.invalid/"></head><body>\n<p title="<a x">t</p><!-- <a y --><a href="http://outside.invalid/">Go</a></body></html>`
  const report = await plugin.rules
    .find(({ id }) => id === NAVIGATION)!
    .analysis!.run({
      project: { rootDir: "/nav", files: ["index.html"], readFile: () => html },
      enabledRuleIds: new Set([NAVIGATION]),
      bayleafBackend: "native",
      timeoutMs: 12_500,
      options: new Map([[NAVIGATION, { allowedOrigins: ["https://inside.invalid"] }]]),
    })
  const column = html.split("\n")[1]!.indexOf("<a href") + 1
  expect(report.findings.map(({ code, level, location }) => ({ code, level, location }))).toEqual([{ code: NAVIGATION, level: "smt-proved", location: `index.html:2:${column}` }])
}, 55_000)

describe("globs", () => {
  test("route folder names are plain text", () => {
    expect(matchGlob("app/[slug]/**", "app/[slug]/page.tsx")).toBe(true)
    expect(matchGlob("app/[slug]/**", "app/s/page.tsx")).toBe(false)
    expect(matchGlob("app/(auth)/*.tsx", "app/(auth)/page.tsx")).toBe(true)
    expect(matchGlob("**/+page.ts", "routes/+page.ts")).toBe(true)
    expect(matchGlob("@scope/**", "@scope/a.ts")).toBe(true)
  })

  test("stars, braces, dot files and separators", () => {
    expect(matchGlob("src/{a,{b,c}}/*.ts", "src/c/x.ts")).toBe(true)
    expect(matchGlob("./src/**", "src/.hidden/x.ts")).toBe(true)
    expect(matchGlob("**/*.ts", "x.ts")).toBe(true)
    expect(matchGlob("src\\**\\*.ts", "src\\a\\x.ts")).toBe(true)
    expect(matchGlob("src/*.ts", "src/a/x.ts")).toBe(false)
  })
})

describe(".gitignore", () => {
  const scan = (files: Readonly<Record<string, string>>, root = ""): readonly string[] => {
    const dir = mkdtempSync(join(tmpdir(), "sp-ignore-"))
    try {
      for (const [path, text] of Object.entries(files)) {
        mkdirSync(dirname(join(dir, path)), { recursive: true })
        writeFileSync(join(dir, path), text)
      }
      return scanProjectFiles(join(dir, root)).files
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  }
  const ts = "export const x = 1\n"

  test("reads character classes, escapes and comments", () => {
    expect(scan({ ".gitignore": "*.gen.[jt]s\n\\#a.ts\n#b.ts\n/top.ts\n", "x.gen.ts": ts, "x.gem.ts": ts, "#a.ts": ts, "#b.ts": ts, "top.ts": ts, "src/top.ts": ts })).toEqual([
      "#b.ts",
      "src/top.ts",
      "x.gem.ts",
    ])
  })

  test("a later rule or a deeper file can include a path again", () => {
    expect(scan({ ".gitignore": "gen\n*.tmp.ts\n!keep.tmp.ts\n", "a.tmp.ts": ts, "keep.tmp.ts": ts, "gen/a.ts": ts, "pkg/.gitignore": "!gen\n", "pkg/gen/b.ts": ts })).toEqual([
      "keep.tmp.ts",
      "pkg/gen/b.ts",
    ])
  })

  test("a parent rule that excludes the scan root does not empty the scan", () => {
    const files = { ".git/HEAD": "", ".gitignore": "work/\n*.skip.ts\n", "work/tree/a.ts": ts, "work/tree/b.skip.ts": ts }
    expect(scan(files, "work/tree")).toEqual(["a.ts"])
  })
})

describe("JSDoc tags", () => {
  const verify = (code: string) => verifyJsdocContracts([{ path: "math.ts", code }])

  test("an invariant that does not parse as one expression proves nothing", async () => {
    for (const text of ["result >= 0 junk", "result >= 0; false", "result >= 0) || (true"]) {
      const report = await verify(`/** @screenproof-invariant ${text} */\nexport const one = () => 1\n`)
      expect(report.proved).toEqual([])
      expect(report.trustBoundary).toEqual([expect.objectContaining({ reason: expect.stringContaining("outside supported") })])
    }
    expect((await verify("/** @screenproof-invariant (result >= 0) || (result < 0) */\nexport const one = () => 1\n")).proved).toHaveLength(1)
  })

  test("an invariant keeps the text after a multiplication sign", async () => {
    const refuted = await verify("/** @screenproof-invariant result === x * 2 */\nexport const same = (x: number) => x\n")
    expect(refuted.proved).toEqual([])
    expect(refuted.findings.map(({ code, level }) => ({ code, level }))).toEqual([{ code: "core/jsdoc-invariant-violation", level: "smt-proved" }])
    const proved = await verify("/** @screenproof-invariant result === x * 2 */\nexport const twice = (x: number) => x + x\n")
    expect(proved.findings).toEqual([])
    expect(proved.proved).toEqual([expect.objectContaining({ subject: "math.ts:twice", property: "result === x * 2", level: "smt-proved" })])
  })

  test("an invariant continues on the next line", async () => {
    const report = await verify("/**\n * @screenproof-invariant result > x &&\n *   result < x\n */\nexport const next = (x: number) => x + 1\n")
    expect(report.proved).toEqual([])
    expect(report.findings.map(({ code }) => code)).toEqual(["core/jsdoc-invariant-violation"])
  })

  test("a tag name in a sentence or a string is not a contract", async () => {
    const report = await verify(`/** Do not add @screenproof-pure here. */\nexport const now = () => Date.now()\nexport const text = "/** @screenproof-pure */"\n`)
    expect(report.contracts).toEqual([])
    const tagged = await verify("/** @screenproof-pure */\nexport const now = () => Date.now()\n")
    expect(tagged.findings.map(({ code }) => code)).toEqual(["core/jsdoc-purity-violation"])
  })
})

describe("taint annotations", () => {
  const sinks = async (code: string) => (await verifyTaintHygiene([{ path: "log.ts", code }])).findings.map(({ sink }) => sink)
  const parameter = (comment: string) => sinks(`export const log = (${comment} value: string) => { console.log(value) }`)
  const variable = (comment: string) => sinks(`export const log = (read: () => string) => {\n  ${comment}\n  const value = read()\n  console.log(value)\n}`)

  test("JSDoc, block and line comments give a label", async () => {
    for (const comment of ["/** @taint secret */", "/* @taint secret */", "/* from the vault, @taint pii:email */"]) {
      expect([comment, await parameter(comment)]).toEqual([comment, ["console"]])
      expect([comment, await variable(comment)]).toEqual([comment, ["console"]])
    }
    expect(await variable("// @taint auth-token")).toEqual(["console"])
  })

  test("each tag counts, and a longer word is not a label", async () => {
    expect(await parameter("/**\n * @taint public\n * @taint secret\n */")).toEqual(["console"])
    expect(await parameter("/** @taint public */")).toEqual([])
    expect(await parameter("/** @taint secretary */")).toEqual([])
  })
})

describe("solver counterexamples", () => {
  const raw = 'Counterexample:\n  b0 = false\n  e1 = (- 5)\n  label = "b0 = true"\n  e2 = 3'

  test("a string value does not change a constant", () => {
    expect([...readCounterexampleBindings(raw)]).toEqual([
      ["b0", "false"],
      ["e1", "-5"],
      ["e2", "3"],
    ])
    expect(formatReactiveCounterexample(raw, { kind: "async-race", subject: "data", fallback: "none" })).toContain("Request #-5 resumes after newer request #3")
  })
})
