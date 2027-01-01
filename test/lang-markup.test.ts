import { describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import * as ts from "../src/lang/ts"
import { readCssDocument } from "../src/extract/css/document"
import { mediaInputs } from "../src/extract/css/visual-order/media"
import { extractSvelteObligations } from "../src/frameworks/svelte/extract"
import { extractSvelteScripts } from "../src/frameworks/svelte/sfc"
import { svelteFrameworkPlugin } from "../src/frameworks/svelte/plugin"
import { extractVueObligationsFromSfc, VUE_RULE_IDS } from "../src/frameworks/vue/extract"
import { vueFrameworkPlugin } from "../src/frameworks/vue/plugin"
import type { FrameworkVerifyContext } from "../src/frameworks/types"
import { decodeHtmlText, htmlScriptBodies, readHtmlTree } from "../src/lang/html/parse"
import { parseSvelteSfc, readSvelteSfc } from "../src/lang/svelte/parse"
import { parseVueSfc } from "../src/lang/vue/parse"
import { auditBundleSecurity } from "../src/verify/jsx-audit"
import { cssUrls, styleAttributeUrls } from "../src/verify/jsx-audit/css-urls"
import { lowerHtml } from "../src/verify/jsx-audit/html"
import { findSecretTokens, hasJavascriptScheme } from "../src/verify/jsx-audit/languages"

const documentOf = (source: string) => readCssDocument({ filePath: "page.html", source }, new Map(), { collectText: true, allowInlineStyle: true })
const context = (files: Readonly<Record<string, string>>): FrameworkVerifyContext => ({
  codeFiles: [],
  tsxFiles: [],
  allProjectPaths: Object.keys(files),
  project: { rootDir: process.cwd(), files: Object.keys(files), readFile: (path) => files[path] },
  skipSmt: true,
})

describe("HTML front end", () => {
  test("marks an implied tbody and keeps a written one", async () => {
    const implied = documentOf("<!doctype html>\n<table id=t>\n<tr><td>a</table>")!.elements
    expect(implied.map(({ tag, line, implied: mark }) => [tag, line, mark ?? false])).toEqual([
      ["html", 1, true],
      ["head", 1, true],
      ["body", 1, true],
      ["table", 2, false],
      ["tbody", 2, true],
      ["tr", 3, false],
      ["td", 3, false],
    ])
    expect(implied.find(({ tag }) => tag === "tbody")).not.toHaveProperty("offset")
    const written = documentOf("<!doctype html>\n<table>\n<tbody><tr><td>a</table>")!.elements.find(({ tag }) => tag === "tbody")!
    expect(written).toMatchObject({ line: 3, offset: 24 })
    expect(written.implied).toBeUndefined()
  })

  test("closes a paragraph before a block and keeps an inline child inside it", async () => {
    const parentOf = (source: string, tag: string) => documentOf(source)!.elements.find((node) => node.tag === tag)!.parent!.tag
    expect(parentOf("<!doctype html><p>a<div>b</div>", "div")).toBe("body")
    expect(parentOf("<!doctype html><p>a<span>b</span>", "span")).toBe("p")
  })

  test("keeps markup in script text out of the tree, with exact offsets after CRLF and a byte order mark", async () => {
    const source = "\ufeff<!doctype html>\r\n<div><script>const a = '</div>'</script><b>x</b></div>"
    const document = documentOf(source)!
    const script = document.elements.find(({ tag }) => tag === "script")!
    expect(script).toMatchObject({ line: 2, offset: source.indexOf("<script"), raw: { start: source.indexOf("const"), text: "const a = '</div>'" } })
    expect(document.elements.find(({ tag }) => tag === "b")!.parent!.tag).toBe("div")
    expect(htmlScriptBodies("<!--><script>a</script><noscript><script>b</script></noscript>")).toEqual([{ start: 13, text: "a" }])
    // An unclosed script never runs, so the document has no reliable script projection.
    expect(documentOf("<!doctype html><script>run()")).toBeUndefined()
  })

  test("decodes character references and requires standards mode", async () => {
    const document = documentOf("<!doctype html><p title='&copy;&#x41;'>a &amp; b</p>")!
    const p = document.elements.find(({ tag }) => tag === "p")!
    expect(p.attributes.get("title")).toBe("©A")
    expect(document.text!.get(p)).toEqual([{ beforeChild: 0, line: 1, value: "a & b" }])
    expect(document.textIsDecoded).toBe(true)
    expect(documentOf("<p>quirks</p>")).toBeUndefined()
  })

  test("decodes raw text with the complete entity table and keeps markup characters", async () => {
    expect(decodeHtmlText("a\r\n&hellip; &#x80; &notin; &lt <b> &unknown; &amp;lt;")).toBe("a\n\u2026 \u20ac \u2209 < <b> &unknown; &lt;")
  })

  test("gives no projection for a script whose text is parsed markup", async () => {
    expect(documentOf("<!doctype html><svg><script>run()</script></svg>")).toBeUndefined()
    expect(documentOf("<!doctype html><svg></svg><script>run()</script>")!.elements.at(-1)!.raw!.text).toBe("run()")
  })

  test("gives attributes of a repeated body tag their own position", async () => {
    const source = "text<body background='javascript:x'>"
    expect(lowerHtml(source).elements).toMatchObject([{ tag: "body", offset: 4 }])
    expect((await auditBundleSecurity([{ path: "a.html", content: source }], new Set(["javascript-url"]))).issues).toMatchObject([{ code: "javascript-url", column: 11 }])
    expect(readHtmlTree("text").elements.every(({ source: position }) => position === undefined)).toBe(true)
  })

  test("accepts a head policy, and rejects one that the browser moves to the body", async () => {
    const has = async (content: string) => (await auditBundleSecurity([{ path: "a.html", content }], new Set(["missing-csp"]))).issues.length === 0
    const meta = '<meta http-equiv="content-security-policy" content="default-src &apos;self&apos;">'
    expect(await has(`<title>x</title>${meta}`)).toBe(true)
    expect(await has(`<p>x</p>${meta}`)).toBe(false)
    expect(await has(`<template>${meta}</template>`)).toBe(false)
  })
})

describe("URL operands in markup", () => {
  test("reads CSS operands at exact offsets and ignores strings and comments", async () => {
    const css = '@import "a.css";\r\n/* url(no) */ é { background: url("j\\61 vascript:x"); content: "url(no)"; --v: url(b.png) }'
    expect(cssUrls(css)).toEqual([
      { value: "a.css", offset: 0 },
      { value: "javascript:x", offset: css.indexOf('url("j') },
      { value: "b.png", offset: css.indexOf("url(b") },
    ])
    expect(styleAttributeUrls("color: red; background: url(c)")).toEqual([{ value: "c", offset: 24 }])
  })

  test("reads every srcset candidate", async () => {
    const issues = async (srcset: string) => (await auditBundleSecurity([{ path: "a.html", content: `<img srcset="${srcset}">` }], new Set(["javascript-url"]))).issues
    expect(await issues("a.png 1x, javascript:x 2x")).toMatchObject([{ code: "javascript-url", severity: "error" }])
    expect(await issues("a.png 1x, b.png?javascript:x 2x")).toEqual([])
  })

  test("agrees with the built-in URL parser on the javascript: scheme", async () => {
    const samples = [
      "javascript:x",
      " \u0001JaVa\tScRi\npt\r:x",
      "java script:x",
      "xjavascript:x",
      "javascript",
      "javascript&colon;x",
      "/javascript:x",
      "\u00a0javascript:x",
      "java\fscript:x",
      "https://a/javascript:",
    ]
    for (const sample of samples) expect([sample, hasJavascriptScheme(sample)]).toEqual([sample, new URL(sample, "https://base.invalid/").protocol === "javascript:"])
  })

  test("finds secret tokens only at token boundaries", async () => {
    const key = "AKIA" + "A1".repeat(8)
    expect(findSecretTokens(`-----BEGIN EC PRIVATE KEY----- sk-${"a".repeat(24)} ${key}`).map(({ offset }) => offset)).toEqual([0, 31, 59])
    expect(findSecretTokens(`x${key} ${key}B sk-${"a".repeat(19)} sk-${"a".repeat(24)}_`)).toEqual([])
  })
})

describe("image sizes", () => {
  const pixels = (src: string, file = "") => mediaInputs(documentOf(`<!doctype html><img src="${src}">`)!, () => file)[0]!.pixels
  const svg = (attributes: string, body = "") => `<svg xmlns="http://www.w3.org/2000/svg" ${attributes}>${body}</svg>`

  test("reads an SVG root with whole pixel lengths and keeps other roots opaque", async () => {
    expect(pixels("a.svg", `<?xml version="1.0"?><!-- c -->${svg('width="24" height="1e1px"')}`)).toEqual({ width: 24, height: 10 })
    for (const size of ['width="100%" height="1"', 'width="2;height:3" height="1"', 'width="0x10" height="1"', 'width="100.00000001" height="1"', 'viewBox="0 0 1 1"'])
      expect(pixels("a.svg", svg(size))).toBeUndefined()
    const sized = 'width="24" height="10"'
    expect(pixels("a.svg", svg(sized, "<title>&lt;style&gt;</title>"))).toEqual({ width: 24, height: 10 })
    for (const body of ["<style>svg{width:1px}</style>", "<?x y?>", "<g>"]) expect(pixels("a.svg", svg(sized, body))).toBeUndefined()
    expect(pixels("a.svg", `<!DOCTYPE svg>${svg(sized)}`)).toBeUndefined()
  })

  test("reads raster headers from data URLs when the type agrees", async () => {
    const gif = "R0lGODlhAwACAIAAAAAAAP///yH5BAEAAAAALAAAAAADAAIAAAIBRAA7"
    expect(pixels(`data:image/gif;base64,${gif}`)).toEqual({ width: 3, height: 2 })
    expect(pixels(`data:image/png;base64,${gif}`)).toBeUndefined()
    expect(pixels("data:image/gif;base64,R0lGOD")).toBeUndefined()
  })
})

describe("component front ends", () => {
  const loop = "const n = ref(0)\nwatch(n, () => { n.value++ })"
  const both = [
    "<template><p>{{ n }}</p></template>",
    "<script>",
    "export const shared = '</div>'",
    "</script>",
    '<script setup lang="ts">',
    'import { ref, watch } from "vue"',
    loop,
    "</script>",
  ]

  test("maps both Vue script blocks and exposes the style blocks", async () => {
    const { sfc } = parseVueSfc([...both, '<style lang="scss" scoped>', "$a: 1px;", "</style>"].join("\n"), "App.vue")
    expect(sfc!.scripts.map(({ isSetup, startLine }) => [isSetup, startLine])).toEqual([
      [false, 2],
      [true, 5],
    ])
    expect(sfc!.styles).toMatchObject([{ content: "\n$a: 1px;\n", lang: "scss", scoped: true, startLine: 10 }])
    const cycle = async (source: string) => (await extractVueObligationsFromSfc(ts, undefined, "App.vue", source)).find(({ ruleId }) => ruleId === "vue/watch-cycle-divergence")
    expect(await cycle(both.join("\n"))).toMatchObject({ safe: false, line: 8 })
    expect((await cycle(both.join("\n").replace("n.value++", "console.log(n.value)")))?.safe ?? true).toBe(true)
  })

  test("reports a rejected Vue component as inconclusive for every rule", async () => {
    const output = await vueFrameworkPlugin.verify(context({ "Bad.vue": `<template><p></template>\n<script setup>\n${loop}\n</script>` }))
    expect(output.proved).toEqual([])
    expect(output.findings.map(({ code, severity }) => [code, severity])).toEqual(VUE_RULE_IDS.map((id) => [id, "inconclusive"]))
    expect(output.findings[0]).toMatchObject({ location: "Bad.vue:1", message: expect.stringContaining("The Vue compiler rejected this component") })
  })

  test("prefers the Vue 3 compiler of the project over the bundled one", async () => {
    const verifyWith = async (version: string) => {
      const rootDir = mkdtempSync(join(tmpdir(), "screenproof-vue-"))
      try {
        const directory = join(rootDir, "node_modules/@vue/compiler-sfc")
        mkdirSync(directory, { recursive: true })
        writeFileSync(join(directory, "package.json"), JSON.stringify({ name: "@vue/compiler-sfc", version, main: "index.js" }))
        writeFileSync(join(directory, "index.js"), `exports.version = "${version}"; exports.parse = () => ({ descriptor: {}, errors: [new Error("project copy ${version}")] })`)
        const files: Readonly<Record<string, string>> = { "App.vue": "<script setup>\nconst a = 1\n</script>" }
        return await vueFrameworkPlugin.verify({ ...context(files), project: { rootDir, files: Object.keys(files), readFile: (path) => files[path] } })
      } finally {
        rmSync(rootDir, { recursive: true })
      }
    }
    const current = await verifyWith("3.99.0")
    expect(current.findings).toHaveLength(VUE_RULE_IDS.length)
    expect(current.findings.every(({ message }) => message.includes("project copy 3.99.0"))).toBe(true)
    // A Vue 2 compiler cannot read Vue 3 components, so the bundled compiler reads the file.
    expect((await verifyWith("2.7.16")).findings).toEqual([])
  })

  test("reads bind:this targets from the Svelte tree", async () => {
    const source = `<script>let a, b, c, d</script>{#if a}<section title={"<p bind:this={b}>"} bind:this={a}></section>{/if}<Widget bind:this={b}/><p bind:this={c}></p><b bind:this={c}></b><x-y bind:this={d}></x-y>`
    expect([...parseSvelteSfc(source).sfc!.elementBindings].sort()).toEqual([
      ["a", "section"],
      ["b", undefined],
      ["c", undefined],
      ["d", undefined],
    ])
  })

  const component = (effect: string, style = "") =>
    `<script module lang="ts">\n  export const tag: string = "</div>"\n</script>\n<script lang="ts">\n  let n = $state(0)\n  $effect(() => { ${effect} })\n</script>\n<p>{n}</p>\n${style}`

  test("maps a Svelte module script and instance script", async () => {
    expect(extractSvelteScripts(component("n++")).map(({ isModule, startLine, endLine, scriptKind }) => [isModule, startLine, endLine, scriptKind])).toEqual([
      [true, 1, 3, "ts"],
      [false, 4, 7, "ts"],
    ])
    const cycle = async (source: string) => (await extractSvelteObligations(ts, "A.svelte", source)).find(({ ruleId }) => ruleId === "svelte/effect-state-cycle")
    expect(await cycle(component("n++"))).toMatchObject({ status: "violation", line: 6 })
    expect((await cycle(component("console.log(n)")))?.status ?? "safe").toBe("safe")
  })

  test("reads a component with SCSS and returns the original style text", async () => {
    const style = '<style lang="scss">\n$x: 1px;\n.a { // it\'s\n  &:hover { top: $x }\n}\n</style>'
    const { sfc } = await readSvelteSfc(component("n++", style), "A.svelte")
    expect(sfc!.scripts).toHaveLength(2)
    expect(sfc!.styles).toMatchObject([{ lang: "scss", startLine: 9, content: style.slice(19, -8) }])
  })

  test("reports a rejected Svelte component as inconclusive for every rule", async () => {
    const output = await svelteFrameworkPlugin.verify(context({ "Bad.svelte": component("n++", "<div>") }))
    expect(output.proved).toEqual([])
    expect(output.findings).toHaveLength(5)
    expect(output.findings.every(({ severity, message }) => severity === "inconclusive" && message.includes("The Svelte compiler rejected this component"))).toBe(true)
  })
})
