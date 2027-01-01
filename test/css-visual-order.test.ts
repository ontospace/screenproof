import { describe, expect, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { defineConfig } from "../src/kernel/define"
import { runRules } from "../src/kernel/runner"
import { a11yStrictPlugin } from "../src/plugins/a11y-strict"
import { performancePlugin } from "../src/plugins/performance"
import { visualOrderAnalysis } from "../src/plugins/visual-order-analysis"
import type { VerificationReceipt } from "../src/receipt"

const reading = "a11y/reading-flow"
const bidi = "a11y/rtl-bidi"
const cls = "performance/cls-zero"
const snapshot = (files: Readonly<Record<string, string>>) => ({ rootDir: "/visual-layout-fixture", files: Object.keys(files), readFile: (file: string) => files[file] })
const html = (css: string, dom: string, attrs = ""): string => `<!doctype html><html ${attrs}><head><style>body{margin:0}${css}</style></head><body>${dom}</body></html>`
const audit = (rule: string, files: Readonly<Record<string, string>>, options: { readonly readingFlowSupported?: boolean } = {}) =>
  runRules({
    target: "visual layout fixture",
    project: snapshot(files),
    config: defineConfig({ rules: { [rule]: ["error", options] } }),
    builtInPlugins: [a11yStrictPlugin, performancePlugin],
  })
const inspect = (rule: string, files: Readonly<Record<string, string>>, scope: Partial<Parameters<typeof visualOrderAnalysis.run>[0]> = {}) =>
  visualOrderAnalysis.run({ project: snapshot(files), enabledRuleIds: new Set([rule]), ...scope })
const found = <T extends { readonly severity: string }>(result: { readonly findings: readonly T[] }): T[] => result.findings.filter(({ severity }) => severity === "error")

const links = `<nav id="items"><a id="a" href="#" aria-label="First"></a><a id="b" href="#" aria-label="Second"></a></nav>`
const fixedLinks = `#items {display:flex} #items a {display:block;width:60px;height:28px;background:black}`
const fixedWindow = "@media (width:640px) and (height:480px)"
const image = `<svg xmlns="http://www.w3.org/2000/svg" width="80" height="50"><rect width="80" height="50"/></svg>`
const media = `<img id="hero" loading="lazy" src="./hero.svg"><div id="neighbor"></div>`
const mediaStyles = `#hero {display:block;width:80px} #neighbor {width:100px;height:24px;background:black}`

const hasProof = (
  result: { readonly proved: readonly { readonly ruleId?: string; readonly file?: string; readonly level: string }[] },
  rule: string,
  file: string,
  level: string
) => {
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: rule, file, level }))
}

describe("source CSS visual order", () => {
  test("proves the cascaded flex order and refutes a reachable responsive reversal", async () => {
    const unbound = await inspect(reading, { "layout.css": "#items{display:flex;flex-direction:row-reverse}" })
    expect(unbound.findings).toEqual([expect.objectContaining({ code: reading, location: "layout.css:1", level: "unverified", severity: "inconclusive" })])
    expect(unbound.proved).toEqual([])
    const style = `${fixedLinks}${fixedWindow}{#items{flex-flow:row-reverse nowrap}}`
    const broken = await audit(reading, { "page.html": html(style, links) })
    expect(broken.proved).toEqual([])
    expect(found(broken)).toEqual([expect.objectContaining({ code: reading, location: "page.html:1 (#items)", level: "model-checked" })])
    expect(JSON.parse(found(broken)[0]!.counterexample!)).toMatchObject({
      viewport: { vw: "640", vh: "480" },
      direction: "ltr",
      actualOrder: ["#a", "#b"],
      visualOrder: ["#b", "#a"],
    })
    const safe = await audit(reading, { "page.html": html(`${style} nav#items {flex-direction: row}`, links) })
    expect(safe.findings).toEqual([])
    hasProof(safe, reading, "page.html", "model-checked")
    const rtl = await inspect(reading, { "page.html": html(fixedLinks, links, 'dir="rtl"') })
    expect(rtl.findings).toEqual([])
    hasProof(rtl, reading, "page.html", "model-checked")
  })

  test("compares real positioned origins in the containing block", async () => {
    const css = `#items{position:relative;width:240px;height:30px}#items a{position:absolute;top:0;width:60px;height:24px}#a{left:100px}#b{left:0}`
    const reversed = await inspect(reading, { "page.html": html(css, links) })
    expect(JSON.parse(found(reversed)[0]!.counterexample!)).toMatchObject({ visualOrder: ["#b", "#a"], pair: [{ rect: { x: "100" } }, { rect: { x: "0" } }] })
    const same = await inspect(reading, { "page.html": html(`${css}#a{left:0}#b{left:100px}`, links) })
    expect(same.findings).toEqual([])
    hasProof(same, reading, "page.html", "model-checked")
  })

  test("honors reading-flow and reading-order, including legacy browser support", async () => {
    const layout = `${fixedLinks}#items {flex-direction:row-reverse} @supports (reading-flow:flex-visual) {#items{reading-flow:flex-visual}}`
    const standard = await audit(reading, { "page.html": html(layout, links) })
    expect(standard.findings).toEqual([])
    hasProof(standard, reading, "page.html", "model-checked")
    const legacy = await audit(reading, { "page.html": html(layout, links) }, { readingFlowSupported: false })
    expect(found(legacy)).toEqual([expect.objectContaining({ code: reading, level: "model-checked" })])
    const forced = await inspect(reading, { "page.html": html(`${layout}#a{reading-order:-1}`, links) })
    expect(JSON.parse(found(forced)[0]!.counterexample!)).toMatchObject({ readingFlow: "flex-visual", actualOrder: ["#a", "#b"], visualOrder: ["#b", "#a"] })
    const positiveTab = await inspect(reading, { "page.html": html(fixedLinks, links.replace('id="b"', 'id="b" tabindex="1"')) })
    expect(JSON.parse(found(positiveTab)[0]!.counterexample!)).toMatchObject({ mode: "keyboard", actualOrder: ["#b", "#a"] })
  })

  test("uses placed grid tracks and dense filling, not the presence of order syntax", async () => {
    const grid = `#items{display:grid;grid-template-columns:repeat(2,80px);grid-template-rows:28px;grid-template-areas:"second first"}#a{grid-area:first;order:-2}#b{grid-area:second}`
    const reversed = await inspect(reading, { "grid.html": html(grid, links) })
    expect(JSON.parse(found(reversed)[0]!.counterexample!)).toMatchObject({ actualOrder: ["#a", "#b"], visualOrder: ["#b", "#a"] })
    const autoFit =
      "#items{width:610px;display:grid;gap:10px;grid-template-columns:repeat(auto-fit,minmax(100px,1fr));grid-template-rows:28px}#a{grid-column:5;grid-row:1}#b{grid-column:2;grid-row:1}"
    const repeated = await inspect(reading, { "grid.html": html(autoFit, links) })
    expect(JSON.parse(found(repeated)[0]!.counterexample!)).toMatchObject({
      visualOrder: ["#b", "#a"],
      pair: [
        { element: "#a", rect: { x: "310", width: "300" } },
        { element: "#b", rect: { x: "0", width: "300" } },
      ],
    })
    const fixed = await inspect(reading, { "grid.html": html(`${grid}#items{reading-flow:grid-rows}`, links) })
    expect(fixed.findings).toEqual([])
    hasProof(fixed, reading, "grid.html", "model-checked")
    const third = links.replace("</nav>", `<a id="c" href="#" aria-label="Third"></a></nav>`)
    const cells = `#items{display:grid;grid-template-columns:repeat(3,70px);grid-auto-rows:28px} #a,#b{grid-column:span 2}`
    const sparse = await inspect(reading, { "grid.html": html(cells, third) })
    expect(sparse.findings).toEqual([])
    hasProof(sparse, reading, "grid.html", "model-checked")
    const dense = await inspect(reading, { "grid.html": html(`${cells}#items{grid-auto-flow:row dense}`, third) })
    expect(JSON.parse(found(dense)[0]!.counterexample!)).toMatchObject({ actualOrder: ["#a", "#b", "#c"], visualOrder: ["#a", "#c", "#b"] })
  })

  test("applies CSS integer sibling selectors to the mounted children", async () => {
    const four = links.replace("</nav>", '<a id="c" href="#" aria-label="Third"></a><a id="d" href="#" aria-label="Fourth"></a></nav>')
    for (const [selector, expected] of [
      ["nth-child(-2n + 3)", ["#a", "#c", "#b", "#d"]],
      ["nth-child(0n+2)", ["#b", "#a", "#c", "#d"]],
      ["nth-child(odd)", ["#a", "#c", "#b", "#d"]],
      ["nth-child(even)", ["#b", "#d", "#a", "#c"]],
      ["nth-of-type(2n- 2)", ["#b", "#d", "#a", "#c"]],
    ] as const) {
      const failed = await inspect(reading, { "page.html": html(`${fixedLinks}#items > a:${selector}{order:-1}`, four) })
      expect(JSON.parse(found(failed)[0]!.counterexample!)).toMatchObject({ visualOrder: expected })
    }
    const mixed = links.replace('<a id="b"', '<span aria-hidden="true"></span><a id="b"')
    const byType = await inspect(reading, { "page.html": html(`${fixedLinks}#items > a:nth-of-type(2){order:-1}`, mixed) })
    expect(JSON.parse(found(byType)[0]!.counterexample!)).toMatchObject({ visualOrder: ["#b", "#a"] })
    const same = await inspect(reading, { "page.html": html(`${fixedLinks}#items > a:nth-child(0){order:-1}`, four) })
    expect(same.findings).toEqual([])
    hasProof(same, reading, "page.html", "model-checked")
    const opaque = await inspect(reading, { "page.html": html(`${fixedLinks}#items > a:nth-child(2 of a){order:-1}`, four) })
    expect(opaque.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified", message: expect.stringContaining("unsupported selector") }))
    expect(opaque.proved).toEqual([])
  })

  test("lowers finite JSX props, imported components, style objects and cascade", async () => {
    const files = {
      "main.tsx": `import './layout.css'; import { Pair } from './pair'; export function View({reverse}: {reverse:boolean}) { return <nav id="items" style={{flexDirection:reverse?'row-reverse':'row'}}><Pair/></nav> }`,
      "pair.tsx": `export const Pair = () => <><a id="a" href="#" aria-label="First"/><a id="b" href="#" aria-label="Second"/></>`,
      "layout.css": `#items{display:flex} #items a{width:60px;height:24px}`,
    }
    const bad = await inspect(reading, files)
    const caseData = JSON.parse(found(bad)[0]!.counterexample!)
    expect(caseData).toMatchObject({ actualOrder: ["#a", "#b"], visualOrder: ["#b", "#a"] })
    expect(Object.values(caseData.state.inputs)).toContain(true)
    const good = await inspect(reading, { ...files, "layout.css": `${files["layout.css"]}nav{flex-direction:row!important}` }, { onlyFiles: new Set(["layout.css"]) })
    expect(good.findings).toEqual([])
    hasProof(good, reading, "main.tsx", "model-checked")
  })
})

describe("paired direction and media-settlement proofs", () => {
  test("compares computed geometry instead of flagging a physical declaration", async () => {
    const body = `<main id="panel"></main>`
    const style = `#panel{width:80px;height:30px;margin-left:35px;background:black}`
    const physical = await audit(bidi, { "page.html": html(style, body) })
    const bad = found(physical)[0]!
    expect(bad).toMatchObject({ code: bidi, location: "page.html:1 (#panel)", level: "interval-proved" })
    expect(JSON.parse(bad.counterexample!)).toMatchObject({ ltr: { x: "35", width: "80" }, rtl: { width: "80" } })
    expect(bad.meta?.constraints).toContain("inline_mirror")
    const fixed = await audit(bidi, { "page.html": html(`${style}[dir=rtl] #panel{margin-left:0;margin-right:35px}`, body) })
    expect(fixed.findings).toEqual([])
    hasProof(fixed, bidi, "page.html", "interval-proved")
    const byDirection = await inspect(bidi, { "page.html": html(`${style}#panel:dir(rtl){margin-left:0;margin-right:35px}`, body) })
    expect(byDirection.findings).toEqual([])
    hasProof(byDirection, bidi, "page.html", "interval-proved")
    const logical = await inspect(bidi, { "page.html": html(style.replace("margin-left", "margin-inline-start"), body) })
    expect(logical.findings).toEqual([])
    hasProof(logical, bidi, "page.html", "interval-proved")
  })

  test("checks text-line extents and reports incomplete writing contexts", async () => {
    const body = `<main id="panel" style="font-size:16px;line-height:20px;white-space:nowrap">Hello</main>`
    const left = await inspect(bidi, { "page.html": html(`#panel{text-align:left}`, body) })
    expect(JSON.parse(found(left)[0]!.counterexample!)).toMatchObject({ kind: "text" })
    const logical = await inspect(bidi, { "page.html": html(`#panel{text-align:start}`, body) })
    expect(logical.findings).toEqual([])
    hasProof(logical, bidi, "page.html", "interval-proved")
    const unsupported = await inspect(bidi, { "page.html": html(`#panel{writing-mode:vertical-rl}`, body) })
    expect(unsupported.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified", message: expect.stringContaining("writing-mode") }))
    expect(unsupported.proved).toEqual([])
  })

  test("proves reserved CSS sizes and reports only actual neighbor displacement", async () => {
    const files = { "page.html": html(`${mediaStyles}${fixedWindow}{#hero{height:auto}}`, media), "hero.svg": image }
    const broken = await audit(cls, files)
    expect(broken.proved).toEqual([])
    const failure = found(broken)[0]!
    expect(failure).toMatchObject({ code: cls, location: "page.html:1 (#neighbor)", level: "interval-proved" })
    expect(JSON.parse(failure.counterexample!)).toMatchObject({
      media: [{ target: "#hero", url: "./hero.svg", size: { width: 80, height: 50 } }],
      neighbor: "#neighbor",
      before: { y: "0" },
      after: { y: "50" },
    })
    for (const reservation of ["height:50px;object-fit:cover", "aspect-ratio:8/5", "min-height:48px"]) {
      const safe = await audit(cls, { ...files, "page.html": html(`${mediaStyles}#hero{${reservation}}`, media) })
      expect(safe.findings).toEqual([])
      hasProof(safe, cls, "page.html", "interval-proved")
    }
    const single = await audit(cls, { ...files, "page.html": html(mediaStyles, media.replace('<div id="neighbor"></div>', "")) })
    expect(single.findings).toEqual([])
    hasProof(single, cls, "page.html", "interval-proved")
    const incomplete = await inspect(cls, { "page.html": files["page.html"] })
    expect(incomplete.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified" }))
    expect(incomplete.proved).toEqual([])
  })

  test("uses CSS automatic dimensions and distinguishes fallback and fixed aspect ratios", async () => {
    const hinted = media.replace("<img ", '<img width="100" height="25" ')
    const css = `${mediaStyles}#hero{height:auto;object-fit:contain}`
    const faded = await inspect(cls, { "page.html": html(css, hinted), "hero.svg": image })
    expect(JSON.parse(found(faded)[0]!.counterexample!)).toMatchObject({ before: { y: "20" }, after: { y: "50" } })
    const fixed = await inspect(cls, { "page.html": html(`${css}#hero{aspect-ratio:4/1}`, hinted), "hero.svg": image })
    expect(fixed.findings).toEqual([])
    hasProof(fixed, cls, "page.html", "interval-proved")
  })

  test("checks media batches and the browser movement threshold", async () => {
    const neighbor = '<div id="neighbor"></div>'
    const two = '<img id="a" src="./hero.svg"><img id="b" src="./hero.svg">' + neighbor
    const styles = "img{display:block;width:80px;min-height:48px}#neighbor{width:100px;height:24px;background:black}"
    const batch = await inspect(cls, { "page.html": html(styles, two), "hero.svg": image })
    const failure = found(batch)[0]!
    expect(JSON.parse(failure.counterexample!)).toMatchObject({ media: [{ target: "#a" }, { target: "#b" }], before: { y: "96" }, after: { y: "100" } })
    const near = await inspect(cls, { "page.html": html(styles.replace("48px", "47.001px"), media), "hero.svg": image })
    expect(found(near)).toEqual([])
    expect(near.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", message: expect.stringContaining("threshold") }))
    expect(near.proved).toEqual([])
  })

  test("resolves local JSX image dimensions and respects spread order when reserving space", async () => {
    const check = (attributes: string) =>
      audit(cls, {
        "hero.svg": image,
        "view.tsx": `const picture = { width: 160, height: 100, alt: "Illustration" }
          const noHeight = { width: 160, alt: "Illustration" }
          export const Images = () => <>
            <img id="hero" src="./hero.svg" style={{display: "block"}} ${attributes} />
            <div id="next" style={{height: 24, width: 120, background: "black"}} />
          </>`,
      })
    for (const attributes of ['width={160} height={100} alt="Illustration"', "{...picture}", "height={undefined} {...picture}"]) {
      const stable = await check(attributes)
      expect(stable.findings).toEqual([])
      expect(stable.proved).toEqual([expect.objectContaining({ ruleId: cls, subject: "view.tsx:4 (#hero)", level: "interval-proved" })])
    }
    for (const attributes of ["{...noHeight}", "{...picture} height={undefined}"]) {
      const moved = await check(attributes)
      expect(moved.proved).toEqual([])
      expect(moved.findings).toEqual([expect.objectContaining({ code: cls, severity: "error", location: "view.tsx:5 (#next)", level: "interval-proved" })])
      // At the spread width of 160px, the 80×50 SVG occupies 100px of height once loaded.
      expect(JSON.parse(moved.findings[0]!.counterexample!)).toMatchObject({
        media: [{ target: "#hero", url: "./hero.svg", size: { width: 80, height: 50 } }],
        neighbor: "#next",
        before: { y: "8" },
        after: { y: "108" },
      })
    }
  })

  test("pairs inline JSX media with the actual mounted sibling and reads only enumerated local assets", async () => {
    const file = `export const View = () => <main><img id="hero" src="./hero.svg" style={{display:'block', width:80}}/><div id="next" style={{height:24,width:120,background:'black'}}/></main>`
    const files = { "view.tsx": file, "hero.svg": image }
    const moved = await inspect(cls, files)
    expect(found(moved)).toContainEqual(expect.objectContaining({ code: cls, location: "view.tsx:1 (#next)", level: "interval-proved" }))
    const safe = await inspect(cls, { ...files, "view.tsx": file.replace("width:80", "width:80,height:50,objectFit:'cover'") }, { onlyFiles: new Set(["hero.svg"]) })
    expect(safe.findings).toEqual([])
    hasProof(safe, cls, "view.tsx", "interval-proved")
    const accessed: string[] = []
    const denied = await visualOrderAnalysis.run({
      project: {
        rootDir: "/fixture",
        files: ["view.tsx"],
        readFile: (name) => {
          accessed.push(name)
          return name === "view.tsx" ? file.replace("./hero.svg", "../hero.svg") : image
        },
      },
      enabledRuleIds: new Set([cls]),
    })
    expect(accessed.every((name) => name === "view.tsx")).toBe(true)
    expect(denied.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive" }))
  })

  test("does not claim a partial search after the state or time bound", async () => {
    const files = { "page.html": html(fixedLinks, links) }
    for (const scope of [{ maxStates: 1, timeoutMs: 0 }, { signal: AbortSignal.abort() }]) {
      const incomplete = await inspect(reading, files, scope)
      expect(incomplete.proved).toEqual([])
      expect(incomplete.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified" }))
    }
  })
})

test("CLI runs the same reading-flow model for the configured browser profile", () => {
  const root = mkdtempSync(join(tmpdir(), "screenproof-visual-order-cli-"))
  try {
    writeFileSync(join(root, "index.html"), html(`${fixedLinks}#items{flex-direction:row-reverse;reading-flow:flex-visual}`, links))
    for (const readingFlowSupported of [true, false]) {
      writeFileSync(join(root, "screenproof.config.json"), JSON.stringify({ extends: [], rules: { [reading]: ["error", { readingFlowSupported }] } }))
      const child = Bun.spawnSync({
        cmd: [Bun.argv[0]!, resolve(import.meta.dir, "../src/bin/screenproof.ts"), "check", ".", "--no-cache", "--format", "json"],
        cwd: root,
        timeout: 10_000,
      })
      const report = JSON.parse(child.stdout.toString()) as VerificationReceipt
      expect(child.exitCode).toBe(readingFlowSupported ? 0 : 1)
      if (readingFlowSupported) hasProof(report, reading, "index.html", "model-checked")
      else expect(found(report)).toEqual([expect.objectContaining({ code: reading, location: "index.html:1 (#items)", level: "model-checked" })])
    }
  } finally {
    rmSync(root, { recursive: true, force: true })
  }
}, 24_000)
