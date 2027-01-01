import { expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser"
import { visualOrderAnalysis } from "../src/plugins/visual-order-analysis"

const check = async (rule: string, files: Readonly<Record<string, string>>) =>
  visualOrderAnalysis.run({
    project: { rootDir: "/browser-visual-fixture", files: Object.keys(files), readFile: (file) => files[file] },
    enabledRuleIds: new Set([rule]),
  })
const html = (css: string, body: string): string => `<!doctype html><html><head><style>body{margin:0}${css}</style></head><body>${body}</body></html>`
const url = (markup: string): string => `data:text/html,${encodeURIComponent(markup)}`
const svg = `<svg xmlns="http://www.w3.org/2000/svg" width="80" height="50"><rect width="80" height="50"/></svg>`
const pair = `<nav id="list"><a id="a" href="#" aria-label="Alpha"></a><a id="b" href="#" aria-label="Beta"></a></nav>`
const itemStyle = `#list > a {width:80px;height:24px;display:block;background:black}`
const image = `<img id="asset" loading="lazy" src="./hero.svg"><div id="next"></div>`
const imageStyle = `#asset{width:80px;display:block}#next{width:120px;height:28px;background:black}`

const readRect = (id: string) => `(() => { const {x,y,width,height}=document.getElementById(${JSON.stringify(id)}).getBoundingClientRect();return {x,y,width,height}; })()`
const strings = (shape: Record<string, number>): Record<string, string> => Object.fromEntries(Object.entries(shape).map(([key, value]) => [key, String(value)]))
const types = ["rawKeyDown", "keyUp"] as const

interface OrderWitness {
  readonly viewport: { readonly vw: string; readonly vh: string }
  readonly actualOrder: readonly string[]
  readonly visualOrder: readonly string[]
  readonly pair: readonly { readonly element: string; readonly rect: Record<string, string> }[]
}

interface ShiftWitness {
  readonly viewport: { readonly vw: string; readonly vh: string }
  readonly before: Readonly<Record<string, string>>
  readonly after: Readonly<Record<string, string>>
}

interface ObservedShift {
  readonly score: number
  readonly recent: boolean
  readonly sources: readonly { readonly id: string; readonly oldY: number; readonly newY: number }[]
}

test.skipIf(findChromiumBinary() === undefined)(
  "replays flex/grid reading, RTL mirrors and native layout-shift entries in Chromium",
  async () => {
    const launch = await launchBrowser({ engine: "chromium", startupTimeoutMs: 10_000 })
    if (launch.status !== "ready") throw new Error(launch.reason)
    const { page } = launch
    let release: (() => void) | undefined
    const badMedia = html(imageStyle, image)
    const goodMedia = html(`${imageStyle}#asset{aspect-ratio:8/5;object-fit:cover}`, image)
    const server = Bun.serve({
      port: 0,
      async fetch(request) {
        const path = new URL(request.url).pathname
        if (path.endsWith("/hero.svg")) {
          await new Promise<void>((resolve) => {
            release = resolve
          })
          return new Response(svg, { headers: { "content-type": "image/svg+xml", "cache-control": "no-store" } })
        }
        return new Response(path.startsWith("/good/") ? goodMedia : badMedia, { headers: { "content-type": "text/html" } })
      },
    })
    const tab = async (): Promise<string> => {
      for (const type of types) await page.send("Input.dispatchKeyEvent", { type, key: "Tab", code: "Tab", windowsVirtualKeyCode: 9 })
      return page.evaluate<string>(`"#" + document.activeElement.id`)
    }
    try {
      await page.setViewport(640, 480)
      const flex = `${itemStyle} #list{display:flex;flex-direction:row-reverse}`
      const grid = `${itemStyle} #list{display:grid;grid-template-columns:80px 80px;grid-template-rows:24px} #a{grid-column:2;grid-row:1} #b{grid-column:1;grid-row:1}`
      const repeat = `#list>a{display:block;background:black}#list{width:610px;display:grid;gap:10px;grid-template-columns:repeat(auto-fit,minmax(100px,1fr));grid-template-rows:24px}#a{grid-column:5;grid-row:1}#b{grid-column:2;grid-row:1}`
      for (const [css, adaptation] of [
        [flex, "flex-visual"],
        [grid, "grid-rows"],
        [repeat, "grid-rows"],
      ] as const) {
        const result = await check("a11y/reading-flow", { "index.html": html(css, pair) })
        const failure = result.findings.find((row) => row.severity === "error")!
        const witness = JSON.parse(failure.counterexample!) as OrderWitness
        await page.setViewport(Number(witness.viewport.vw), Number(witness.viewport.vh))
        await page.navigate(url(html(css, pair)))
        expect(
          await page.evaluate<string[]>(`Array.from(document.querySelectorAll("a")).sort((a,b)=>a.getBoundingClientRect().x-b.getBoundingClientRect().x).map(a=>"#"+a.id)`)
        ).toEqual([...witness.visualOrder])
        expect([await tab(), await tab()]).toEqual([...witness.actualOrder])
        for (const { element, rect } of witness.pair) expect(strings(await page.evaluate<Record<string, number>>(readRect(element.slice(1))))).toEqual(rect)
        const aligned = html(`${css}#list{reading-flow:${adaptation}}`, pair)
        const passed = await check("a11y/reading-flow", { "index.html": aligned })
        expect(passed.findings).toEqual([])
        await page.navigate(url(aligned))
        expect([await tab(), await tab()]).toEqual([...witness.visualOrder])
      }

      for (const layout of ["display:flex;reading-flow:flex-visual", "display:grid;grid-template-columns:80px 80px;grid-template-rows:24px;reading-flow:grid-rows"]) {
        const markup = html(`${itemStyle}#list{${layout}}#a{position:relative;left:160px}`, pair)
        const report = await check("a11y/reading-flow", { "index.html": markup })
        const finding = report.findings.find((row) => row.severity === "error")!
        const relocated = JSON.parse(finding.counterexample!) as OrderWitness
        expect(relocated.actualOrder).toEqual(["#a", "#b"])
        expect(relocated.visualOrder).toEqual(["#b", "#a"])
        await page.setViewport(Number(relocated.viewport.vw), Number(relocated.viewport.vh))
        await page.navigate(url(markup))
        expect([await tab(), await tab()]).toEqual([...relocated.actualOrder])
        for (const { element, rect } of relocated.pair) expect(strings(await page.evaluate<Record<string, number>>(readRect(element.slice(1))))).toEqual(rect)
      }

      const panel = `<article id="card"></article>`
      const box = `#card{width:80px;height:24px;margin-left:38px;background:black}`
      const mirrored = `${box}[dir=rtl] #card{margin-left:0;margin-right:38px}`
      const first = await check("a11y/rtl-bidi", { "index.html": html(box, panel) })
      const bad = first.findings.find((row) => row.severity === "error")!
      const witness = JSON.parse(bad.counterexample!) as { viewport: { vw: string; vh: string }; ltr: Record<string, string>; rtl: Record<string, string> }
      await page.setViewport(Number(witness.viewport.vw), Number(witness.viewport.vh))
      await page.navigate(url(html(box, panel)))
      expect(strings(await page.evaluate<Record<string, number>>(readRect("card")))).toEqual(witness.ltr)
      await page.evaluate(`document.documentElement.dir="rtl"`)
      expect(strings(await page.evaluate<Record<string, number>>(readRect("card")))).toEqual(witness.rtl)
      await page.navigate(url(html(mirrored, panel)))
      const ltr = await page.evaluate<Record<string, number>>(readRect("card"))
      await page.evaluate(`document.documentElement.dir="rtl"`)
      const rtl = await page.evaluate<Record<string, number>>(readRect("card"))
      expect(ltr.x! + ltr.width! + rtl.x!).toBe(Number(witness.viewport.vw))

      for (const [path, markup, shifted] of [
        ["bad", badMedia, true],
        ["good", goodMedia, false],
      ] as const) {
        const analysis = await check("performance/cls-zero", { "index.html": markup, "hero.svg": svg })
        const row = analysis.findings.find((finding) => finding.severity === "error")
        const prediction = row?.counterexample === undefined ? undefined : (JSON.parse(row.counterexample) as ShiftWitness)
        expect(prediction !== undefined).toBe(shifted)
        if (prediction !== undefined) await page.setViewport(Number(prediction.viewport.vw), Number(prediction.viewport.vh))
        else await page.setViewport(640, 480)
        release = undefined
        await page.navigate(new URL(`${path}/page.html`, server.url).href)
        await page.evaluate(
          `(() => {window.observed=[];new PerformanceObserver(list=>window.observed.push(...list.getEntries().map(entry=>({score:entry.value,recent:entry.hadRecentInput,sources:entry.sources.map(({node,previousRect,currentRect})=>({id:node?.id,oldY:previousRect.y,newY:currentRect.y}))})))).observe({type:"layout-shift",buffered:true});})()`
        )
        const before = await page.evaluate<Record<string, number>>(readRect("next"))
        for (let i = 0; i < 10 && release === undefined; i++) await page.evaluate(`new Promise(resolve => requestAnimationFrame(resolve))`)
        if (release === undefined) throw new Error("The browser did not start the pending image fetch.")
        const finish = release as () => void
        finish()
        await page.evaluate(`document.getElementById("asset").decode().then(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))))`)
        const after = await page.evaluate<Record<string, number>>(readRect("next"))
        const entries = await page.evaluate<ObservedShift[]>(`window.observed.filter(entry=>!entry.recent && entry.score>0)`)
        if (prediction !== undefined) {
          expect(strings(before)).toEqual(prediction.before)
          expect(strings(after)).toEqual(prediction.after)
          expect(entries.flatMap(({ sources }) => sources)).toContainEqual({ id: "next", oldY: before.y!, newY: after.y! })
        } else {
          expect(before).toEqual(after)
          expect(entries).toEqual([])
        }
      }
    } finally {
      release?.()
      await server.stop(true)
      await launch.close()
    }
  },
  30_000
)
