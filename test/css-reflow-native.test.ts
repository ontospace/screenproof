import { expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser"
import { criticalRule, expansionRule, reflowRule } from "../src/extract/css/reflow/obligations"
import { reflowAnalysis } from "../src/plugins/reflow-analysis"

const wrap = (css: string, body: string): string =>
  `<!doctype html><html><head><meta name="viewport" content="width=device-width, initial-scale=1"><style>html{font:16px/20px monospace} body{margin:0} ${css}</style></head><body>${body}</body></html>`

const check = async (source: string, code: string) =>
  reflowAnalysis.run({
    project: { rootDir: "/reflow-native-fixture", files: ["fixture.html"], readFile: () => source },
    enabledRuleIds: new Set([code]),
  })

interface Counterexample {
  readonly viewport: { readonly vw: string; readonly vh: string }
  readonly inlineAdvances: readonly { readonly multiplier: string }[]
}

const asFloat = (value: string): number => {
  const [num, den = "1"] = value.split("/")
  return Number(num) / Number(den)
}

test.skipIf(findChromiumBinary() === undefined)(
  "replays source geometry, text expansion and critical line clamping in Chromium",
  async () => {
    const session = await launchBrowser({ engine: "chromium", startupTimeoutMs: 10_000 })
    if (session.status !== "ready") throw new Error(session.reason)
    const readWitness = async (markup: string, code: string): Promise<Counterexample> => {
      const report = await check(markup, code)
      const failure = report.findings.find(({ severity }) => severity === "error")
      expect(failure?.level).toBe("interval-proved")
      return JSON.parse(failure!.counterexample!) as Counterexample
    }
    const visit = async (markup: string, replay: Counterexample): Promise<void> => {
      const viewport = { width: asFloat(replay.viewport.vw), height: asFloat(replay.viewport.vh) }
      expect(Number.isInteger(viewport.width) && Number.isInteger(viewport.height)).toBe(true)
      await session.page.setViewport(viewport.width, viewport.height)
      await session.page.navigate(`data:text/html,${encodeURIComponent(markup)}`)
    }
    try {
      const flex = wrap("main{display:flex;column-gap:20px} main>div{flex:0 0 170px;height:20px}", '<main><div></div><div id="target"></div></main>')
      const flexWitness = await readWitness(flex, reflowRule)
      for (const [markup, expected] of [
        [flex, true],
        [flex.replace("display:flex", "display:flex;flex-wrap:wrap"), false],
      ] as const) {
        await visit(markup, flexWitness)
        expect(await session.page.evaluate<boolean>("document.documentElement.scrollWidth > document.documentElement.clientWidth")).toBe(expected)
      }

      const text = wrap("#target{width:6ch;overflow:hidden;white-space:nowrap}", '<div id="target">ABC12</div>')
      const textWitness = await readWitness(text, expansionRule)
      const multiplier = asFloat(textWitness.inlineAdvances[0]!.multiplier)
      const cssSpacing = multiplier - 1
      expect(multiplier).toBeGreaterThan(1.2)
      await visit(text, textWitness)
      const fits = await session.page.evaluate<boolean>("document.querySelector('#target').scrollWidth === document.querySelector('#target').clientWidth")
      expect(fits).toBe(true)
      const clips = await session.page.evaluate<boolean>(`(() => {
      const el = document.querySelector('#target');
      el.style.letterSpacing = '${cssSpacing}ch';
      return el.scrollWidth > el.clientWidth;
    })()`)
      expect(clips).toBe(true)

      const critical = wrap(
        "#target{width:7ch;display:-webkit-box;-webkit-box-orient:vertical;-webkit-line-clamp:1;overflow:hidden}",
        '<div id="target" data-screenproof-critical="terms">ALPHA BETA</div>'
      )
      const criticalWitness = await readWitness(critical, criticalRule)
      for (const [markup, expected] of [
        [critical, true],
        [critical.replace("-line-clamp:1", "-line-clamp:2"), false],
      ] as const) {
        await visit(markup, criticalWitness)
        expect(await session.page.evaluate<boolean>("document.querySelector('#target').scrollHeight > document.querySelector('#target').clientHeight")).toBe(expected)
      }
    } finally {
      await session.close()
    }
  },
  25_000
)
