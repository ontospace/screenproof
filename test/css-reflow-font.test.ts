import { expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser"
import { criticalRule } from "../src/extract/css/reflow/obligations"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"

// Original test font: rectangular glyphs, 1000 units per em, A=700 and W=900.
const encoded = [
  "AAEAAAAKAIAAAwAgT1MvMkUARJoAAAEoAAAAYGNtYXAA7AJIAAABnAAAAPJnbHlmxOFuCwAAApwAAABoaGVhZDFK",
  "ieQAAACsAAAANmhoZWEGsAMIAAAA5AAAACRobXR4C7gAoAAAAYgAAAAUbG9jYQA0AFsAAAKQAAAADG1heHAABwAG",
  "AAABCAAAACBuYW1lXyI5RQAAAwQAAAFrcG9zdAOmcJ4AAARwAAAAMAABAAAAAQAAQpC8Pl8PPPUAAwPoAAAAAOdd",
  "IxUAAAAA510jFQAoAAADUgLaAAAAAwACAAAAAAAAAAEAAAM0/0wAAAOEACgAMgNSAAEAAAAAAAAAAAAAAAAAAAAF",
  "AAEAAAAFAAQAAQAAAAAAAgAAAAAAAAAAAAAAAAAAAAAAAwJYAZAABQAEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA",
  "AAAAAAAAAAAAAAABAAAAAAAAAAAAAAAAPz8/PwAAACAAfgM0/0wAAAM0ALQAAAAAAAAAAAAAAAAAAAAgAAACWAAo",
  "ASwAAAK8ACgDhAAoAfQAKAAAAAIAAAADAAAAFAADAAEAAAAUAAQA3gAAAAQABAABAAAAfv//AAAAIP//AAAAAQAE",
  "AAAAAQAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAE",
  "AAQAAgAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAADAAQABAAEAAQABAAEAAQABAAE",
  "AAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAQABAAEAAAAAAAN",
  "AA0AGgAnADQAAQAoAAACJgLaAAMAADMhESEoAf7+AgLaAAABACgAAAKKAtoAAwAAMyERISgCYv2eAtoAAAEAKAAA",
  "A1IC2gADAAAzIREhKAMq/NYC2gAAAQAoAAABwgLaAAMAADMhESEoAZr+ZgLaAAAAAAoAfgABAAAAAAABABMAAAAB",
  "AAAAAAACAAcAEwABAAAAAAADABsAGgABAAAAAAAEABsAGgABAAAAAAAGABoANQADAAEECQABACYATwADAAEECQAC",
  "AA4AdQADAAEECQADADYAgwADAAEECQAEADYAgwADAAEECQAGADQAuVNjcmVlbnByb29mIEZpeHR1cmVSZWd1bGFy",
  "U2NyZWVucHJvb2YgRml4dHVyZSBSZWd1bGFyU2NyZWVucHJvb2ZGaXh0dXJlLVJlZ3VsYXIAUwBjAHIAZQBlAG4A",
  "cAByAG8AbwBmACAARgBpAHgAdAB1AHIAZQBSAGUAZwB1AGwAYQByAFMAYwByAGUAZQBuAHAAcgBvAG8AZgAgAEYA",
  "aQB4AHQAdQByAGUAIABSAGUAZwB1AGwAYQByAFMAYwByAGUAZQBuAHAAcgBvAG8AZgBGAGkAeAB0AHUAcgBlAC0A",
  "UgBlAGcAdQBsAGEAcgAAAgAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAFAAAAAwAkADoBAgNib3g=",
].join("")

const markup = (width: number, loaded = true): string =>
  `<!doctype html><html><head><style>
  ${loaded ? `@font-face { font-family: "Screenproof Fixture"; src: url("data:font/ttf;base64,${encoded}") format("truetype"); font-display: block; }` : ""}
  html { font: 20px/24px "Screenproof Fixture", sans-serif; }
  body { margin: 0 }
  #cost { width: ${width}px; overflow: hidden; white-space: nowrap; }
  </style></head><body><div id="cost" data-screenproof-critical="price">AWAW</div></body></html>`

const check = async (source: string) =>
  runAutoExtractAudit({
    project: { rootDir: "/font-fixture", files: ["font.html"], readFile: () => source },
    enabledRuleIds: new Set([criticalRule]),
  })

test("checks fixed pixel clipping from the embedded font's actual glyph advances", async () => {
  const safe = await check(markup(64))
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: criticalRule, level: "interval-proved", subject: expect.stringContaining("#cost") }))
  const narrow = await check(markup(60))
  const fail = narrow.findings.find(({ severity }) => severity === "error")
  expect(fail).toMatchObject({ code: criticalRule, level: "interval-proved", location: expect.stringContaining("#cost") })
  const unavailable = await check(markup(60, false))
  expect(unavailable.findings).toContainEqual(
    expect.objectContaining({ code: criticalRule, level: "unverified", severity: "inconclusive", message: expect.stringContaining("unmeasured") })
  )
  expect(unavailable.proved).toEqual([])
})

test.skipIf(findChromiumBinary() === undefined)(
  "matches the fixed pixel fit of the embedded test font in Chromium",
  async () => {
    const session = await launchBrowser({ engine: "chromium", startupTimeoutMs: 10_000 })
    if (session.status !== "ready") throw new Error(session.reason)
    try {
      await session.page.setViewport(640, 480)
      for (const size of [64, 60]) {
        await session.page.navigate(`data:text/html,${encodeURIComponent(markup(size))}`)
        const result = await session.page.evaluate<{ readonly loaded: boolean; readonly available: number; readonly required: number }>(`(async () => {
        await document.fonts.ready;
        const element = document.querySelector('#cost');
        const range = document.createRange();
        range.selectNodeContents(element);
        return { loaded: [...document.fonts].some(font => font.status === "loaded"), available: element.clientWidth, required: range.getBoundingClientRect().width };
      })()`)
        expect(result).toEqual({ loaded: true, available: size, required: 64 })
      }
    } finally {
      await session.close()
    }
  },
  25_000
)
