// lemmascript-exempt(test-harness): Unit and live CDP tests for browser-grounded CEGAR witness confirmation.
import { describe, expect, test } from "bun:test"
import type { BrowserPageLike } from "../src/browser/geometry-oracle"
import { launchBrowser } from "../src/browser/launcher"
import { verifyEngineReceipt } from "../src/receipt"
import { buildActionSelector, cegarRuleId, confirmWitnessInBrowser, escapeCssAttrValue, refineFindingsWithBrowser, type CegarWitness } from "../src/verify/deep/cegar"

const makeMockPage = (opts: {
  readonly onEvaluate?: (script: string) => unknown
  readonly onClick?: (selector: string) => void
  readonly onViewport?: (width: number, height: number, dpr?: number) => void
  readonly onWait?: (ms: number) => void
}): BrowserPageLike => ({
  evaluate: async <T>(fn: string | ((...args: never[]) => T | Promise<T>)) => {
    const script = typeof fn === "string" ? fn : fn.toString()
    return (opts.onEvaluate !== undefined ? opts.onEvaluate(script) : undefined) as T
  },
  click: async (selector) => {
    opts.onClick?.(selector)
  },
  setViewport: async (width, height, dpr) => {
    opts.onViewport?.(width, height, dpr)
  },
  waitForTimeout: async (ms) => {
    opts.onWait?.(ms)
  },
})

describe("CEGAR CSS escaping safety", () => {
  test("escapes quotes, backslashes, newlines, and null bytes in attribute selectors", () => {
    const tricky = 'a"b\\c\nd\x00e\x7f'
    expect(escapeCssAttrValue(tricky)).toBe('a\\"b\\\\c\\a d\\fffd e\\7f ')
    expect(buildActionSelector(tricky)).toBe(
      [
        '[data-screenproof-action="a\\"b\\\\c\\a d\\fffd e\\7f "]',
        '[data-action="a\\"b\\\\c\\a d\\fffd e\\7f "]',
        '[data-testid="a\\"b\\\\c\\a d\\fffd e\\7f "]',
        'button[name="a\\"b\\\\c\\a d\\fffd e\\7f "]:not(:disabled)',
        'button[aria-label="a\\"b\\\\c\\a d\\fffd e\\7f "]:not(:disabled)',
        '[role="button"][aria-label="a\\"b\\\\c\\a d\\fffd e\\7f "]',
        'a[href][aria-label="a\\"b\\\\c\\a d\\fffd e\\7f "]',
        '[data-onto-action="a\\"b\\\\c\\a d\\fffd e\\7f "]',
      ].join(", ")
    )
    expect(buildActionSelector("#submit")).toBe("#submit")
    expect(buildActionSelector(".modal-close")).toBe(".modal-close")
    expect(buildActionSelector('[data-testid="ok"]')).toBe('[data-testid="ok"]')
  })

  test("passes escaped selector to page.click and safely evaluates tricky occlusion selector", async () => {
    const trickyAction = 'go"now\\1\n\x00'
    const clicked: string[] = []
    let evalCount = 0
    const page = makeMockPage({
      onClick: (sel) => clicked.push(sel),
      onEvaluate: (script) => {
        evalCount += 1
        if (script.includes("__spCegarErrors")) return true
        return {
          errorCount: 0,
          rejectionCount: 0,
          targetFound: true,
          targetText: "ok",
          targetDisabled: false,
          targetErrorAttr: false,
          stalledLoading: false,
        }
      },
    })
    const verdict = await confirmWitnessInBrowser(page, {
      kind: "event-race",
      url: "",
      actions: [trickyAction],
    })
    expect(verdict.status).toBe("spurious-refined")
    expect(evalCount).toBe(3)
    expect(clicked).toEqual([buildActionSelector(trickyAction)])
  })
})

describe("CEGAR confirmWitnessInBrowser: css-occlusion", () => {
  test("confirms occlusion with viewport and fontScale applied and mints valid browser receipt", async () => {
    const viewports: Array<[number, number]> = []
    let appliedFontScript = ""
    const page = makeMockPage({
      onViewport: (w, h) => viewports.push([w, h]),
      onEvaluate: (script) => {
        if (script.includes('style.fontSize = "')) {
          appliedFontScript = script
          return undefined
        }
        return {
          found: true,
          zeroSize: false,
          offscreen: false,
          occluded: true,
          occludedByMatches: true,
          hitSelector: "#banner",
          width: 120,
          height: 40,
          viewportWidth: 360,
          viewportHeight: 640,
          fontScaleApplied: 1.5,
        }
      },
    })
    const verdict = await confirmWitnessInBrowser(page, {
      kind: "css-occlusion",
      url: "http://example.test/",
      viewport: { width: 360, height: 640, fontScale: 1.5 },
      selector: "#save",
      expectedOccludedBy: "#banner",
    })
    expect(viewports).toEqual([[360, 640]])
    expect(appliedFontScript).toContain("150%")
    expect(verdict.status).toBe("confirmed")
    expect(verdict.measurements.hitSelector).toBe("#banner")
    expect(verifyEngineReceipt(verdict.receipt, cegarRuleId("css-occlusion"), ["browser"]).ok).toBe(true)
    expect(verifyEngineReceipt(verdict.receipt, cegarRuleId("css-occlusion"), ["smt"]).ok).toBe(false)
    expect(verifyEngineReceipt(verdict.receipt, cegarRuleId("jank"), ["browser"]).ok).toBe(false)
  })

  test("refines spurious witness when element is unoccluded or blocked by different element", async () => {
    const clearPage = makeMockPage({
      onEvaluate: () => ({
        found: true,
        zeroSize: false,
        offscreen: false,
        occluded: false,
        occludedByMatches: false,
        hitSelector: "#save",
        width: 120,
        height: 40,
        viewportWidth: 1024,
        viewportHeight: 768,
        fontScaleApplied: 1,
      }),
    })
    const clearVerdict = await confirmWitnessInBrowser(clearPage, {
      kind: "css-occlusion",
      url: "",
      selector: "#save",
    })
    expect(clearVerdict.status).toBe("spurious-refined")
    expect(verifyEngineReceipt(clearVerdict.receipt, "cegar/css-occlusion", ["browser"]).ok).toBe(true)

    const mismatchPage = makeMockPage({
      onEvaluate: () => ({
        found: true,
        zeroSize: false,
        offscreen: false,
        occluded: true,
        occludedByMatches: false,
        hitSelector: "#toast",
        width: 120,
        height: 40,
        viewportWidth: 360,
        viewportHeight: 640,
        fontScaleApplied: 1,
      }),
    })
    const mismatchVerdict = await confirmWitnessInBrowser(mismatchPage, {
      kind: "css-occlusion",
      url: "",
      selector: "#save",
      expectedOccludedBy: "#modal",
    })
    expect(mismatchVerdict.status).toBe("spurious-refined")
    expect(mismatchVerdict.measurements.occludedByMatches).toBe(false)
  })

  test("returns inconclusive when selector is missing, invalid, zero-size, or offscreen", async () => {
    const cases = [
      { found: false },
      { found: false, invalidSelector: true },
      { found: true, zeroSize: true, width: 0, height: 0 },
      { found: true, zeroSize: false, offscreen: true, width: 50, height: 20 },
    ]
    for (const probe of cases) {
      const page = makeMockPage({ onEvaluate: () => probe })
      const verdict = await confirmWitnessInBrowser(page, { kind: "css-occlusion", url: "", selector: "#bad" })
      expect(verdict.status).toBe("inconclusive")
      expect(verifyEngineReceipt(verdict.receipt, "cegar/css-occlusion", ["browser"]).ok).toBe(false)
    }
  })
})

describe("CEGAR confirmWitnessInBrowser: event-race", () => {
  test("covers confirmed, spurious-refined, and inconclusive outcomes", async () => {
    let call = 0
    const racePage = makeMockPage({
      onEvaluate: (script) => {
        if (script.includes("__spCegarErrors = store")) return true
        call += 1
        if (call === 1) {
          return { errorCount: 0, rejectionCount: 0, targetFound: true, targetText: "Idle", targetDisabled: false, targetErrorAttr: false, stalledLoading: false }
        }
        return { errorCount: 0, rejectionCount: 2, targetFound: true, targetText: "Err", targetDisabled: false, targetErrorAttr: false, stalledLoading: false }
      },
    })
    const confirmed = await confirmWitnessInBrowser(racePage, {
      kind: "event-race",
      url: "",
      actions: ["submit", "cancel"],
      targetSelector: "#status",
    })
    expect(confirmed.status).toBe("confirmed")
    expect(confirmed.measurements.newRejections).toBe(2)
    expect(verifyEngineReceipt(confirmed.receipt, "cegar/event-race", ["browser"]).ok).toBe(true)

    const cleanPage = makeMockPage({
      onEvaluate: (script) =>
        script.includes("__spCegarErrors = store")
          ? true
          : { errorCount: 0, rejectionCount: 0, targetFound: true, targetText: "Saved", targetDisabled: false, targetErrorAttr: false, stalledLoading: false },
    })
    const spurious = await confirmWitnessInBrowser(cleanPage, {
      kind: "event-race",
      url: "",
      actions: ["save"],
      targetSelector: "#status",
    })
    expect(spurious.status).toBe("spurious-refined")
    expect(verifyEngineReceipt(spurious.receipt, "cegar/event-race", ["browser"]).ok).toBe(true)

    const emptyVerdict = await confirmWitnessInBrowser(cleanPage, { kind: "event-race", url: "", actions: [] })
    expect(emptyVerdict.status).toBe("inconclusive")

    const throwingPage = makeMockPage({
      onEvaluate: (script) =>
        script.includes("__spCegarErrors = store")
          ? true
          : { errorCount: 0, rejectionCount: 0, targetFound: true, targetText: "", targetDisabled: false, targetErrorAttr: false, stalledLoading: false },
      onClick: () => {
        throw new Error("button detached")
      },
    })
    const clickErrVerdict = await confirmWitnessInBrowser(throwingPage, { kind: "event-race", url: "", actions: ["submit"] })
    expect(clickErrVerdict.status).toBe("inconclusive")
  })
})

describe("CEGAR confirmWitnessInBrowser: focus-cliff", () => {
  test("covers confirmed, spurious-refined, and inconclusive outcomes", async () => {
    let idx = 0
    const cliffPage = makeMockPage({
      onEvaluate: () => {
        idx += 1
        return idx === 1 ? { activeSelector: "#open", connected: true, visible: true } : { activeSelector: null, connected: true, visible: false }
      },
    })
    const confirmed = await confirmWitnessInBrowser(cliffPage, { kind: "focus-cliff", url: "", actions: ["open-modal", "close-modal"] })
    expect(confirmed.status).toBe("confirmed")
    expect(confirmed.measurements.afterActive).toBe("body")
    expect(verifyEngineReceipt(confirmed.receipt, "cegar/focus-cliff", ["browser"]).ok).toBe(true)

    const okPage = makeMockPage({
      onEvaluate: () => ({ activeSelector: "#open", connected: true, visible: true }),
    })
    const spurious = await confirmWitnessInBrowser(okPage, { kind: "focus-cliff", url: "", actions: ["open-modal", "close-modal"] })
    expect(spurious.status).toBe("spurious-refined")
    expect(verifyEngineReceipt(spurious.receipt, "cegar/focus-cliff", ["browser"]).ok).toBe(true)

    const empty = await confirmWitnessInBrowser(okPage, { kind: "focus-cliff", url: "", actions: [] })
    expect(empty.status).toBe("inconclusive")
  })
})

describe("CEGAR confirmWitnessInBrowser: jank", () => {
  test("covers confirmed, spurious-refined, and inconclusive outcomes", async () => {
    const jankyPage = makeMockPage({
      onEvaluate: () => ({ supported: true, frameCount: 12, avgFrameMs: 28, p95FrameMs: 42, maxFrameDeltaMs: 65, droppedFrames: 4 }),
    })
    const confirmed = await confirmWitnessInBrowser(jankyPage, { kind: "jank", url: "", sampleMs: 250, targetFps: 60 })
    expect(confirmed.status).toBe("confirmed")
    expect(confirmed.measurements.maxFrameDeltaMs).toBe(65)
    expect(verifyEngineReceipt(confirmed.receipt, "cegar/jank", ["browser"]).ok).toBe(true)

    const smoothPage = makeMockPage({
      onEvaluate: () => ({ supported: true, frameCount: 30, avgFrameMs: 8.1, p95FrameMs: 9.2, maxFrameDeltaMs: 10.5, droppedFrames: 0 }),
    })
    const spurious = await confirmWitnessInBrowser(smoothPage, { kind: "jank", url: "", targetFps: 120, maxFrameMs: 12.5 })
    expect(spurious.status).toBe("spurious-refined")
    expect(verifyEngineReceipt(spurious.receipt, "cegar/jank", ["browser"]).ok).toBe(true)

    const noRafPage = makeMockPage({
      onEvaluate: () => ({ supported: false, frameCount: 0, avgFrameMs: 0, p95FrameMs: 0, maxFrameDeltaMs: 0, droppedFrames: 0 }),
    })
    const inconclusive = await confirmWitnessInBrowser(noRafPage, { kind: "jank", url: "" })
    expect(inconclusive.status).toBe("inconclusive")
    expect(verifyEngineReceipt(inconclusive.receipt, "cegar/jank", ["browser"]).ok).toBe(false)
  })
})

describe("CEGAR refineFindingsWithBrowser", () => {
  test("runs bounded sequential batch, partitions verdicts, and converts throws to inconclusive", async () => {
    let step = 0
    const page = makeMockPage({
      onEvaluate: () => {
        step += 1
        if (step === 1) {
          return {
            found: true,
            zeroSize: false,
            offscreen: false,
            occluded: true,
            occludedByMatches: true,
            hitSelector: "#cover",
            width: 80,
            height: 30,
            viewportWidth: 400,
            viewportHeight: 600,
            fontScaleApplied: 1,
          }
        }
        if (step === 2) {
          return { supported: true, frameCount: 10, avgFrameMs: 10, p95FrameMs: 12, maxFrameDeltaMs: 14, droppedFrames: 0 }
        }
        throw new Error("tab crashed")
      },
    })
    const witnesses: readonly CegarWitness[] = [
      { kind: "css-occlusion", url: "", selector: "#btn" },
      { kind: "jank", url: "", targetFps: 60 },
      { kind: "focus-cliff", url: "", actions: ["open"] },
      { kind: "jank", url: "", targetFps: 60 },
    ]
    const batch = await refineFindingsWithBrowser(page, witnesses, { maxWitnesses: 3 })
    expect(batch.truncated).toBe(true)
    expect(batch.verdicts).toHaveLength(3)
    expect(batch.confirmed).toHaveLength(1)
    expect(batch.spurious).toHaveLength(1)
    expect(batch.inconclusive).toHaveLength(1)
    expect(batch.inconclusive[0]?.detail).toContain("tab crashed")
  })
})

describe("CEGAR live CDP CSS occlusion verification", () => {
  test("reproduces real CSS occlusion only at narrow viewport", async () => {
    const html = `<!doctype html>
<html>
  <head>
    <meta charset="utf-8" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <style>
      body { margin: 0; font-family: sans-serif; }
      #save { position: fixed; top: 20px; left: 20px; width: 140px; height: 44px; z-index: 1; }
      #banner { display: none; position: fixed; top: 0; left: 0; width: 100%; height: 100px; z-index: 10; background: red; }
      @media (max-width: 500px) {
        #banner { display: block; }
      }
    </style>
  </head>
  <body>
    <button id="save" type="button">Save</button>
    <div id="banner">Overlay</div>
  </body>
</html>`

    const server = Bun.serve({
      port: 0,
      fetch: () => new Response(html, { headers: { "content-type": "text/html; charset=utf-8" } }),
    })

    const session = await launchBrowser({ engine: "auto" })
    try {
      if (session.status !== "ready") {
        console.warn(`[skip] No browser binary available (${session.reason})`)
        return
      }
      const targetUrl = `http://127.0.0.1:${server.port}/`
      const narrow = await confirmWitnessInBrowser(session.page, {
        kind: "css-occlusion",
        url: targetUrl,
        viewport: { width: 320, height: 480 },
        selector: "#save",
        expectedOccludedBy: "#banner",
      })
      expect(narrow.status).toBe("confirmed")
      expect(narrow.measurements.hitSelector).toBe("#banner")
      expect(verifyEngineReceipt(narrow.receipt, "cegar/css-occlusion", ["browser"]).ok).toBe(true)

      const wide = await confirmWitnessInBrowser(session.page, {
        kind: "css-occlusion",
        url: targetUrl,
        viewport: { width: 1024, height: 768 },
        selector: "#save",
        expectedOccludedBy: "#banner",
      })
      expect(wide.status).toBe("spurious-refined")
      expect(wide.measurements.occluded).toBe(false)
      expect(verifyEngineReceipt(wide.receipt, "cegar/css-occlusion", ["browser"]).ok).toBe(true)
    } finally {
      if (session.status === "ready") await session.close()
      await server.stop(true)
    }
  }, 25_000)
})
