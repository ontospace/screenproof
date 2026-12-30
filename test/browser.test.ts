import { describe, expect, test } from "bun:test"
import { auditPageGeometry, crawlStatechart, evaluateGeometrySnapshot, toPseudoLocaleText, type BrowserPageLike } from "../src/browser"
import type { Statechart } from "../src/statechart"

describe("browser geometry oracle and active statechart crawler", () => {
  test("evaluateGeometrySnapshot detects occlusion, small touch target, low contrast, overlap, and overflow", () => {
    const report = evaluateGeometrySnapshot({
      viewportWidth: 390,
      scrollWidth: 420,
      clientWidth: 390,
      controls: [
        { selector: "save", label: "Save", x: 10, y: 10, width: 16, height: 16, occluded: true, contrastRatio: 2.1, isLargeText: false },
        { selector: "cancel", label: "Cancel", x: 15, y: 15, width: 40, height: 32, occluded: false, contrastRatio: 7, isLargeText: false },
      ],
    })
    expect(report.ok).toBe(false)
    expect(report.issues.some((i) => i.code === "horizontal-overflow")).toBe(true)
    expect(report.issues.some((i) => i.code === "occluded-control")).toBe(true)
    expect(report.issues.some((i) => i.code === "small-touch-target")).toBe(true)
    expect(report.issues.some((i) => i.code === "low-contrast")).toBe(true)
    expect(report.issues.some((i) => i.code === "overlapping-controls")).toBe(true)
  })

  test("toPseudoLocaleText expands long text and wraps RTL markers", () => {
    expect(toPseudoLocaleText("Save", "en-XA")).toBe("[Sååvéé]")
    expect(toPseudoLocaleText("Save", "ar-XB")).toBe("\u202ESave\u202C")
  })

  test("crawlStatechart visits reachable actions and flags missing DOM actions", async () => {
    const clicked: string[] = []
    const page: BrowserPageLike = {
      evaluate: async <T>() => {
        return { viewportWidth: 1280, scrollWidth: 1280, clientWidth: 1280, controls: [] } as T
      },
      click: async (selector) => {
        clicked.push(selector)
      },
    }
    const chart: Statechart = {
      id: "demo",
      initial: "home",
      nodes: [
        { id: "home", kind: "atomic" },
        { id: "done", kind: "atomic", isTerminal: true },
      ],
      transitions: [
        { id: "t1", from: "home", to: "done", event: "SAVE", kind: "normal", actionKey: "save" },
        { id: "t2", from: "home", to: "done", event: "DELETE", kind: "normal", actionKey: "delete" },
      ],
    }

    const report = await crawlStatechart(page, chart, {
      listPresentActions: async () => (clicked.length === 0 ? ["save"] : []),
    })
    expect(report.ok).toBe(false)
    expect(report.visitedActions).toEqual(["save"])
    expect(report.missingDomActions).toEqual(["delete"])
    expect(report.failures[0]?.reason).toBe("unreachable-dom-action")

    const clean = await auditPageGeometry(page, {
      snapshot: { viewportWidth: 1280, scrollWidth: 1280, clientWidth: 1280, controls: [] },
    })
    expect(clean.ok).toBe(true)
  })
})
