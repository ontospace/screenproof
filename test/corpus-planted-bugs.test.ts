// Planted-bug regression corpus (P1-P18a).
import { describe, expect, test } from "bun:test"
import { checkCurrencyOperation, checkCurrencyValue } from "../src/check/algebra"
import { verifyAriaLiveTrace } from "../src/check/aria-live"
import { checkCvdNonDependence } from "../src/check/color"
import { verifyFocusGraph } from "../src/check/focus"
import { verifyI18nCatalogs } from "../src/check/i18n"
import {
  NonlinearConstraintError,
  checkClsZero,
  checkFocusNotObscured,
  checkInContextClickjacking,
  checkLayoutGeometry,
  checkVisualFocusOrder,
  interval,
  lConst,
  lMul,
  lVar,
  linearConstraint,
  validateLinearSpec,
} from "../src/check/layout"
import { analyzeMotionFlash } from "../src/check/motion"
import { checkWeakBisimulation } from "../src/check/plasticity"
import { verifySessionProtocol } from "../src/check/protocol"
import type { SessionRole } from "../src/check/protocol"
import { verifyRouteTable } from "../src/check/routing"
import { verifyTemporalProperties } from "../src/check/statechart"
import type { Statechart } from "../src/check/statechart"
import { verifyTimedAutomaton } from "../src/check/timing"
import { checkViewSoundness } from "../src/check/view"

describe("Planted-bug regression corpus (P1-P32)", () => {
  test("P1: AF fails on reachable ¬q sink state", () => {
    const chart: Statechart = {
      id: "p1-sink",
      initial: "start",
      nodes: [
        { id: "start", kind: "atomic", tags: ["p"] },
        { id: "done", kind: "atomic", tags: ["q"], isTerminal: true },
        { id: "stuck", kind: "atomic", tags: ["p"], isTerminal: true },
      ],
      transitions: [
        { id: "t1", from: "start", to: "done", event: "OK", kind: "normal" },
        { id: "t2", from: "start", to: "stuck", event: "FAIL", kind: "normal" },
      ],
    }
    const report = verifyTemporalProperties(chart, [{ kind: "af", id: "reach-q", tag: "q" }])
    expect(report.ok).toBe(false)
    expect(report.findings[0]?.reason).toBe("sink")
  })

  test("P2: sibling overlap and nonlinear QF_LRA constraint rejection", () => {
    const overlap = checkLayoutGeometry({
      name: "p2-overlap",
      boxes: [
        { id: "left", x: lConst(0), y: lConst(0), width: lConst(220), height: lConst(48) },
        { id: "right", x: lConst(180), y: lConst(0), width: lConst(220), height: lConst(48) },
      ],
      viewport: { minWidth: 320, maxWidth: 640 },
    })
    expect(overlap.ok).toBe(false)
    expect(overlap.diagnostics.some((d) => d.ruleId === "screenproof/layout-overlap")).toBe(true)

    expect(() => lMul(lVar("W"), lVar("S"))).toThrow(NonlinearConstraintError)
    const nlDiags = validateLinearSpec({
      name: "p2-nl",
      logic: "QF_LRA",
      variables: [{ name: "W" }, { name: "S" }],
      constraints: [linearConstraint("nl", { kind: "mul", left: lVar("W"), right: lVar("S") }, "<=", lConst(1000))],
    })
    expect(nlDiags[0]?.ruleId).toBe("screenproof/layout-nonlinear-constraint")
  })

  test("P3: nested <button> across composed ViewIR", () => {
    const res = checkViewSoundness({
      screen: "p3-projects",
      states: [
        {
          name: "loaded",
          kind: "data",
          root: {
            componentName: "Card",
            tag: "button",
            children: [{ componentName: "DeleteButton", tag: "button", text: "Delete" }],
          },
        },
      ],
    })
    expect(res.ok).toBe(false)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/view-nested-interactive")).toBe(true)
  })

  test("P4 & P16a: modal focus trap and Focus-Cliff on unmount", () => {
    const res = verifyFocusGraph({
      initialFocusId: "open-btn",
      nodes: [
        { id: "open-btn", kind: "control" },
        { id: "dialog", kind: "dialog" },
        { id: "ok-btn", kind: "control", parent: "dialog" },
        { id: "cancel-btn", kind: "control", parent: "dialog" },
        { id: "row-1", kind: "control" },
        { id: "row-1-del", kind: "control", parent: "row-1" },
        { id: "body", kind: "body" },
      ],
      edges: [
        { from: "open-btn", to: "ok-btn", kind: "open" },
        { from: "ok-btn", to: "cancel-btn", kind: "tab" },
        { from: "cancel-btn", to: "ok-btn", kind: "tab" },
        { from: "open-btn", to: "row-1-del", kind: "tab" },
      ],
      unmounts: [{ id: "delete-row-1", unmountedNodeId: "row-1", currentlyFocusedId: "row-1-del", fallbackFocusId: "body" }],
    })
    expect(res.ok).toBe(false)
    expect(res.trapSccs.length).toBe(1)
    expect(res.focusCliffs).toEqual(["delete-row-1"])
  })

  test("P5: safe-integer currency guard rejects fractional float and overflow", () => {
    expect(checkCurrencyValue(1999).ok).toBe(true)
    expect(checkCurrencyValue(19.99).ok).toBe(false)
    expect(checkCurrencyOperation(Number.MAX_SAFE_INTEGER, "add", 1).ok).toBe(false)
  })

  test("P6: session-type deadlock", () => {
    const client: SessionRole = {
      name: "client",
      initial: "wait",
      states: ["wait", "done"],
      terminalStates: ["done"],
      steps: [{ from: "wait", to: "done", direction: "recv", message: "PING" }],
    }
    const server: SessionRole = {
      name: "server",
      initial: "wait",
      states: ["wait", "done"],
      terminalStates: ["done"],
      steps: [{ from: "wait", to: "done", direction: "recv", message: "PONG" }],
    }
    expect(verifySessionProtocol(client, server).findings.some((f) => f.code === "deadlock")).toBe(true)
  })

  test("P7: shadowed route detection", () => {
    const rep = verifyRouteTable({
      routes: [
        { id: "catchAll", pattern: "/*" },
        { id: "user", pattern: "/users/:id" },
      ],
    })
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.code === "route-shadowed" && f.routeId === "user")).toBe(true)
  })

  test("P8a: missing CLDR plural category", () => {
    const rep = verifyI18nCatalogs({
      sourceLocale: "en",
      catalogs: {
        en: { items: { one: "{count} item", other: "{count} items" } },
        ar: { items: { one: "{count}", other: "{count}" } },
      },
    })
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.code === "missing-plural-category" && f.locale === "ar")).toBe(true)
  })

  test("P9: DBM maxZones cap returns inconclusive", () => {
    const rep = verifyTimedAutomaton(
      {
        id: "p9-debounce",
        clocks: ["t"],
        initial: "idle",
        locations: [{ id: "idle" }, { id: "waiting", invariants: [{ clock: "t", op: "<=", value: 50 }] }, { id: "fired", tags: ["fired"], isTerminal: true }],
        transitions: [
          { id: "e1", from: "idle", to: "waiting", event: "TYPE", resets: ["t"] },
          { id: "e2", from: "waiting", to: "fired", event: "TIMEOUT", guards: [{ clock: "t", op: ">=", value: 50 }] },
        ],
      },
      [{ kind: "af", id: "reach", targetTag: "fired" }],
      { maxZones: 1 }
    )
    expect(rep.ok).toBe(false)
    expect(rep.inconclusive).toBe(true)
    expect(rep.findings.some((f) => f.code === "zone-cap-exceeded")).toBe(true)
  })

  test("P10: plasticity weak bisimulation flags missing action on compact surface", () => {
    const web = { id: "web", initial: "w0", states: ["w0", "w1"], transitions: [{ from: "w0", to: "w1", label: "submit" }] }
    const mobile = { id: "mobile", initial: "m0", states: ["m0", "m1"], transitions: [{ from: "m0", to: "m1", label: "cancel" }] }
    const rep = checkWeakBisimulation(web, mobile)
    expect(rep.equivalent).toBe(false)
    expect(rep.missingInB).toContain("submit")
  })

  test("P13a & P13b: sticky-header occlusion and in-context clickjacking", () => {
    const occ = checkFocusNotObscured({
      viewportHeight: 600,
      scrollPaddingTop: 8,
      scrollPaddingBottom: 0,
      fixedTopHeight: 72,
      fixedBottomHeight: 0,
      targets: [{ id: "email", x: 20, y: 40, width: 200, height: 44 }],
      floatingOverlays: [{ id: "fab", x: 180, y: 50, width: 60, height: 60, zIndex: 50 }],
    })
    expect(occ.ok).toBe(false)
    expect(occ.diagnostics.some((d) => d.ruleId === "screenproof/focus-obscured-top")).toBe(true)

    const jack = checkInContextClickjacking({
      frameAncestorsCsp: "*",
      actions: [{ id: "delete", x: 100, y: 100, width: 120, height: 40, zIndex: 1, ancestorOpacities: [0.5, interval(0.4, 0.9)], minVisibleOpacity: 0.9 }],
      overlays: [{ id: "trap", x: 100, y: 100, width: 120, height: 40, zIndex: 10, opacity: 0.01 }],
    })
    expect(jack.ok).toBe(false)
    expect(jack.diagnostics.some((d) => d.ruleId === "screenproof/clickjacking-overlay")).toBe(true)
    expect(jack.diagnostics.some((d) => d.ruleId === "screenproof/clickjacking-frame-ancestors")).toBe(true)
  })

  test("P14 & P15: CVD collision and CSS order mismatch", () => {
    const cvd = checkCvdNonDependence([{ id: "badge", colorA: "#cc3311", colorB: "#449922" }])
    expect(cvd.ok).toBe(false)
    expect(cvd.diagnostics.some((d) => d.ruleId === "screenproof/cvd-non-dependence")).toBe(true)

    const order = checkVisualFocusOrder(
      [
        { id: "a", domIndex: 0, visualRow: 0, visualCol: 1, cssOrder: 2 },
        { id: "b", domIndex: 1, visualRow: 0, visualCol: 0, cssOrder: 1 },
      ],
      { containerFlexDirection: "row-reverse" }
    )
    expect(order.ok).toBe(false)
    expect(order.diagnostics.some((d) => d.ruleId === "screenproof/visual-order-css-order")).toBe(true)
  })

  test("P16b, P17 & P18a: aria-live storm, CLS shift, and 3Hz multi-flash", () => {
    const live = verifyAriaLiveTrace(
      [
        { kind: "mount", regionId: "alerts", politeness: "assertive", timeMs: 0 },
        { kind: "announce", regionId: "alerts", message: "A", timeMs: 0 },
        { kind: "announce", regionId: "alerts", message: "B", timeMs: 100 },
        { kind: "announce", regionId: "alerts", message: "C", timeMs: 200 },
        { kind: "announce", regionId: "alerts", message: "D", timeMs: 300 },
      ],
      { maxAnnouncementsPerWindow: 3, maxAssertivePerWindow: 2, windowMs: 1000, minPreMountLeadMs: 16 }
    )
    expect(live.ok).toBe(false)
    expect(live.findings.some((f) => f.code === "rate-limit-storm")).toBe(true)

    const cls = checkClsZero([{ id: "hero", before: { x: 0, y: 0, width: 800, height: 400 }, after: { x: 0, y: 32, width: 800, height: 560 }, isMedia: true }])
    expect(cls.ok).toBe(false)
    expect(cls.diagnostics.some((d) => d.ruleId === "screenproof/cls-shift")).toBe(true)

    const flash = analyzeMotionFlash({
      name: "strobe",
      durationMs: 1000,
      iterationCount: 1,
      keyframes: [
        { offset: 0, luminance: 0.0 },
        { offset: 12, luminance: 0.9 },
        { offset: 25, luminance: 0.0 },
        { offset: 37, luminance: 0.9 },
        { offset: 50, luminance: 0.0 },
        { offset: 62, luminance: 0.9 },
        { offset: 75, luminance: 0.0 },
        { offset: 87, luminance: 0.9 },
        { offset: 100, luminance: 0.0 },
      ],
    })
    expect(flash.ok).toBe(false)
    expect(flash.maxGeneralFlashesPerSec).toBeGreaterThan(3)
  })
})
