// lemmascript-exempt(test-harness): Unit and planted-bug tests for layout, view, color, motion, and compliance verifiers.
import { describe, expect, test } from "bun:test"
import {
  P20_COPYWRITING_TRUST_BOUNDARY,
  checkDarkPatterns,
} from "../src/check/compliance"
import {
  apcaContrastInterval,
  checkContrast,
  checkCvdNonDependence,
  compositeOverInterval,
  parseColor,
} from "../src/check/color"
import {
  NonlinearConstraintError,
  checkClsZero,
  checkCriticalFieldNonClipping,
  checkFocusNotObscured,
  checkInContextClickjacking,
  checkLayoutGeometry,
  checkRtlMirror,
  checkTroikaContracts,
  checkVisualFocusOrder,
  emitLayoutDafny,
  emitLayoutSmt2,
  evaluateLinearConstraint,
  interval,
  intervalMul,
  lAdd,
  lConst,
  lMul,
  lScale,
  lVar,
  linearConstraint,
  nextDown,
  nextUp,
  validateLinearSpec,
} from "../src/check/layout"
import {
  analyzeMotionFlash,
  checkReducedMotionNeutralized,
  computeCssSpecificity,
} from "../src/check/motion"
import {
  checkNonInterferenceConcrete,
  checkViewSoundness,
  emitNonInterferenceDafny,
  emitNonInterferenceSmt2,
} from "../src/check/view"
import { verifyEngineReceipt } from "../src/receipt"

describe("layout/constraints & interval", () => {
  test("valid QF_LRA spec emits SMT-LIB2 and Dafny and evaluates accurately", () => {
    const c = linearConstraint("fit", lAdd(lVar("X"), lScale(2, lVar("PAD"))), "<=", lVar("W"), "Content fits viewport")
    const prop = linearConstraint("nonneg", lVar("W"), ">=", lConst(320))
    const spec = {
      name: "card_fit",
      logic: "QF_LRA" as const,
      variables: [
        { name: "W", min: 320, max: 2560 },
        { name: "X", min: 0 },
        { name: "PAD", min: 8, max: 24 },
      ],
      constraints: [c],
      property: prop,
    }
    expect(validateLinearSpec(spec)).toHaveLength(0)
    const smt2 = emitLayoutSmt2(spec)
    expect(smt2).toContain("(set-logic QF_LRA)")
    expect(smt2).toContain("(declare-const W Real)")
    expect(smt2).toContain("(assert (not (>= W 320.0)))")
    expect(smt2).toContain("(check-sat)")
    const dafny = emitLayoutDafny(spec)
    expect(dafny).toContain("lemma Layout_card_fit")
    expect(dafny).toContain("requires W >= 320.0")
    expect(dafny).toContain("ensures W >= 320.0")
    expect(evaluateLinearConstraint(c, { X: 100, PAD: 16, W: 320 })).toBe(true)
    expect(evaluateLinearConstraint(c, { X: 300, PAD: 16, W: 320 })).toBe(false)
  })

  test("planted bug: nonlinear W * S multiplication is rejected to stay in QF_LRA", () => {
    expect(() => lMul(lVar("W"), lVar("S"))).toThrow(NonlinearConstraintError)
    const badSpec = {
      name: "bad_zoom",
      logic: "QF_LRA" as const,
      variables: [{ name: "W" }, { name: "S" }],
      constraints: [
        linearConstraint("nl", { kind: "mul", left: lVar("W"), right: lVar("S") }, "<=", lConst(1280)),
      ],
    }
    const diags = validateLinearSpec(badSpec)
    expect(diags.length).toBe(1)
    expect(diags[0]!.ruleId).toBe("screenproof/layout-nonlinear-constraint")
    expect(diags[0]!.message).toContain("QF_LRA")
    expect(() => emitLayoutSmt2(badSpec)).toThrow(NonlinearConstraintError)
    expect(() => emitLayoutDafny(badSpec)).toThrow(NonlinearConstraintError)
  })

  test("outward-rounded IEEE-754 interval operations enclose true product", () => {
    const a = interval(0.1, 0.3)
    const b = interval(0.2, 0.7)
    const prod = intervalMul(a, b)
    expect(prod.lo).toBeLessThan(0.1 * 0.2)
    expect(prod.hi).toBeGreaterThan(0.3 * 0.7)
    expect(nextDown(0)).toBeLessThan(0)
    expect(nextUp(0)).toBeGreaterThan(0)
  })
})

describe("layout/geometry (P2, P12, P17, P18b, P18c, P8b)", () => {
  test("P2 passes clean responsive layout and excludes intentional overlays and scroll containers", () => {
    const res = checkLayoutGeometry({
      name: "app_shell",
      boxes: [
        { id: "header", x: lConst(0), y: lConst(0), width: lVar("W"), height: lConst(64) },
        { id: "main", x: lConst(0), y: lConst(64), width: lVar("W"), height: lConst(600), overflow: "auto" },
        { id: "wide_table", containerId: "main", x: lConst(0), y: lConst(0), width: lConst(900), height: lConst(300) },
        { id: "modal", role: "dialog", x: lConst(20), y: lConst(20), width: lConst(400), height: lConst(300) },
        { id: "tip", role: "tooltip", x: lConst(0), y: lConst(0), width: lConst(120), height: lConst(40) },
        { id: "pop", isPopover: true, x: lConst(0), y: lConst(0), width: lConst(150), height: lConst(80) },
        { id: "menu", role: "menu", x: lConst(0), y: lConst(0), width: lConst(180), height: lConst(200) },
        { id: "ghost", pointerEvents: "none", x: lConst(0), y: lConst(0), width: lVar("W"), height: lConst(64) },
        { id: "decor", ariaHidden: true, x: lConst(0), y: lConst(0), width: lVar("W"), height: lConst(64) },
      ],
    })
    expect(res.ok).toBe(true)
    expect(res.diagnostics).toHaveLength(0)
    expect(res.receipt).toBeDefined()
    expect(verifyEngineReceipt(res.receipt, "screenproof/layout-geometry", ["interval"]).ok).toBe(true)
  })

  test("P2 detects sibling overlap and viewport overflow", () => {
    const res = checkLayoutGeometry({
      name: "broken_row",
      boxes: [
        { id: "left", x: lConst(0), y: lConst(0), width: lConst(200), height: lConst(50) },
        { id: "right", x: lConst(180), y: lConst(0), width: lConst(200), height: lConst(50) },
      ],
      viewport: { minWidth: 320, maxWidth: 640 },
    })
    expect(res.ok).toBe(false)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/layout-overlap")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/layout-overflow")).toBe(true)
  })

  test("P12 Troika contracts catch parent/child guarantee mismatch and 400% zoom reflow failure", () => {
    const ok = checkTroikaContracts([
      { id: "page", relyMinWidth: 320, guaranteeMaxWidth: 320 },
      { id: "card", parentId: "page", relyMinWidth: 320, guaranteeMaxWidth: 320 },
    ])
    expect(ok.ok).toBe(true)

    const bad = checkTroikaContracts(
      [
        { id: "page", relyMinWidth: 320, guaranteeMaxWidth: 320 },
        { id: "fixed_widget", parentId: "page", relyMinWidth: 480, guaranteeMaxWidth: 600, supportsReflow320: false },
      ],
      { minWidth: 320, maxWidth: 2560, zoomFactor: 4 }
    )
    expect(bad.ok).toBe(false)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/wcag-reflow")).toBe(true)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/troika-guarantee-violation")).toBe(true)
  })

  test("P18b + P8b critical-field non-clipping respects default 0 and opt-in 0.4 text expansion", () => {
    const fields = [{ id: "invoice_total", kind: "money" as const, minContentWidth: 100, containerWidth: lConst(120) }]
    expect(checkCriticalFieldNonClipping(fields).ok).toBe(true)
    const expanded = checkCriticalFieldNonClipping(fields, { minWidth: 320, maxWidth: 1280 }, { textExpansionFactor: 0.4 })
    expect(expanded.ok).toBe(false)
    expect(expanded.diagnostics[0]!.ruleId).toBe("screenproof/critical-field-clipped")
  })

  test("P18c RTL mirror check and P17 CLS=0 aspect-ratio preservation", () => {
    expect(checkRtlMirror([{ id: "nav", ltr: { x: 20, width: 100 }, rtl: { x: 280, width: 100 } }], 400).ok).toBe(true)
    expect(checkRtlMirror([{ id: "nav", ltr: { x: 20, width: 100 }, rtl: { x: 20, width: 100 } }], 400).ok).toBe(false)

    expect(
      checkClsZero([{ id: "hero", before: { x: 0, y: 0, width: 800, height: 400 }, after: { x: 0, y: 0, width: 800, height: 400 }, isMedia: true }]).ok
    ).toBe(true)
    const badCls = checkClsZero([{ id: "hero", before: { x: 0, y: 0, width: 800, height: 400 }, after: { x: 0, y: 24, width: 800, height: 600 }, isMedia: true }])
    expect(badCls.ok).toBe(false)
    expect(badCls.diagnostics.some((d) => d.ruleId === "screenproof/cls-shift")).toBe(true)
    expect(badCls.diagnostics.some((d) => d.ruleId === "screenproof/cls-aspect-ratio")).toBe(true)
  })
})

describe("layout/stacking (P13a, P13b, P15)", () => {
  test("planted bug: sticky header blocking focus violates P13a", () => {
    const bad = checkFocusNotObscured({
      viewportHeight: 600,
      scrollPaddingTop: 16,
      scrollPaddingBottom: 0,
      fixedTopHeight: 72,
      fixedBottomHeight: 0,
      targets: [{ id: "email_input", x: 20, y: 40, width: 200, height: 44 }],
      floatingOverlays: [{ id: "chat_fab", x: 180, y: 50, width: 60, height: 60, zIndex: 50 }],
    })
    expect(bad.ok).toBe(false)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/focus-obscured-top")).toBe(true)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/focus-obscured-overlay")).toBe(true)

    const good = checkFocusNotObscured({
      viewportHeight: 600,
      scrollPaddingTop: 72,
      scrollPaddingBottom: 48,
      fixedTopHeight: 72,
      fixedBottomHeight: 48,
      targets: [{ id: "email_input", x: 20, y: 120, width: 200, height: 44 }],
      floatingOverlays: [{ id: "chat_fab", x: 500, y: 500, width: 60, height: 60, zIndex: 50 }],
    })
    expect(good.ok).toBe(true)
  })

  test("P13b checks overlays, static QF_LRA opacity, interval-proved animated opacity, and frame-ancestors", () => {
    const bad = checkInContextClickjacking({
      frameAncestorsCsp: "*",
      actions: [
        { id: "delete_account", x: 100, y: 100, width: 120, height: 40, zIndex: 1, ancestorOpacities: [0.5, interval(0.4, 0.9)], minVisibleOpacity: 0.9 },
      ],
      overlays: [{ id: "invisible_trap", x: 100, y: 100, width: 120, height: 40, zIndex: 10, opacity: 0.01 }],
    })
    expect(bad.ok).toBe(false)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/clickjacking-frame-ancestors")).toBe(true)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/clickjacking-overlay")).toBe(true)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/clickjacking-opacity" && d.proofLevel === "interval-proved")).toBe(true)
    expect(bad.effectiveOpacities["delete_account"]!.lo).toBeLessThan(0.2)

    const good = checkInContextClickjacking({
      frameAncestorsCsp: "'none'",
      actions: [{ id: "pay", x: 100, y: 100, width: 120, height: 40, zIndex: 1, ancestorOpacities: [1, 1] }],
      overlays: [],
    })
    expect(good.ok).toBe(true)
    expect(good.smt2).toContain("(set-logic QF_LRA)")
  })

  test("P15 flags CSS order and flex-direction: row-reverse unless reading-flow is enabled", () => {
    const bad = checkVisualFocusOrder(
      [
        { id: "a", domIndex: 0, visualRow: 0, visualCol: 1, cssOrder: 2 },
        { id: "b", domIndex: 1, visualRow: 0, visualCol: 0, cssOrder: 1 },
      ],
      { containerFlexDirection: "row-reverse" }
    )
    expect(bad.ok).toBe(false)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/visual-order-reverse")).toBe(true)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/visual-order-css-order")).toBe(true)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/visual-focus-mismatch")).toBe(true)

    const okWithReadingFlow = checkVisualFocusOrder(
      [
        { id: "a", domIndex: 0, visualRow: 0, visualCol: 1, cssOrder: 2 },
        { id: "b", domIndex: 1, visualRow: 0, visualCol: 0, cssOrder: 1 },
      ],
      { readingFlow: "flex-visual", containerFlexDirection: "row-reverse" }
    )
    expect(okWithReadingFlow.ok).toBe(true)
  })
})

describe("view (P3 soundness & 2-safety non-interference)", () => {
  test("planted bug: nested <button> across composed ViewIR (<Card><DeleteButton /></Card>)", () => {
    const res = checkViewSoundness({
      screen: "projects",
      guards: { loaded: { deleteProject: false } },
      states: [
        {
          name: "loaded",
          kind: "data",
          root: {
            componentName: "Card",
            tag: "button",
            id: "card-1",
            ariaControls: "missing-drawer",
            children: [
              { componentName: "DeleteButton", tag: "button", id: "card-1", actionId: "deleteProject", text: "Delete" },
            ],
          },
        },
        { name: "empty", kind: "empty", root: { tag: "div", text: "No items" } },
        { name: "forbidden", kind: "refused", root: { tag: "div", text: "No items" } },
      ],
    })
    expect(res.ok).toBe(false)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/view-nested-interactive" && d.message.includes("Card") && d.message.includes("DeleteButton"))).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/view-duplicate-id")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/view-dangling-idref")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/view-action-guard-mismatch")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/view-refused-equals-empty")).toBe(true)
  })

  test("2-safety non-interference self-composition emitter and leak check", () => {
    const spec = {
      name: "tenant_summary",
      fields: [
        { name: "publicCount", sort: "Int" as const, label: "public" as const },
        { name: "secretBalance", sort: "Int" as const, label: "secret" as const },
      ],
      publicOutputs: [
        {
          name: "badge",
          sort: "Int" as const,
          smtExpr: "(ite (> secretBalance 0) publicCount 0)",
          eval: (s: Readonly<Record<string, number | boolean>>) => ((s.secretBalance as number) > 0 ? (s.publicCount as number) : 0),
        },
      ],
    }
    const smt2 = emitNonInterferenceSmt2(spec)
    expect(smt2).toContain("(assert (= publicCount_1 publicCount_2))")
    expect(smt2).toContain("(assert (not (= out_badge_1 out_badge_2)))")
    expect(emitNonInterferenceDafny(spec)).toContain("lemma NonInterference_tenant_summary")

    const leaked = checkNonInterferenceConcrete(spec, [
      [
        { publicCount: 3, secretBalance: 0 },
        { publicCount: 3, secretBalance: 100 },
      ],
    ])
    expect(leaked.ok).toBe(false)
    expect(leaked.diagnostics[0]!.ruleId).toBe("screenproof/view-non-interference-leak")
  })
})

describe("color (P14 WCAG 2.x, APCA, Machado CVD)", () => {
  test("WCAG 2.1/2.2 contrast ratio with interval-proved receipt, alpha compositing, and inconclusive unknown backdrop", () => {
    const pass = checkContrast({ id: "body_text", foreground: "#111111", background: "#ffffff", includeApca: true })
    expect(pass.status).toBe("proved")
    expect(pass.ratio.lo).toBeGreaterThan(18)
    expect(pass.apcaLc).toBeDefined()
    expect(verifyEngineReceipt(pass.receipt, "screenproof/color-contrast", ["interval"]).ok).toBe(true)

    const fail = checkContrast({ id: "low_contrast", foreground: "#999999", background: "#aaaaaa" })
    expect(fail.status).toBe("failed")
    expect(fail.diagnostics[0]!.severity).toBe("error")

    const unknown = checkContrast({ id: "dynamic", foreground: "currentColor", background: "#ffffff" })
    expect(unknown.status).toBe("inconclusive")
    expect(unknown.diagnostics[0]!.severity).toBe("inconclusive")

    const fgAlpha = parseColor("rgba(0, 0, 0, 0.5)")
    const bgWhite = parseColor("#ffffff")
    expect(fgAlpha.ok && bgWhite.ok).toBe(true)
    if (fgAlpha.ok && bgWhite.ok) {
      const blended = compositeOverInterval(fgAlpha.value, bgWhite.value)
      expect(blended.r.lo).toBeGreaterThan(0.49)
      expect(blended.r.hi).toBeLessThan(0.51)
      const apca = apcaContrastInterval(blended, bgWhite.value)
      expect(apca.lo).toBeGreaterThan(40)
    }
  })

  test("planted bug: CVD indistinguishable error/success fails without non-color indicator", () => {
    const bad = checkCvdNonDependence([{ id: "status_badge", colorA: "#cc3311", colorB: "#449922" }])
    expect(bad.ok).toBe(false)
    expect(bad.diagnostics.some((d) => d.ruleId === "screenproof/cvd-non-dependence" && (d.location.includes("protanopia") || d.location.includes("deuteranopia")))).toBe(true)

    const good = checkCvdNonDependence([{ id: "status_badge", colorA: "#cc3311", colorB: "#449922", hasNonColorIndicator: true }])
    expect(good.ok).toBe(true)
  })
})

describe("motion (P18a 1s sliding window <= 3Hz, reduced-motion, animationend liveness)", () => {
  test("planted bug: multi-flash single cycle (0%,15%,30%,45%,60%,75%,100%) exceeds 3Hz", () => {
    const res = analyzeMotionFlash({
      name: "strobe_banner",
      durationMs: 1000,
      iterationCount: 1,
      keyframes: [
        { offset: 0, luminance: 0.0 },
        { offset: 15, luminance: 0.9 },
        { offset: 30, luminance: 0.0 },
        { offset: 45, luminance: 0.9 },
        { offset: 60, luminance: 0.0 },
        { offset: 75, luminance: 0.9 },
        { offset: 100, luminance: 0.0 },
      ],
    })
    expect(res.ok).toBe(false)
    expect(res.maxGeneralFlashesPerSec).toBeGreaterThan(3)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/motion-flash-hz")).toBe(true)
  })

  test("specificity-resolved prefers-reduced-motion and animationend liveness", () => {
    expect(computeCssSpecificity("#hero .cta:hover")).toEqual([1, 2, 0])
    const losingOverride = checkReducedMotionNeutralized([
      { selector: "#app .alert", inReducedMotionMedia: false, animation: "pulse 0.5s infinite" },
      { selector: ".alert", inReducedMotionMedia: true, animation: "none" },
    ])
    expect(losingOverride.neutralized).toBe(false)

    const winningOverride = checkReducedMotionNeutralized([
      { selector: "#app .alert", inReducedMotionMedia: false, animation: "pulse 0.5s infinite" },
      { selector: "#app .alert", inReducedMotionMedia: true, animation: "none" },
    ])
    expect(winningOverride.neutralized).toBe(true)

    const hang = analyzeMotionFlash({
      name: "spinner_wait",
      durationMs: 500,
      iterationCount: "infinite",
      keyframes: [
        { offset: 0, luminance: 0.5 },
        { offset: 100, luminance: 0.55 },
      ],
      awaitsAnimationEnd: true,
    })
    expect(hang.ok).toBe(false)
    expect(hang.diagnostics.some((d) => d.ruleId === "screenproof/motion-animationend-liveness")).toBe(true)
  })
})

describe("compliance (P20 anti-dark-pattern)", () => {
  test("planted bugs: asymmetric consent banner, prechecked toggle, pre-consent request, drip-pricing escalation", () => {
    const res = checkDarkPatterns({
      consentFsm: {
        name: "cookie_banner",
        initial: "banner",
        positiveGoal: "accepted",
        negativeGoal: "rejected",
        positiveLabel: "Accept",
        negativeLabel: "Reject",
        transitions: [
          { from: "banner", to: "accepted", action: "accept_all" },
          { from: "banner", to: "manage", action: "manage_preferences" },
          { from: "manage", to: "rejected", action: "reject_all" },
        ],
      },
      prominencePair: {
        name: "cookie_cta",
        positive: { width: 160, height: 48, fontSizePx: 16, contrastRatio: 7.0 },
        negative: { width: 80, height: 24, fontSizePx: 11, contrastRatio: 2.5 },
      },
      preConsentRequests: ["https://analytics.example/track"],
      toggles: [{ id: "ads", category: "marketing", initialChecked: true }],
      pricing: {
        name: "checkout",
        displayedTotalCents: 4900,
        chargeTotalCents: 6400,
        lineItems: [
          { label: "Ticket", amountCents: 4900, disclosedUpfront: true },
          { label: "Service Fee", amountCents: 1500, disclosedUpfront: false },
        ],
      },
    })
    expect(res.ok).toBe(false)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/compliance-fsm-asymmetry")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/compliance-prominence-area")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/compliance-pre-consent-request")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/compliance-prechecked-toggle")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/compliance-drip-pricing")).toBe(true)
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/compliance-hidden-fee")).toBe(true)
    expect(res.prominenceSmt2).toContain("(set-logic QF_LRA)")
    expect(res.trustBoundary).toContain(P20_COPYWRITING_TRUST_BOUNDARY)
    expect(P20_COPYWRITING_TRUST_BOUNDARY.surface.toLowerCase()).toContain("copywriting")
  })

  test("symmetric consent and exact pricing pass cleanly", () => {
    const res = checkDarkPatterns({
      consentFsm: {
        name: "cookie_banner",
        initial: "banner",
        positiveGoal: "accepted",
        negativeGoal: "rejected",
        positiveLabel: "Accept",
        negativeLabel: "Reject",
        transitions: [
          { from: "banner", to: "accepted", action: "accept" },
          { from: "banner", to: "rejected", action: "reject" },
        ],
      },
      prominencePair: {
        name: "cookie_cta",
        positive: { width: 140, height: 44, fontSizePx: 15, contrastRatio: 7.0 },
        negative: { width: 140, height: 44, fontSizePx: 15, contrastRatio: 7.0 },
      },
      toggles: [{ id: "session", category: "essential", initialChecked: true }, { id: "ads", category: "marketing", initialChecked: false }],
      pricing: {
        name: "checkout",
        displayedTotalCents: 6400,
        chargeTotalCents: 6400,
        lineItems: [
          { label: "Ticket", amountCents: 4900, disclosedUpfront: true },
          { label: "Tax", amountCents: 1500, disclosedUpfront: true },
        ],
      },
    })
    expect(res.ok).toBe(true)
    expect(res.diagnostics).toHaveLength(0)
  })
})
