import { describe, expect, test } from "bun:test"
import {
  checkClsZero,
  checkCriticalFieldNonClipping,
  checkFocusNotObscured,
  checkInContextClickjacking,
  checkLayoutGeometry,
  checkRtlMirror,
  checkTroikaContracts,
  checkVisualFocusOrder,
  evaluateLinearConstraint,
  interval,
  intervalPowNonNeg,
  intervalSqrt,
  lAdd,
  lConst,
  lScale,
  lSub,
  lVar,
  linearConstraint,
  replayLinearWitness,
  type LayoutBox,
  type LinearExpr,
  type LinearSpec,
} from "../src/check/layout"
import { computeDigest, verifyEngineReceipt } from "../src/receipt"
import { solveLinearSpec } from "../src/verify/linear"

const viewport = { minWidth: 320, maxWidth: 700 }

const box = (id: string, x: number | LinearExpr, y: number, width: number | LinearExpr, height: number): LayoutBox => ({
  id,
  x: typeof x === "number" ? lConst(x) : x,
  y: lConst(y),
  width: typeof width === "number" ? lConst(width) : width,
  height: lConst(height),
})

describe("Continuous layout feasibility", () => {
  test("finds a subpixel interior overlap and replays the exact witness", () => {
    const center = 421.234567
    const x = lAdd(lConst(100), lScale(0.1, lSub(lVar("W"), lConst(center))))
    const a = box("static", 100, 10, 0.00000001, 30)
    const b = box("moving", x, 10, 0.00000001, 30)
    const result = checkLayoutGeometry({ name: "interior", boxes: [a, b], viewport })
    expect(result.status).toBe("refuted")
    expect(result.receipt).toBeUndefined()
    const witness = result.witnesses.find(({ id }) => id === "static_disjoint_moving")?.assignment
    expect(witness).toEqual({ W: String(center) })
    expect(result.diagnostics.find((finding) => finding.ruleId === "screenproof/layout-overlap")).toMatchObject({
      severity: "error",
      proofLevel: "interval-proved",
      location: "interior:static<>moving",
      counterexample: `W=${center}`,
    })
    expect(replayLinearWitness(result.spec, witness!)).toEqual({ feasible: true, violated: ["static_disjoint_moving"] })
    const w = Number(witness?.W)
    const bx = 100 + 0.1 * (w - center)
    expect(bx).toBeLessThan(100 + 0.00000001)
    expect(bx + 0.00000001).toBeGreaterThan(100)

    const touching = checkLayoutGeometry({ name: "touching", boxes: [a, { ...b, id: "translated", y: lConst(40) }], viewport })
    expect(touching.status).toBe("proved")
    expect(touching.checkedCount).toBe(touching.obligationCount)
    expect(touching.smt2).toContain("(or ")
    expect(touching.smt2).toContain("0.00000001")
    expect(verifyEngineReceipt(touching.receipt, "screenproof/layout-geometry", ["interval"]).ok).toBe(true)
  })

  test("uses simultaneous width, height and declared parameter constraints", () => {
    const declaredViewport = { ...viewport, minHeight: 120, maxHeight: 500 }
    const bounded = {
      name: "coupled",
      viewport: declaredViewport,
      variables: [{ name: "pad", min: 0, max: 30 }],
      boxes: [{ ...box("panel", lVar("pad"), 0, lVar("H"), 120) }],
    }
    const clipping = checkLayoutGeometry(bounded)
    expect(clipping.status).toBe("refuted")
    const witness = clipping.witnesses.find(({ id }) => id === "panel_no_overflow_r")?.assignment
    expect(replayLinearWitness(clipping.spec, witness!)).toEqual({ feasible: true, violated: ["panel_no_overflow_r"] })

    const relation = linearConstraint("parent fit", lAdd(lVar("pad"), lVar("H")), "<=", lVar("W"))
    const safe = checkLayoutGeometry({ ...bounded, extraConstraints: [relation] })
    expect(safe.status).toBe("proved")
    expect(safe).toMatchObject({ checkedCount: 6, obligationCount: 6 })
    expect(safe.assumptionWitness).toBeDefined()
    expect(replayLinearWitness(safe.spec, safe.assumptionWitness!)).toEqual({ feasible: true, violated: [] })
    expect(safe.assumptionsSmt2).toContain("(assert (<= (+ sp_layout_2 H) W))")
    expect(safe.smt2).toContain("(assert (not (and ")
    expect(safe.dafny).toContain("requires sp_layout_2 + H <= W")
    expect(safe.receipt?.queryDigest).not.toBe(computeDigest("screenproof/layout-geometry:coupled:6"))
    const shifted = checkLayoutGeometry({ ...bounded, boxes: [{ ...bounded.boxes[0]!, id: "taller", height: lConst(121) }], extraConstraints: [relation] })
    expect(shifted.diagnostics.find(({ ruleId }) => ruleId === "screenproof/layout-overflow")?.message).toContain("bottom")
  })

  test("an inconsistent domain or an undeclared canceled variable does not prove a valid sibling", () => {
    const boxes = [box("safe", 0, 0, 100, 10)]
    const impossible = checkLayoutGeometry({
      name: "impossible",
      boxes,
      viewport,
      extraConstraints: [linearConstraint("strict upper", lVar("W"), "<", lConst(400)), linearConstraint("closed lower", lVar("W"), ">=", lConst(400))],
    })
    expect(impossible).toMatchObject({ status: "inconclusive", ok: false, checkedCount: 0 })
    expect(impossible.diagnostics[0]?.message).toContain("No feasible assignment")
    expect(impossible.receipt).toBeUndefined()
    const missing = checkLayoutGeometry({
      name: "missing",
      boxes: [...boxes, box("opaque", lSub(lVar("missing"), lVar("missing")), 10, 20, 20)],
      viewport,
    })
    expect(missing.status).toBe("inconclusive")
    expect(missing.diagnostics[0]).toMatchObject({ severity: "inconclusive", proofLevel: "unverified" })
    expect(missing.diagnostics[0]?.message).toContain("Undeclared variable 'missing'")
    expect(missing.receipt).toBeUndefined()
    const nonlinear = checkLayoutGeometry({
      name: "nonlinear",
      viewport,
      boxes: [box("invalid", 0, 0, { kind: "mul", left: lVar("W"), right: lVar("W") }, 10)],
    })
    expect(nonlinear.diagnostics[0]).toMatchObject({ ruleId: "screenproof/layout-nonlinear-constraint", proofLevel: "unverified" })
  })

  test("negative dimensions remain violations while empty rectangles do not overlap", () => {
    const negative = checkLayoutGeometry({
      name: "negative",
      viewport,
      boxes: [box("size", 0, 0, lSub(lVar("W"), lConst(400)), 20)],
    })
    expect(negative.status).toBe("refuted")
    const finding = negative.diagnostics.find(({ ruleId }) => ruleId === "screenproof/layout-negative-dimension")
    expect(finding).toMatchObject({ location: "negative:size", proofLevel: "interval-proved" })
    expect(replayLinearWitness(negative.spec, negative.witnesses[0]!.assignment).violated).toContain("size_nonneg_w")
    const zero = checkLayoutGeometry({ name: "zero", viewport, boxes: [box("area", 0, 0, 10, 10), box("line", 2, 2, 0, 7)] })
    expect(zero.status).toBe("proved")
    const duplicate = checkLayoutGeometry({ name: "duplicate", viewport, boxes: [box("same", 0, 0, 10, 10), box("same", 2, 2, 5, 7)] })
    expect(duplicate.diagnostics.some(({ severity, message }) => severity === "inconclusive" && message.includes("duplicate"))).toBe(true)
    expect(duplicate.receipt).toBeUndefined()
  })

  test("lowering and evaluation preserve exact decimal cancellation", () => {
    const drift = lSub(lAdd(lConst(0.1), lConst(0.2)), lConst(0.3))
    expect(evaluateLinearConstraint(linearConstraint("exact", drift, "=", lConst(0)), {})).toBe(true)
    const x = lSub(lAdd(lConst(10 ** 16), lVar("W")), lConst(10 ** 16))
    const proof = checkLayoutGeometry({ name: "cancellation", viewport, boxes: [box("edge", x, 0, 0, 0)] })
    expect(proof.status).toBe("proved")
    expect(proof.smt2).not.toContain("10000000000000000")
  })

  test("keeps a completed sibling separate from a projection that reached its numeric budget", () => {
    let tiny: LinearExpr = lVar("W")
    for (let level = 0; level < 20; level += 1) tiny = lScale(1e-300, tiny)
    const proof = checkLayoutGeometry({
      name: "budget",
      viewport,
      boxes: [box("safe", 0, 0, 1, 1), box("large rational", tiny, 1, 1, 1)],
    })
    expect(proof.status).toBe("inconclusive")
    expect(proof.checkedCount).toBeGreaterThan(0)
    expect(proof.checkedCount).toBeLessThan(proof.obligationCount)
    expect(proof.diagnostics.some(({ message }) => message.includes("rational size budget"))).toBe(true)
    expect(proof.receipt).toBeUndefined()
  })

  test("encloses fractional powers without assuming a libm error bound", () => {
    expect(intervalSqrt(interval(4, 9))).toEqual({ lo: 2, hi: 3 })
    const roots = intervalSqrt(interval(2, 2))
    expect(roots.lo ** 2).toBeLessThanOrEqual(2)
    expect(roots.hi ** 2).toBeGreaterThanOrEqual(2)
    const powers = intervalPowNonNeg(interval(4, 9), 1.5)
    expect(powers.lo).toBeLessThanOrEqual(8)
    expect(powers.hi).toBeGreaterThanOrEqual(27)
    expect(intervalPowNonNeg(interval(0, 1), Number.MIN_VALUE)).toEqual({ lo: 0, hi: 1 })
  })
})

describe("Backend witnesses and non-vacuity", () => {
  const a = lVar("a-b")
  const b = lVar("a_b")
  const name = "symbols\n(assert false)"
  const spec: LinearSpec = {
    name,
    logic: "QF_LRA",
    variables: [{ name: "a-b" }, { name: "a_b" }, { name: "ghost", min: 0, max: 0 }, { name: "__proto__" }],
    constraints: [
      linearConstraint("a fixed", lScale(3, a), "=", lConst(1)),
      linearConstraint("b fixed", b, "=", lConst(2)),
      linearConstraint("safe key", lVar("__proto__"), "=", lConst(4)),
    ],
    property: linearConstraint("property", a, "<", b),
  }

  test("runs real SMT and Bayleaf on the same nonvacuous exact constraint model", async () => {
    for (const backend of ["smt", "bayleaf"] as const) {
      const safe = await solveLinearSpec(spec, { backend, timeoutMs: 10_000 })
      expect(safe).toMatchObject({ status: "proved", backendUsed: backend })
      expect(safe.receipt?.engine).toBe(backend)
      expect(safe.assumptionWitness).toEqual({ "a-b": "1/3", a_b: "2", ghost: "0", ["__proto__"]: "4" })
      expect(replayLinearWitness(spec, safe.assumptionWitness!)).toEqual({ feasible: true, violated: [] })
      const bad = { ...spec, property: linearConstraint("fractional", a, ">=", lConst(0.34)) }
      const rejected = await solveLinearSpec(bad, { backend, timeoutMs: 10_000 })
      expect(rejected).toMatchObject({ status: "refuted", backendUsed: backend, violated: ["fractional"] })
      expect(rejected.witness?.["a-b"]).toBe("1/3")
      expect(replayLinearWitness(bad, rejected.witness!)).toEqual({ feasible: true, violated: ["fractional"] })
    }
  }, 35_000)

  test("rejects contradictory assumptions, absent obligations, interruption and unavailable engines", async () => {
    const blocked = { ...spec, constraints: [...spec.constraints, linearConstraint("contradiction", a, "=", lConst(2))] }
    for (const backend of ["smt", "bayleaf"] as const) {
      const result = await solveLinearSpec(blocked, { backend })
      expect(result).toMatchObject({ status: "infeasible", ok: false })
      expect(result.receipt).toBeUndefined()
    }
    expect((await solveLinearSpec({ ...spec, property: undefined })).status).toBe("invalid")
    expect((await solveLinearSpec(spec, { backend: "smt", signal: AbortSignal.abort() })).status).toBe("timeout")
    expect((await solveLinearSpec(spec, { backend: "smt", z3Path: "/screenproof/no-such/z3" })).status).toBe("unavailable")
  })

  test("proves closed numerical obligations without manufacturing a symbolic precondition", async () => {
    const concrete = {
      name: "rect_width",
      logic: "QF_LRA" as const,
      constraints: [],
      variables: [],
      property: linearConstraint("contained", lAdd(lConst(0.1), lConst(0.2)), "<=", lConst(0.3)),
    }
    for (const backend of ["smt", "bayleaf"] as const) {
      const exact = await solveLinearSpec(concrete, { backend, timeoutMs: 10_000 })
      expect(exact).toMatchObject({ status: "proved", backendUsed: backend, assumptionWitness: {} })
      expect(exact.receipt?.engine).toBe(backend)
      expect(exact.query).not.toContain("sp_layout_")
    }
    const overhang = { ...concrete, property: linearConstraint("overhang", lAdd(lConst(0.1), lConst(0.2)), "<", lConst(0.3)) }
    const refuted = await solveLinearSpec(overhang, { backend: "smt", timeoutMs: 10_000 })
    expect(refuted).toMatchObject({ status: "refuted", violated: ["overhang"], witness: {} })
    expect(refuted.receipt?.status).toBe("sat")
  }, 20_000)
})

describe("Concrete and composed layout obligations", () => {
  test("models reflow at zoom and proves the declared rendered width, not a support flag", () => {
    const reflowViewport = { minWidth: 600, maxWidth: 800, zoomFactor: 4 }
    const contract = { id: "responsive", relyMinWidth: 320, relyMaxWidth: 800, guaranteeMaxWidth: 800, supportsReflow320: true }
    const good = checkTroikaContracts([{ ...contract, renderedWidth: lVar("W") }], reflowViewport)
    expect(good.status).toBe("proved")
    expect(good.assumptionsSmt2).toContain("(assert (>= (* 4.0 W) 1280.0))")
    const tooWide = checkTroikaContracts([contract], reflowViewport)
    expect(tooWide.status).toBe("refuted")
    const witness = tooWide.witnesses.find(({ id }) => id === "responsive_wcag_reflow")?.assignment
    expect(replayLinearWitness(tooWide.spec, witness!)).toMatchObject({ feasible: true, violated: ["responsive_wcag_reflow"] })
    const unmet = checkTroikaContracts([{ ...contract, relyMaxWidth: 750, renderedWidth: lVar("W") }], reflowViewport)
    expect(unmet.diagnostics[0]).toMatchObject({ ruleId: "screenproof/troika-rely-mismatch", location: "responsive", proofLevel: "interval-proved" })
    const parent = { id: "parent", relyMinWidth: 0, guaranteeMaxWidth: 1000, renderedWidth: lConst(100) }
    const child = { id: "child", parentId: "parent", relyMinWidth: 200, guaranteeMaxWidth: 200 }
    const nested = checkTroikaContracts([parent, child], reflowViewport)
    expect(nested.diagnostics.some(({ location, ruleId }) => location === "child" && ruleId === "screenproof/troika-rely-reflow")).toBe(true)
    expect(checkTroikaContracts([{ ...parent, renderedWidth: lConst(200) }, child], reflowViewport).status).toBe("proved")
    const imagined = checkTroikaContracts([parent, { ...child, availableWidth: lConst(200) }], reflowViewport)
    expect(imagined.diagnostics.some(({ location, ruleId }) => location === "child" && ruleId === "screenproof/troika-rely-mismatch")).toBe(true)
  })

  test("uses continuous constraints for expansion and honors explicitly visible overflow", () => {
    const field = { id: "total", kind: "money" as const, containerWidth: lVar("room"), minContentWidth: 100 }
    const base = { variables: [{ name: "room", min: 120, max: 160 }], textExpansionFactor: 0.4 }
    const bad = checkCriticalFieldNonClipping([field], viewport, base)
    expect(bad.status).toBe("refuted")
    const witness = bad.witnesses[0]!.assignment
    expect(Number(witness.room)).toBeLessThan(140)
    expect(replayLinearWitness(bad.spec, witness)).toEqual({ feasible: true, violated: ["total_no_clip"] })
    const good = checkCriticalFieldNonClipping([field], viewport, { ...base, extraConstraints: [linearConstraint("reserved room", lVar("room"), ">=", lConst(140))] })
    expect(good.status).toBe("proved")
    expect(good.smt2).toContain("140.0")
    expect(checkCriticalFieldNonClipping([{ ...field, clipsOverflow: false }], viewport, base).status).toBe("proved")
  })

  test("checks reflected widths, independent overflow, paired-state shifts, and positive media dimensions", () => {
    const pair = { id: "button", ltr: { x: 20, width: 100 }, rtl: { x: 280, width: 100 } }
    expect(checkRtlMirror([pair], 400, 0).status).toBe("proved")
    const resized = checkRtlMirror([{ ...pair, rtl: { x: 280, width: 80 } }], 400, 0)
    expect(resized.diagnostics[0]).toMatchObject({ proofLevel: "interval-proved", ruleId: "screenproof/rtl-mirror-mismatch", location: "button" })
    expect(checkRtlMirror([{ ...pair, symmetric: false, rtl: { x: 380, width: 40 } }], 400).status).toBe("refuted")
    const rect = { x: 0, y: 0, width: 100, height: 100 }
    expect(checkClsZero([{ id: "hero", before: rect, after: rect, isMedia: true }]).status).toBe("proved")
    const shifted = checkClsZero([{ id: "hero", before: rect, after: { ...rect, x: 0.1 }, isMedia: true }])
    expect(shifted.diagnostics[0]).toMatchObject({ ruleId: "screenproof/cls-shift", proofLevel: "interval-proved", location: "hero" })
    const ratio = checkClsZero([{ id: "hero", before: rect, after: { ...rect, width: 100.1 }, isMedia: true }], 0.5)
    expect(ratio.diagnostics.map(({ ruleId }) => ruleId)).toEqual(["screenproof/cls-aspect-ratio"])
    const empty = checkClsZero([{ id: "hero", before: { ...rect, height: 0 }, after: { ...rect, height: 0 }, isMedia: true }])
    expect(empty.status).toBe("inconclusive")
    expect(empty.receipt).toBeUndefined()
  })

  test("uses focused coordinates and nested paint order, including pointer-inert visual obstruction", () => {
    const rect = { x: 10, y: 100, width: 200, height: 30 }
    const target = { ...rect, id: "focus", zIndex: 10 }
    const overlay = { ...rect, id: "glass", zIndex: 1, stackingContextId: "panel", pointerEvents: "none" as const, ariaHidden: true }
    const base = { viewportHeight: 600, scrollPaddingTop: 80, scrollPaddingBottom: 20, fixedTopHeight: 80, fixedBottomHeight: 20, targets: [target] }
    expect(checkFocusNotObscured(base).status).toBe("proved")
    const chromeOverlap = checkFocusNotObscured({ ...base, targets: [{ ...target, y: 60 }] })
    expect(chromeOverlap.diagnostics[0]).toMatchObject({ ruleId: "screenproof/focus-obscured-top", location: "focus", proofLevel: "interval-proved" })
    const offscreen = checkFocusNotObscured({ ...base, viewportWidth: 160 })
    expect(offscreen.diagnostics[0]).toMatchObject({ ruleId: "screenproof/focus-obscured-horizontal", location: "focus", proofLevel: "interval-proved" })
    const inFront = checkFocusNotObscured({ ...base, floatingOverlays: [overlay], stackingContexts: [{ id: "panel", zIndex: 11 }] })
    expect(inFront.diagnostics[0]).toMatchObject({ ruleId: "screenproof/focus-obscured-overlay", location: "focus<-glass", proofLevel: "interval-proved" })
    const behind = checkFocusNotObscured({ ...base, floatingOverlays: [{ ...overlay, zIndex: 200 }], stackingContexts: [{ id: "panel", zIndex: 1 }] })
    expect(behind.status).toBe("proved")
    const unknown = checkFocusNotObscured({ ...base, floatingOverlays: [{ ...overlay, stackingContextId: undefined, zIndex: 10 }] })
    expect(unknown.status).toBe("inconclusive")
    expect(unknown.receipt).toBeUndefined()
  })

  test("validates complete frame restrictions and tests exact static and changing opacity endpoints", () => {
    const action = { id: "pay", x: 20, y: 30, width: 100, height: 30, zIndex: 1, ancestorOpacities: [0.5, { lo: 0.2, hi: 0.9 }], minVisibleOpacity: 0.1 }
    const base = { actions: [action], overlays: [], frameAncestorsCsp: "'self' https://example.test" }
    const declared = checkInContextClickjacking(base)
    expect(declared.status).toBe("proved")
    expect(declared.linearSpec.properties?.length).toBe(1)
    expect(declared.smt2).toContain("(>= 0.1 0.1)")
    const faint = checkInContextClickjacking({ ...base, actions: [{ ...action, ancestorOpacities: [0.5, 0.18] }] })
    expect(faint.diagnostics[0]).toMatchObject({ ruleId: "screenproof/clickjacking-opacity", proofLevel: "interval-proved", location: "pay" })
    expect(faint.diagnostics[0]?.counterexample).toContain("[0.5, 0.18]")
    expect(checkInContextClickjacking({ ...base, frameAncestorsCsp: "'self' https:" }).status).toBe("refuted")
    expect(checkInContextClickjacking({ ...base, actions: [{ ...action, ancestorOpacities: [{ lo: 0.8, hi: 0.2 }] }] }).status).toBe("inconclusive")
    const exhausted = checkInContextClickjacking({ ...base, actions: [{ ...action, ancestorOpacities: Array<number>(40).fill(1e-300) }] })
    expect(exhausted).toMatchObject({ status: "inconclusive" })
    expect(exhausted.diagnostics[0]?.message).toContain("affine expression exceeded its rational size budget")
    expect(exhausted.receipt).toBeUndefined()
  })

  test("compares actual focus order for CSS order, tabindex, and alternate reading flow", () => {
    const a = { id: "a", domIndex: 0, visualRow: 0, visualCol: 0, cssOrder: 2 }
    const b = { id: "b", domIndex: 1, visualRow: 0, visualCol: 1, cssOrder: 1 }
    const skipped = { id: "skipped", domIndex: 2, visualRow: 0, visualCol: -1, tabIndex: -1 }
    expect(checkVisualFocusOrder([a, b, skipped])).toMatchObject({ status: "proved", focusOrder: ["a", "b"], checkedCount: 1 })
    const order = checkVisualFocusOrder([a, b, skipped], { readingFlow: "grid-order", containerKind: "grid" })
    expect(order).toMatchObject({ status: "refuted", focusOrder: ["b", "a"], visualOrder: ["a", "b"] })
    expect(order.diagnostics[0]).toMatchObject({ ruleId: "screenproof/visual-focus-mismatch", proofLevel: "static-ir-proved", location: "b" })
    const positive = [
      { ...a, tabIndex: 2 },
      { ...b, tabIndex: 1 },
    ]
    expect(checkVisualFocusOrder(positive).status).toBe("refuted")
    expect(checkVisualFocusOrder(positive, { readingFlow: "flex-visual", containerKind: "flex" }).status).toBe("proved")
    expect(checkVisualFocusOrder(positive, { readingFlow: "flex-visual", containerKind: "grid" }).status).toBe("refuted")
  })
})
