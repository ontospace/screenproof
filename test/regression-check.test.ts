// Regression tests for Phase 1 soundness bugs (P0-10..P0-16, P1-4, P2-4..P2-8) and Phase 3 refactors.
import { describe, expect, test } from "bun:test"
import { checkContrast, parseColor } from "../src/check/color/contrast"
import { emitLayoutDafny, emitLayoutSmt2, lAdd, lConst, lVar, linearConstraint, type LinearSpec } from "../src/check/layout/constraints"
import { checkLayoutGeometry, checkTroikaContracts } from "../src/check/layout/geometry"
import { interval, intervalMul } from "../src/check/layout/interval"
import { checkClsZero, checkCriticalFieldNonClipping } from "../src/check/layout/reflow"
import { checkFocusNotObscured, checkInContextClickjacking } from "../src/check/layout/stacking"
import { analyzeMotionFlash } from "../src/check/motion/flash"
import { checkOriginGuard } from "../src/check/postmessage"
import { compileSharedDfas, dfaAccepts, findProductWitness } from "../src/check/postmessage/dfa"
import { makeNfaBuilder, parseRegexInto } from "../src/check/postmessage/regex-nfa"
import { verifySanitizer } from "../src/check/sanitizer"
import { verifySignalGraph } from "../src/check/signals"
import { expandStatechart } from "../src/check/statechart/expand"
import { verifyTemporalProperties } from "../src/check/statechart/temporal"
import type { Statechart } from "../src/check/statechart/types"
import { createInitialDbm, delayUpDbm, isDbmIncluded, resetClockDbm } from "../src/check/timing/dbm"
import type { TimedAutomaton } from "../src/check/timing/types"
import { verifyTimedAutomaton } from "../src/check/timing/verify"
import { emitNonInterferenceDafny, emitNonInterferenceSmt2 } from "../src/check/view/noninterference"

describe("P0-10 regex-nfa anchors, lazy quantifiers, bare quantifiers, escapes", () => {
  test("scopes ^ and $ to individual alternation branches", () => {
    const res = checkOriginGuard({ kind: "regex", pattern: "^https://app\\.example|https://other\\.example$" }, ["https://app.example", "https://other.example"])
    expect(res.ok).toBe(false)
    expect(res.status).toBe("refuted")

    const safe = checkOriginGuard({ kind: "regex", pattern: "^https://app\\.example$|^https://other\\.example$" }, ["https://app.example", "https://other.example"])
    expect(safe.ok).toBe(true)
    expect(safe.status).toBe("proved")
  })

  test("consumes lazy modifiers after quantifiers", () => {
    const compiled = compileSharedDfas([{ kind: "regex", pattern: "^a+?b*?c??d{1,2}?$" }])
    expect(compiled.ok).toBe(true)
    if (!compiled.ok) return
    const dfa = compiled.dfas[0]!
    expect(dfaAccepts(dfa, "ad")).toBe(true)
    expect(dfaAccepts(dfa, "aabbbcd")).toBe(true)
    expect(dfaAccepts(dfa, "d")).toBe(false)
    expect(dfaAccepts(dfa, "addd")).toBe(false)
  })

  test("rejects bare unescaped quantifiers", () => {
    for (const pat of ["*abc", "+abc", "?abc", "{1,2}abc", "a|*b", "a+?" + "*"]) {
      const parsed = parseRegexInto(makeNfaBuilder(), pat)
      expect(parsed.ok).toBe(false)
    }
  })

  test("expands \\D, \\W, \\S, \\xHH, \\uHHHH and fails closed on unsupported escapes", () => {
    const compiled = compileSharedDfas([{ kind: "regex", pattern: "^\\D\\W\\S\\x41\\u0042$" }])
    expect(compiled.ok).toBe(true)
    if (!compiled.ok) return
    const dfa = compiled.dfas[0]!
    expect(dfaAccepts(dfa, "a!xAB")).toBe(true)
    expect(dfaAccepts(dfa, "1!xAB")).toBe(false)
    expect(dfaAccepts(dfa, "aa AB")).toBe(false)

    for (const bad of ["^(a)\\1$", "\\bword\\b", "\\k<name>", "\\q"]) {
      const parsed = parseRegexInto(makeNfaBuilder(), bad)
      expect(parsed.ok).toBe(false)
    }
  })

  test("product witness uses packed keys and reconstructs shortest witness", () => {
    const compiled = compileSharedDfas([
      { kind: "includes", value: "foo" },
      { kind: "exact", value: "xfooy" },
      { kind: "exact", value: "bar" },
    ])
    expect(compiled.ok).toBe(true)
    if (!compiled.ok) return
    const res = findProductWitness(compiled.dfas[0]!, compiled.dfas[1]!, compiled.dfas[2]!)
    expect(res.empty).toBe(false)
    if (res.empty === false) {
      expect(res.witness).toBe("xfooy")
    }
  })
})

describe("P0-11 timing liveness & strict Zeno check", () => {
  test("reports AF violation when non-target location lacks finite upper invariant", () => {
    const auto: TimedAutomaton = {
      id: "unbounded-wait",
      clocks: ["x"],
      initial: "idle",
      locations: [{ id: "idle" }, { id: "done", isTerminal: true }],
      transitions: [{ id: "t1", from: "idle", to: "done", event: "GO" }],
    }
    const report = verifyTimedAutomaton(auto, [{ kind: "af", id: "reach-done", targetTag: "done" }])
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "liveness-violation")).toBe(true)
  })

  test("allows urgent/committed non-target location without upper invariant", () => {
    const auto: TimedAutomaton = {
      id: "urgent-step",
      clocks: ["x"],
      initial: "boot",
      locations: [
        { id: "boot", tags: ["urgent"] },
        { id: "done", isTerminal: true },
      ],
      transitions: [{ id: "t1", from: "boot", to: "done", event: "GO" }],
    }
    const report = verifyTimedAutomaton(auto, [{ kind: "af", id: "reach-done", targetTag: "done" }])
    expect(report.ok).toBe(true)
  })

  test("distinguishes feasible strict progress from an impossible positive guard", () => {
    const base: TimedAutomaton = {
      id: "strict-progress",
      clocks: ["x"],
      initial: "loop",
      locations: [
        { id: "loop", invariants: [{ clock: "x", op: "<=", value: 1 }] },
        { id: "done", isTerminal: true },
      ],
      transitions: [{ id: "exit", from: "loop", to: "done", event: "EXIT" }],
    }
    const properties = [{ kind: "af", id: "target", targetTag: "done" }] as const
    const loop = (value: number): TimedAutomaton => ({
      ...base,
      transitions: [...base.transitions, { id: "spin", from: "loop", to: "loop", event: "SPIN", guards: [{ clock: "x", op: ">", value }], resets: ["x"] }],
    })
    const actualCycle = verifyTimedAutomaton(loop(0), properties)
    expect(actualCycle.findings).toMatchObject([{ code: "liveness-violation", propertyId: "target" }])
    expect(actualCycle.findings[0]?.cycleTransitions?.length).toBeGreaterThanOrEqual(1)
    expect(actualCycle.findings[0]?.cycleTransitions?.every((edge) => edge === "spin")).toBe(true)
    expect(verifyTimedAutomaton(loop(1), properties)).toMatchObject({ ok: true, inconclusive: false, findings: [] })
  })

  test("resetClockDbm preserves canonical form without extra closure", () => {
    const a = createInitialDbm(2)
    delayUpDbm(a)
    resetClockDbm(a, 1)
    expect(isDbmIncluded(a, a)).toBe(true)
    expect(a.values[1 * a.size + 0]).toBe(0)
    expect(a.values[0 * a.size + 1]).toBe(0)
  })
})

describe("P0-12 color parsing & worst-case APCA", () => {
  test("divides non-percentage rgb() channels by 255 unconditionally", () => {
    const c = parseColor("rgb(1, 0, 0)")
    expect(c.ok).toBe(true)
    if (!c.ok) return
    expect(c.value.r.lo).toBeCloseTo(1 / 255, 6)
    expect(c.value.g.lo).toBe(0)

    const pct = parseColor("rgb(100%, 50%, 0%)")
    expect(pct.ok).toBe(true)
    if (!pct.ok) return
    expect(pct.value.r.lo).toBeCloseTo(1, 6)
    expect(pct.value.g.lo).toBeCloseTo(0.5, 6)
  })

  test("rejects invalid hex digits such as #zzz", () => {
    expect(parseColor("#zzz").ok).toBe(false)
    expect(parseColor("#12345g").ok).toBe(false)
    expect(parseColor("#abcz").ok).toBe(false)
  })

  test("uses worst-case min |Lc| (0 if straddling 0) for APCA check", () => {
    const res = checkContrast({
      id: "apca-interval",
      foreground: { r: interval(0.0, 0.2), g: interval(0.0, 0.2), b: interval(0.0, 0.2), a: interval(1, 1) },
      background: { r: interval(0.8, 1.0), g: interval(0.8, 1.0), b: interval(0.8, 1.0), a: interval(1, 1) },
      minRatio: 4.5,
      minApcaLc: 80,
    })
    expect(res.status).toBe("failed")
    expect(res.diagnostics.some((d) => d.ruleId === "screenproof/color-apca")).toBe(true)
  })
})

describe("P0-13 motion cycle-boundary deduplication", () => {
  test("does not drop 0% sample when color/luminance differs from previous cycle end", () => {
    const res = analyzeMotionFlash({
      name: "hard_cut_strobe",
      durationMs: 200,
      iterationCount: 5,
      keyframes: [
        { offset: 0, luminance: 0.0 },
        { offset: 1, luminance: 0.9 },
      ],
    })
    expect(res.ok).toBe(false)
    expect(res.maxGeneralFlashesPerSec).toBeGreaterThan(3)
  })
})

describe("P0-14 layout assumptions vs proof obligations & P2-5 decimal formatting", () => {
  test("geometry emits overlap and overflow VCs as negated obligations in SMT2 and ensures in Dafny", () => {
    const res = checkLayoutGeometry({
      name: "responsive_pair",
      boxes: [
        { id: "a", x: lConst(0), y: lConst(0), width: lConst(100), height: lConst(50) },
        { id: "b", x: lConst(100), y: lConst(0), width: lConst(100), height: lConst(50) },
      ],
      viewport: { minWidth: 320, maxWidth: 640 },
    })
    expect(res.ok).toBe(true)
    expect(res.spec.constraints.every((c) => c.id.endsWith("_nonneg_w") || c.id.endsWith("_nonneg_h"))).toBe(true)
    expect(res.spec.properties?.some((c) => c.id === "a_no_overflow_r")).toBe(true)
    expect(res.spec.obligations?.some((o) => o.kind === "or" && o.id === "a_disjoint_b")).toBe(true)
    expect(res.smt2).toContain("(assert (not (and ")
    expect(res.smt2).toContain("(or ")
    expect(res.dafny).not.toContain("ensures true")
    expect(res.dafny).toContain("ensures ")
    expect(res.dafny).toContain("||")
  })

  test("troika, reflow, and stacking put checks into proof obligations without vacuous ensures true", () => {
    const troika = checkTroikaContracts([{ id: "page", relyMinWidth: 320, guaranteeMaxWidth: 320 }])
    expect(troika.spec.constraints).toHaveLength(0)
    expect(troika.spec.properties?.length).toBeGreaterThan(0)
    expect(troika.dafny).not.toContain("ensures true")

    const clip = checkCriticalFieldNonClipping([{ id: "amt", kind: "money", minContentWidth: 80, containerWidth: lVar("W") }])
    expect(clip.spec.constraints).toHaveLength(0)
    expect(clip.spec.properties?.length).toBe(1)
    expect(clip.dafny).not.toContain("ensures true")

    const cls = checkClsZero([{ id: "box", before: { x: 0, y: 0, width: 10, height: 10 }, after: { x: 0, y: 0, width: 10, height: 10 } }])
    expect(cls.spec.constraints).toHaveLength(0)
    expect(cls.spec.properties?.length).toBe(8)
    expect(cls.dafny).not.toContain("ensures true")

    const focus = checkFocusNotObscured({
      viewportHeight: 600,
      scrollPaddingTop: 50,
      scrollPaddingBottom: 0,
      fixedTopHeight: 50,
      fixedBottomHeight: 0,
      targets: [{ id: "t1", x: 0, y: 100, width: 100, height: 40 }],
    })
    expect(focus.linearSpec.constraints).toHaveLength(0)
    expect(focus.linearSpec.properties?.map((property) => property.id)).toEqual(["scroll_pad_top", "scroll_pad_bottom", "t1_fits_scrollport", "t1_clear_top", "t1_clear_bottom"])
    expect(focus.dafny).not.toContain("ensures true")

    const cj = checkInContextClickjacking({
      frameAncestorsCsp: "'none'",
      actions: [{ id: "buy", x: 0, y: 0, width: 100, height: 40, zIndex: 1 }],
      overlays: [],
    })
    expect(cj.linearSpec.constraints).toHaveLength(0)
    expect(cj.linearSpec.properties?.length).toBe(1)
    expect(cj.dafny).not.toContain("ensures true")
  })

  test("formats tiny decimals without scientific notation in SMT2 and Dafny", () => {
    const spec: LinearSpec = {
      name: "tiny_real",
      logic: "QF_LRA",
      variables: [{ name: "X", min: -1e-7, max: 1.25e-7 }],
      constraints: [linearConstraint("c1", lAdd(lVar("X"), lConst(1e-8)), ">=", lConst(-2.5e-7))],
      property: linearConstraint("p1", lVar("X"), "<=", lConst(1e-6)),
    }
    const smt2 = emitLayoutSmt2(spec)
    const dafny = emitLayoutDafny(spec)
    expect(smt2).not.toMatch(/\de[+-]?\d/i)
    expect(dafny).not.toMatch(/\de[+-]?\d/i)
    expect(smt2).toContain("0.0000001")
    expect(smt2).toContain("0.000000125")
    expect(dafny).toContain("0.00000001")
  })
})

describe("P0-16 sanitizer allowedOutputChars completeness", () => {
  test("fails when printable ASCII char outside allowedOutputChars passes through", () => {
    const bad = verifySanitizer({
      name: "digitsOnlyIncomplete",
      kind: "escaper",
      rules: [{ from: "<", to: "" }],
      allowedOutputChars: ["0", "1", "2", "3", "4", "5", "6", "7", "8", "9"],
    })
    expect(bad.ok).toBe(false)
    expect(bad.findings.some((f) => f.code === "disallowed-output-char" && f.witness === "a")).toBe(true)
  })

  test("passes when every printable ASCII char outside allowedOutputChars maps into allowlist", () => {
    const rules = []
    for (let code = 32; code <= 126; code += 1) {
      const ch = String.fromCharCode(code)
      if (ch !== "0" && ch !== "1") rules.push({ from: ch, to: "0" })
    }
    const good = verifySanitizer({
      name: "binaryOnly",
      kind: "escaper",
      rules,
      allowedOutputChars: ["0", "1"],
    })
    const printableAsciiFindings = good.findings.filter((f) => f.witness !== undefined && f.witness.charCodeAt(0) >= 32 && f.witness.charCodeAt(0) <= 126)
    expect(printableAsciiFindings).toHaveLength(0)
  })
})

describe("P1-4 statechart LCCA self-transitions and nested exits", () => {
  test("preserves sibling parallel regions on self-transition", () => {
    const chart: Statechart = {
      id: "parallel-self",
      initial: "p",
      nodes: [
        { id: "p", kind: "parallel", regions: ["r1", "r2"] },
        { id: "r1", kind: "compound", parent: "p", initialChild: "a1" },
        { id: "a1", kind: "atomic", parent: "r1" },
        { id: "r2", kind: "compound", parent: "p", initialChild: "b1" },
        { id: "b1", kind: "atomic", parent: "r2" },
        { id: "b2", kind: "atomic", parent: "r2" },
      ],
      transitions: [
        { id: "self", from: "a1", to: "a1", event: "PING", kind: "normal" },
        { id: "stepB", from: "b1", to: "b2", event: "NEXT", kind: "normal" },
      ],
    }
    const expanded = expandStatechart(chart)
    for (const cfg of expanded.configurations) {
      expect(cfg.activeNodes).toContain("r1")
      expect(cfg.activeNodes).toContain("r2")
      expect(cfg.activeLeaves.length).toBe(2)
    }
  })

  test("never leaves dual-active exclusive siblings on nested exit", () => {
    const chart: Statechart = {
      id: "nested-exit",
      initial: "p",
      nodes: [
        { id: "p", kind: "parallel", regions: ["doc", "panel"] },
        { id: "doc", kind: "compound", parent: "p", initialChild: "editing" },
        { id: "editing", kind: "compound", parent: "doc", initialChild: "subA" },
        { id: "subA", kind: "atomic", parent: "editing" },
        { id: "review", kind: "atomic", parent: "doc" },
        { id: "panel", kind: "compound", parent: "p", initialChild: "open" },
        { id: "open", kind: "atomic", parent: "panel" },
      ],
      transitions: [{ id: "exitNested", from: "subA", to: "review", event: "SUBMIT", kind: "normal" }],
    }
    const expanded = expandStatechart(chart)
    for (const cfg of expanded.configurations) {
      const hasEditing = cfg.activeNodes.includes("editing")
      const hasReview = cfg.activeNodes.includes("review")
      expect(hasEditing && hasReview).toBe(false)
      expect(cfg.activeNodes).toContain("open")
    }
  })
})

describe("P2-4 interval 0 * ±Infinity", () => {
  test("returns [-Infinity, Infinity] without NaN", () => {
    const r1 = intervalMul(interval(0, 0), interval(0, Number.POSITIVE_INFINITY))
    expect(Number.isNaN(r1.lo)).toBe(false)
    expect(Number.isNaN(r1.hi)).toBe(false)
    expect(r1.lo).toBe(Number.NEGATIVE_INFINITY)
    expect(r1.hi).toBe(Number.POSITIVE_INFINITY)

    const r2 = intervalMul(interval(Number.NEGATIVE_INFINITY, 0), interval(0, 1))
    expect(Number.isNaN(r2.lo)).toBe(false)
    expect(Number.isNaN(r2.hi)).toBe(false)
    expect(r2.lo).toBe(Number.NEGATIVE_INFINITY)
    expect(r2.hi).toBe(Number.POSITIVE_INFINITY)
  })
})

describe("P2-6 noninterference single-pass rename", () => {
  test("does not double-rename overlapping names like x and x_1", () => {
    const spec = {
      name: "overlap_names",
      fields: [
        { name: "x", sort: "Int" as const, label: "public" as const },
        { name: "x_1", sort: "Int" as const, label: "secret" as const },
      ],
      publicOutputs: [
        {
          name: "sum",
          sort: "Int" as const,
          smtExpr: "(+ x x_1)",
          dafnyExpr: "x + x_1",
        },
      ],
    }
    const smt2 = emitNonInterferenceSmt2(spec)
    expect(smt2).toContain("(+ x_1 x_1_1)")
    expect(smt2).toContain("(+ x_2 x_1_2)")
    expect(smt2).not.toContain("x_1_1_1")
    const dafny = emitNonInterferenceDafny(spec)
    expect(dafny).toContain("(x_1 + x_1_1) == (x_2 + x_1_2)")
  })
})

describe("P2-7 signals always evaluate invariants after settle", () => {
  test("evaluates invariants on single unbatched write and batched push-naive update", async () => {
    const singleEpoch = await verifySignalGraph({
      scheduler: "push-pull-epoch",
      nodes: [
        { id: "min", kind: "source", initialValue: 0 },
        { id: "max", kind: "source", initialValue: 10 },
      ],
      invariants: [{ id: "range", signals: ["min", "max"], predicate: (v) => Number(v.min) <= Number(v.max) }],
      updates: [{ name: "badSingle", batched: false, writes: [{ signalId: "min", value: 99 }] }],
    })
    expect(singleEpoch.ok).toBe(false)
    expect(singleEpoch.findings.some((f) => f.code === "unbatched-invariant-violation")).toBe(true)

    const batchedNaive = await verifySignalGraph({
      scheduler: "push-naive",
      nodes: [
        { id: "min", kind: "source", initialValue: 0 },
        { id: "max", kind: "source", initialValue: 10 },
      ],
      invariants: [{ id: "range", signals: ["min", "max"], predicate: (v) => Number(v.min) <= Number(v.max) }],
      updates: [
        {
          name: "badBatch",
          batched: true,
          writes: [
            { signalId: "min", value: 50 },
            { signalId: "max", value: 20 },
          ],
        },
      ],
    })
    expect(batchedNaive.ok).toBe(false)
    expect(batchedNaive.findings.some((f) => f.code === "unbatched-invariant-violation")).toBe(true)
  })
})

describe("P2-8 statechart forbiddenUntil immediate releaseTag", () => {
  test("releaseTag on start state immediately satisfies forbiddenUntil", () => {
    const chart: Statechart = {
      id: "immediate-release",
      initial: "ready",
      nodes: [
        { id: "ready", kind: "atomic", tags: ["start", "released"] },
        { id: "after", kind: "atomic", tags: ["forbidden"], isTerminal: true },
      ],
      transitions: [{ id: "t1", from: "ready", to: "after", event: "GO", kind: "normal" }],
    }
    const report = verifyTemporalProperties(chart, [{ kind: "forbiddenUntil", id: "fu", startTag: "start", forbiddenTag: "forbidden", releaseTag: "released" }])
    expect(report.ok).toBe(true)
  })
})
