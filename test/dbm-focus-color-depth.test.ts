import { describe, expect, test } from "bun:test"
import { color, focus, timing } from "../src/check/index"

const done: timing.TimedLocation = { id: "done", isTerminal: true }
const finish: timing.TimedTransition = { id: "finish", from: "start", to: "done", event: "finish" }
const eventuallyDone = [{ kind: "af", id: "complete", targetTag: "done" }] as const

const automaton = (start: timing.TimedLocation, transitions: readonly timing.TimedTransition[] = [finish]): timing.TimedAutomaton => ({
  id: "flow",
  initial: "start",
  clocks: ["x", "y"],
  locations: [start, done],
  transitions,
})

describe("DBM timing semantic depth", () => {
  test("validates all clock references before it analyzes any property", () => {
    const source = automaton(
      {
        id: "start",
        invariants: [{ clock: "invariant", op: "<=", value: 2 }],
        activeTimers: ["active"],
      },
      [{ ...finish, guards: [{ clock: "guard", minusClock: "other", op: ">", value: 0 }], resets: ["reset"] }]
    )
    const report = timing.verifyTimedAutomaton(source, [
      { kind: "deadline", id: "bound", tag: "start", clock: "deadline", maxValue: 2 },
      { kind: "timerCleanup", id: "clear", cleanupTag: "done", timerClocks: ["cleanup"] },
    ])
    expect(report).toMatchObject({ ok: false, inconclusive: false, zoneCount: 0 })
    expect(report.findings.map((f) => f.code)).toEqual(Array<timing.TimingFindingCode>(7).fill("unknown-clock"))
    expect(report.findings.map((f) => f.propertyId)).toEqual(["structure", "structure", "structure", "structure", "structure", "bound", "clear"])
    expect(timing.verifyTimedAutomaton(automaton({ id: "start", invariants: [{ clock: "x", op: "<=", value: NaN }] }), []).findings[0]?.code).toBe("invalid-model")
    expect(timing.verifyTimedAutomaton(automaton({ id: "start", urgent: true }), eventuallyDone).ok).toBe(true)
  })

  test("checks the initial invariant at zero before any delay", () => {
    for (const atom of [
      { clock: "x", op: "<", value: 0 },
      { clock: "x", op: ">", value: 1 },
    ] as const) {
      const result = timing.verifyTimedAutomaton(automaton({ id: "start", invariants: [atom] }), eventuallyDone)
      expect(result).toMatchObject({ ok: false, zoneCount: 0, inconclusive: false })
      expect(result.findings).toMatchObject([{ code: "invalid-initial", propertyId: "structure", location: "start" }])
    }
    const valid = automaton({ id: "start", invariants: [{ clock: "x", op: "<=", value: 1 }] }, [{ ...finish, guards: [{ clock: "x", op: "==", value: 1 }] }])
    expect(timing.verifyTimedAutomaton(valid, eventuallyDone)).toMatchObject({ ok: true, inconclusive: false, zoneCount: 2 })
  })

  test("finds reachable blocked valuations even with an outgoing edge", () => {
    const location = { id: "start", invariants: [{ clock: "x", op: "<=", value: 4 }] } as const
    const mayMissExit = automaton(location, [{ ...finish, guards: [{ clock: "x", op: "<", value: 4 }] }])
    const report = timing.verifyTimedAutomaton(mayMissExit, [])
    expect(report.findings).toMatchObject([
      {
        severity: "error",
        code: "deadlock",
        propertyId: "deadlock-freedom",
        location: "start",
        counterexample: ["start"],
        clockWitness: { x: "4", y: "4" },
      },
    ])
    expect(report.zoneCount).toBe(2)
    // At t=4 the invariant holds, the only guard fails, and no further delay is legal.
    const time = location.invariants[0].value
    expect(time < mayMissExit.transitions[0]!.guards![0]!.value).toBe(false)
    const boundary = automaton(location, [{ ...finish, guards: [{ clock: "x", op: "==", value: 4 }] }])
    expect(timing.verifyTimedAutomaton(boundary, eventuallyDone).ok).toBe(true)
    const split = automaton(location, [
      { ...finish, guards: [{ clock: "x", op: "<=", value: 2 }] },
      { ...finish, id: "other", guards: [{ clock: "x", op: ">", value: 2 }] },
    ])
    expect(timing.verifyTimedAutomaton(split, eventuallyDone).ok).toBe(true)
    expect(timing.verifyTimedAutomaton(automaton({ id: "start" }, []), []).findings).toMatchObject([{ code: "deadlock", location: "start" }])
    expect(timing.verifyTimedAutomaton(automaton({ id: "start", isTerminal: true }, []), []).ok).toBe(true)
  })

  test("pulls destination invariants back through resets and updates diagonal comparisons", () => {
    const lower: timing.ClockConstraint = { clock: "y", minusClock: "x", op: ">=", value: 2.5 }
    const gate: timing.TimedLocation = { id: "gate", invariants: [lower], urgent: true }
    const enter: timing.TimedTransition = { id: "enter", from: "start", to: "gate", event: "go", guards: [{ clock: "y", op: ">=", value: 2.5 }], resets: ["x"] }
    const leave: timing.TimedTransition = { ...finish, from: "gate", guards: [lower] }
    const source: timing.TimedAutomaton = {
      ...automaton({ id: "start", invariants: [{ clock: "y", op: "<=", value: 2.5 }] }),
      locations: [{ id: "start", invariants: [{ clock: "y", op: "<=", value: 2.5 }] }, gate, done],
      transitions: [enter, leave],
    }
    expect(timing.verifyTimedAutomaton(source, eventuallyDone)).toMatchObject({ ok: true, inconclusive: false, zoneCount: 3 })
    const forbidden = timing.verifyTimedAutomaton(source, [{ id: "neverGate", kind: "invariant", forbiddenTag: "gate" }])
    expect(forbidden.findings).toMatchObject([{ code: "forbidden-reachable", propertyId: "neverGate", counterexample: ["start", "gate"], counterexampleTransitions: ["enter"] }])

    const blocked = timing.verifyTimedAutomaton({ ...source, transitions: [{ ...enter, resets: ["y"] }, leave] }, [])
    expect(blocked).toMatchObject({ ok: false, zoneCount: 1, findings: [{ code: "deadlock", location: "start" }] })
    const waitsAfterEntry = { ...gate, urgent: false, invariants: [{ clock: "x", op: ">", value: 0 }] } as const
    expect(timing.verifyTimedAutomaton({ ...source, locations: [source.locations[0]!, waitsAfterEntry, done] }, []).zoneCount).toBe(1)
  })

  test("detects a divergent reset cycle without a positive lower guard and excludes zero-time spinning", () => {
    const spin: timing.TimedTransition = { id: "spin", from: "start", to: "start", event: "spin", resets: ["x"] }
    const cyclic = automaton({ id: "start", invariants: [{ clock: "x", op: "<=", value: 1 }] }, [spin, finish])
    const failure = timing.verifyTimedAutomaton(cyclic, eventuallyDone)
    expect(failure).toMatchObject({
      ok: false,
      inconclusive: false,
      findings: [
        {
          code: "liveness-violation",
          propertyId: "complete",
          location: "start",
        },
      ],
    })
    expect(failure.findings[0]?.cycle?.length).toBeGreaterThanOrEqual(2)
    expect(failure.findings[0]?.cycle?.every((location) => location === "start")).toBe(true)
    expect(failure.findings[0]?.cycleTransitions?.every((transition) => transition === "spin")).toBe(true)
    // Replay one cycle: delay to x=1, take spin, and x is initial again while time advances.
    let x = 0
    for (const event of failure.findings[0]!.cycleTransitions!) {
      x += 1
      expect(x).toBeLessThanOrEqual(cyclic.locations[0]!.invariants![0]!.value)
      if (event === spin.id && spin.resets?.includes("x")) x = 0
    }
    expect(x).toBe(0)
    const zeno = automaton({ id: "start", invariants: [{ clock: "x", op: "<=", value: 0 }] }, [spin, finish])
    expect(timing.verifyTimedAutomaton(zeno, eventuallyDone)).toMatchObject({ ok: true, inconclusive: false, zenoCyclesExcluded: 1 })
    expect(timing.verifyTimedAutomaton({ ...zeno, transitions: [spin] }, eventuallyDone)).toMatchObject({
      ok: false,
      inconclusive: true,
      findings: [{ code: "zeno-only", propertyId: "complete", location: "start", counterexample: ["start"] }],
    })
    const boundedLifetime = automaton({ id: "start", invariants: [{ clock: "y", op: "<=", value: 2 }] }, [{ ...spin, guards: [{ clock: "x", op: ">=", value: 1 }] }, finish])
    expect(timing.verifyTimedAutomaton(boundedLifetime, eventuallyDone)).toMatchObject({ ok: true, inconclusive: false })
  })

  test("preserves strict fractional deadlines, unbounded delay and explicit exploration caps", () => {
    const timed = automaton({ id: "start", invariants: [{ clock: "x", op: "<", value: 0.1 }] })
    const deadline: timing.TimingProperty = { kind: "deadline", id: "fast", tag: "start", clock: "x", maxValue: 0.1 }
    expect(timing.verifyTimedAutomaton(timed, [deadline]).ok).toBe(true)
    expect(timing.verifyTimedAutomaton(timed, [{ ...deadline, maxValue: 0.09999999999999999 }]).findings).toMatchObject([
      { code: "deadline-exceeded", propertyId: "fast", location: "start" },
    ])
    const waitsForever = timing.verifyTimedAutomaton(automaton({ id: "start" }), eventuallyDone)
    expect(waitsForever.findings).toMatchObject([{ code: "liveness-violation", location: "start" }])
    expect(waitsForever.findings[0]?.message).toContain("unbounded delay")
    for (const maxZones of [0, 1]) {
      const capped = timing.verifyTimedAutomaton(timed, [deadline], { maxZones })
      expect(capped).toMatchObject({ inconclusive: true, ok: false, zoneCount: maxZones })
      expect(capped.findings.every((f) => f.code === "zone-cap-exceeded" && f.severity === "inconclusive")).toBe(true)
    }
  })
})

describe("focus graph semantic depth", () => {
  const graph: focus.FocusGraph = {
    initialFocusId: "a",
    nodes: [
      { id: "a", kind: "control", scope: "dialog" },
      { id: "b", kind: "control", scope: "dialog" },
      { id: "exit", kind: "control" },
    ],
    edges: [
      { from: "a", to: "a", kind: "tab" },
      { from: "a", to: "b", kind: "tab" },
      { from: "b", to: "exit", kind: "close" },
    ],
  }

  test("follows a usable indirect path outside the scope across SCCs", () => {
    expect(focus.verifyFocusGraph(graph)).toMatchObject({ ok: true, trapSccs: [], findings: [] })
    const hidden = { ...graph, nodes: graph.nodes.map((node) => (node.id === "exit" ? { ...node, inert: true } : node)) }
    expect(focus.verifyFocusGraph(hidden)).toMatchObject({
      ok: false,
      trapSccs: [["a"]],
      findings: expect.arrayContaining([
        expect.objectContaining({ code: "focus-trap", nodeId: "a", path: ["a"], scc: ["a"] }),
        expect.objectContaining({ code: "dead-end-focus", nodeId: "b", path: ["a", "b"] }),
      ]),
    })
    const stillInside = { ...graph, nodes: graph.nodes.map((node) => (node.id === "exit" ? { ...node, scope: "dialog" } : node)) }
    expect(focus.verifyFocusGraph(stillInside).trapSccs).toEqual([["a"]])
  })

  test("does not route through body, unfocusable nodes or an inert ancestor", () => {
    const inactive: focus.FocusGraph = {
      ...graph,
      nodes: [
        ...graph.nodes.map((node) => (node.id === "exit" ? { ...node, parent: "inert-region" } : node)),
        { id: "inert-region", kind: "control", inert: true },
        { id: "body", kind: "body" },
        { id: "disabled", kind: "control", focusable: false },
      ],
      edges: [...graph.edges, { from: "b", to: "body", kind: "escape" }, { from: "a", to: "disabled", kind: "close" }],
    }
    const result = focus.verifyFocusGraph(inactive)
    expect(result.trapSccs).toEqual([["a"]])
    expect(result.unreachableNodes).toEqual([])
    expect(focus.verifyFocusGraph({ ...inactive, initialFocusId: "exit" }).findings[0]).toMatchObject({ code: "invalid-initial-focus", nodeId: "exit" })
    expect(focus.checkFocusCliffs([{ id: "unmount", unmountedNodeId: "a", currentlyFocusedId: "a", fallbackFocusId: "exit" }], inactive.nodes)).toMatchObject({
      ok: false,
      focusCliffs: ["unmount"],
      findings: [{ code: "focus-cliff", nodeId: "a" }],
    })
  })

  test("a nested overlay cannot count as an exit from its containing scope", () => {
    const nested: focus.FocusGraph = {
      initialFocusId: "outer-button",
      nodes: [
        { id: "outer", kind: "modal", restoresFocusInternally: true },
        { id: "inner", kind: "dialog", parent: "outer", returnTarget: "outer-button" },
        { id: "outer-button", kind: "control", parent: "outer" },
        { id: "inner-button", kind: "control", parent: "inner" },
      ],
      edges: [
        { from: "outer-button", to: "inner-button", kind: "open" },
        { from: "inner-button", to: "outer-button", kind: "close" },
      ],
    }
    expect(focus.verifyFocusGraph(nested)).toMatchObject({
      ok: false,
      trapSccs: [["inner-button", "outer-button"]],
      findings: [{ code: "focus-trap", nodeId: "inner-button" }],
    })
    expect(
      focus.verifyFocusGraph({
        ...nested,
        nodes: [...nested.nodes, { id: "outside", kind: "control" }],
        edges: [...nested.edges, { from: "outer-button", to: "outside", kind: "escape" }],
      }).ok
    ).toBe(true)
  })
})

describe("contrast interval semantic depth", () => {
  const contrast = (foreground: color.ColorInput, changes = {}) => color.checkContrast({ id: "text", foreground, background: "#fff", ...changes })

  test("checks complete CSS tokens and finite ordered numeric inputs before issuing evidence", () => {
    const bad = [
      "rgb(0typo,0,0)",
      "rgb(0,,0,0)",
      "rgb(0 0 0 / / 1)",
      "rgb(0,0,0 / 1)",
      "rgb(0 0 0 / 1e999)",
      "rgb(0 0 0\u2028)",
      "#000\u2028",
      { r: NaN, g: 1, b: 1, a: 1 },
      { r: 0, g: 0, b: -Infinity, a: 1 },
      { r: 2, g: 0, b: 0, a: 1 },
      { r: { lo: 0.8, hi: 0.1 }, g: { lo: 0, hi: 0 }, b: { lo: 0, hi: 0 }, a: { lo: 1, hi: 1 } },
    ]
    for (const foreground of bad) {
      const result = contrast(foreground)
      expect(result).toMatchObject({ status: "failed", diagnostics: [{ severity: "error", proofLevel: "unverified", location: "text" }] })
      expect(result.receipt).toBeUndefined()
    }
    for (const changes of [{ minRatio: NaN }, { minRatio: Infinity }, { minApcaLc: NaN }]) {
      const result = contrast("#000", changes)
      expect(result.status).toBe("failed")
      expect(result.receipt).toBeUndefined()
    }
    const unknown = contrast("var(--ink)")
    expect(unknown).toMatchObject({ status: "inconclusive", diagnostics: [{ proofLevel: "unverified" }] })
  })

  test("handles modern CSS sRGB channels and slash alpha with conservative thresholds", () => {
    for (const text of ["#000", "rgb(0 0 0 / 1)", "rgba(0% 0 0e1/100%)", "color(srgb 0 0 0 / 1.0)", "rgb(none 0 none)"]) {
      expect(contrast(text, { minRatio: 21 })).toMatchObject({ status: "proved", ratio: { lo: 21, hi: 21 }, receipt: { engine: "interval", assertionCount: 1 } })
    }
    const translucent = contrast("rgb(0 0 0 / 50%)")
    expect(translucent).toMatchObject({ status: "failed", diagnostics: [{ severity: "error", proofLevel: "interval-proved", location: "text" }] })
    const linear = ((0.5 + 0.055) / 1.055) ** 2.4
    expect(translucent.ratio.lo).toBeLessThan(1.05 / (linear + 0.05))
    expect(translucent.ratio.hi).toBeGreaterThan(1.05 / (linear + 0.05))
    expect(contrast("rgb(0 0 0 / 75%)").status).toBe("proved")
    expect(contrast("rgb(0 0 0 / none)").ratio.hi).toBeLessThan(1.000001)
    expect(contrast("color(srgb -0.1 0 0)")).toMatchObject({ status: "inconclusive", diagnostics: [{ proofLevel: "unverified" }] })
    expect(contrast("rgb(119 119 119)").status).toBe("failed")
    expect(contrast("rgb(118 118 118)").status).toBe("proved")
    expect(contrast("#000", { background: "rgb(255 255 255 / 0.99999999999999999)" }).status).toBe("inconclusive")
  })

  test("APCA includes interior clipping and receipt binds the asserted threshold", () => {
    const wide = { r: { lo: 0, hi: 1 }, g: { lo: 0, hi: 1 }, b: { lo: 0, hi: 1 }, a: { lo: 1, hi: 1 } }
    const background = color.parseColor("rgb(127 127 127)")
    if (!background.ok) throw new Error(background.reason)
    const apca = color.apcaContrastInterval(wide, background.value)
    expect(apca.lo).toBeLessThan(0)
    expect(apca.hi).toBeGreaterThan(0)
    expect(contrast("#000", { minApcaLc: 95 })).toMatchObject({ status: "proved", receipt: { engine: "interval", assertionCount: 2 } })
    expect(contrast("#000", { minRatio: 4.5 }).receipt?.queryDigest).not.toBe(contrast("#000", { minRatio: 7 }).receipt?.queryDigest)
    expect(color.checkCvdNonDependence([{ id: "state", colorA: "#000", colorB: "#fff" }], NaN)).toMatchObject({
      ok: false,
      diagnostics: [{ location: "minDistance", proofLevel: "unverified" }],
    })
  })
})
