// State checker tests: statechart, focus graph, and algebraic/currency laws.
import { describe, expect, test } from "bun:test"
import {
  checkAlgebraLaws,
  checkCollectionLaw,
  checkCrdtMergeLaw,
  checkCurrencyOperation,
  checkCurrencyValue,
  checkOptimisticLaw,
  checkUndoRedoLaw,
  checkValidationSchemaLaw,
} from "../src/check/algebra"
import { checkFocusCliffs, verifyFocusGraph } from "../src/check/focus"
import { diffStatecharts, expandStatechart, exportKineticGraph, exportMermaid, verifyStatechart, verifyTemporalProperties, type Statechart } from "../src/check/statechart"

describe("P1 statechart checker", () => {
  test("expands parallel regions and restores shallow & deep history", () => {
    const chart: Statechart = {
      id: "editor",
      initial: "active",
      nodes: [
        { id: "active", kind: "parallel", regions: ["doc", "panel"] },
        { id: "doc", kind: "compound", parent: "active", initialChild: "editing", history: "deep" },
        { id: "editing", kind: "atomic", parent: "doc" },
        { id: "review", kind: "atomic", parent: "doc" },
        { id: "panel", kind: "compound", parent: "active", initialChild: "closed" },
        { id: "closed", kind: "atomic", parent: "panel" },
        { id: "open", kind: "atomic", parent: "panel" },
        { id: "paused", kind: "atomic" },
      ],
      transitions: [
        { id: "t1", from: "editing", to: "review", event: "REVIEW", kind: "normal", actionKey: "review" },
        { id: "t2", from: "closed", to: "open", event: "OPEN_PANEL", kind: "normal", actionKey: "openPanel" },
        { id: "t3", from: "active", to: "paused", event: "PAUSE", kind: "global", actionKey: "pause" },
        { id: "t4", from: "paused", to: "active", event: "RESUME", kind: "recovery", actionKey: "resume" },
      ],
      expectedActions: ["review", "openPanel", "pause", "resume"],
    }

    const report = verifyStatechart(chart)
    expect(report.ok).toBe(true)
    expect(report.inconclusive).toBe(false)
    expect(report.guardAbstracted).toBe(false)
    expect(report.unreachableNodes).toEqual([])
    expect(report.unreachableActions).toEqual([])

    const expanded = expandStatechart(chart)
    const resumedWithReview = expanded.configurations.some((c) => c.activeLeaves.includes("review") && c.history["doc"]?.includes("review"))
    expect(resumedWithReview).toBe(true)
    expect(exportMermaid(chart)).toContain("stateDiagram-v2")
    expect(exportKineticGraph(chart).nodes.length).toBe(chart.nodes.length)
  })

  test("caps configuration explosion as inconclusive and tags guarded edges", () => {
    const chart: Statechart = {
      id: "guarded-parallel",
      initial: "root",
      nodes: [
        { id: "root", kind: "parallel", regions: ["r1", "r2", "r3"] },
        { id: "r1", kind: "compound", parent: "root", initialChild: "a0" },
        { id: "a0", kind: "atomic", parent: "r1" },
        { id: "a1", kind: "atomic", parent: "r1" },
        { id: "r2", kind: "compound", parent: "root", initialChild: "b0" },
        { id: "b0", kind: "atomic", parent: "r2" },
        { id: "b1", kind: "atomic", parent: "r2" },
        { id: "r3", kind: "compound", parent: "root", initialChild: "c0" },
        { id: "c0", kind: "atomic", parent: "r3" },
        { id: "c1", kind: "atomic", parent: "r3" },
      ],
      transitions: [
        { id: "t1", from: "a0", to: "a1", event: "A", guard: "x > 0", kind: "normal" },
        { id: "t2", from: "b0", to: "b1", event: "B", kind: "normal" },
        { id: "t3", from: "c0", to: "c1", event: "C", kind: "normal" },
      ],
    }

    const capped = verifyStatechart(chart, { maxConfigurations: 3 })
    expect(capped.inconclusive).toBe(true)
    expect(capped.guardAbstracted).toBe(true)
    expect(capped.findings.some((f) => f.code === "configuration-cap-exceeded")).toBe(true)
    expect(capped.findings.some((f) => f.code === "guard-abstracted")).toBe(true)
  })

  test("AF fails on reachable ¬q sink state and on reachable ¬q cycle, and strongUntil holds when valid", () => {
    const withSink: Statechart = {
      id: "sink-af",
      initial: "start",
      nodes: [
        { id: "start", kind: "atomic", tags: ["p"] },
        { id: "done", kind: "atomic", tags: ["q"], isTerminal: true },
        { id: "stuck", kind: "atomic", tags: ["p"], isTerminal: true },
      ],
      transitions: [
        { id: "t1", from: "start", to: "done", event: "OK", kind: "normal" },
        { id: "t2", from: "start", to: "stuck", event: "DROP", kind: "normal" },
      ],
    }

    const sinkReport = verifyTemporalProperties(withSink, [
      { kind: "af", id: "must-reach-q", tag: "q" },
      { kind: "agImpliesAf", id: "p-to-q", triggerTag: "p", targetTag: "q" },
      { kind: "strongUntil", id: "p-until-q", holdTag: "p", targetTag: "q" },
    ])
    expect(sinkReport.ok).toBe(false)
    expect(sinkReport.findings[0]?.reason).toBe("sink")
    expect(sinkReport.findings[1]?.reason).toBe("sink")
    expect(sinkReport.findings[2]?.reason).toBe("sink")

    const withCycle: Statechart = {
      id: "cycle-af",
      initial: "loading",
      nodes: [
        { id: "loading", kind: "atomic", tags: ["busy"] },
        { id: "retrying", kind: "atomic", tags: ["busy"] },
        { id: "ready", kind: "atomic", tags: ["done"], isTerminal: true },
      ],
      transitions: [
        { id: "t1", from: "loading", to: "retrying", event: "RETRY", kind: "normal" },
        { id: "t2", from: "retrying", to: "loading", event: "BACK", kind: "normal" },
        { id: "t3", from: "loading", to: "ready", event: "OK", kind: "normal" },
      ],
    }

    const cycleReport = verifyTemporalProperties(withCycle, [
      { kind: "af", id: "af-done", tag: "done" },
      { kind: "strongUntil", id: "busy-u-done", holdTag: "busy", targetTag: "done" },
    ])
    expect(cycleReport.ok).toBe(false)
    expect(cycleReport.findings[0]?.reason).toBe("cycle")
    expect(cycleReport.findings[0]?.cycle).toEqual(["loading", "retrying"])
    expect(cycleReport.findings[1]?.reason).toBe("cycle")

    const acyclic: Statechart = {
      id: "good-until",
      initial: "step1",
      nodes: [
        { id: "step1", kind: "atomic", tags: ["loading"] },
        { id: "step2", kind: "atomic", tags: ["loading"] },
        { id: "done", kind: "atomic", tags: ["complete"], isTerminal: true },
      ],
      transitions: [
        { id: "t1", from: "step1", to: "step2", event: "NEXT", kind: "normal" },
        { id: "t2", from: "step2", to: "done", event: "FINISH", kind: "normal" },
      ],
    }
    expect(
      verifyTemporalProperties(acyclic, [
        { kind: "af", id: "af-complete", tag: "complete" },
        { kind: "strongUntil", id: "loading-u-complete", holdTag: "loading", targetTag: "complete" },
      ]).ok
    ).toBe(true)

    const diff = diffStatecharts(acyclic, withCycle)
    expect(diff.equivalent).toBe(false)
    expect(diff.addedStates).toContain("loading")
  })
})

describe("P4 + P16a focus verifier", () => {
  test("detects modal focus trap, missing returnTarget, and Focus-Cliff on unmount", () => {
    const broken = verifyFocusGraph({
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
      unmounts: [{ id: "delete-row-1", unmountedNodeId: "row-1", currentlyFocusedId: "row-1-del", fallbackFocusId: "body", reason: "row deleted" }],
    })
    expect(broken.ok).toBe(false)
    expect(broken.trapSccs.length).toBe(1)
    expect(broken.findings.some((f) => f.code === "missing-return-target")).toBe(true)
    expect(broken.focusCliffs).toEqual(["delete-row-1"])

    const valid = verifyFocusGraph({
      initialFocusId: "open-btn",
      nodes: [
        { id: "open-btn", kind: "control" },
        { id: "dialog", kind: "dialog", returnTarget: "open-btn" },
        { id: "ok-btn", kind: "control", parent: "dialog" },
        { id: "cancel-btn", kind: "control", parent: "dialog" },
      ],
      edges: [
        { from: "open-btn", to: "ok-btn", kind: "open" },
        { from: "ok-btn", to: "cancel-btn", kind: "tab" },
        { from: "cancel-btn", to: "ok-btn", kind: "tab" },
        { from: "cancel-btn", to: "open-btn", kind: "escape" },
      ],
    })
    expect(valid.ok).toBe(true)

    expect(
      checkFocusCliffs(
        [{ id: "u1", unmountedNodeId: "modal", currentlyFocusedId: "save-btn", fallbackFocusId: "trigger" }],
        [
          { id: "trigger", kind: "control" },
          { id: "modal", kind: "modal" },
          { id: "save-btn", kind: "control", parent: "modal" },
        ]
      ).ok
    ).toBe(true)
  })
})

describe("P5 algebraic laws and currency guard", () => {
  test("verifies Undo/Redo, optimistic, collection conservation, validation/schema, CRDT, and safe currency", () => {
    const clean = checkAlgebraLaws({
      undoRedo: [
        {
          name: "counter",
          states: [0, 5],
          actions: [1, 3],
          apply: (s, a) => (s as number) + (a as number),
          undo: (s) => (s as number) - 1, // intentionally wrong for actions != 1; verify below separately
          redo: (s) => (s as number) + 1,
        },
      ],
    })
    expect(clean.ok).toBe(false)
    expect(clean.violations[0]?.law).toBe("undo-redo")

    expect(
      checkUndoRedoLaw({
        name: "stack",
        states: [{ stack: [0], cursor: 0 }],
        actions: [1, 2],
        apply: (s, a) => ({ stack: [...s.stack, a], cursor: s.cursor + 1 }),
        undo: (s) => ({ ...s, cursor: Math.max(0, s.cursor - 1) }),
        redo: (s) => ({ ...s, cursor: Math.min(s.stack.length - 1, s.cursor + 1) }),
        equals: (a, b) => a.stack[a.cursor] === b.stack[b.cursor],
      })
    ).toEqual([])

    expect(
      checkOptimisticLaw({
        name: "additive",
        states: [10],
        localOps: [2, -1],
        remoteOps: [5],
        apply: (s, op) => s + op,
        rollback: (s, op) => s - op,
      })
    ).toEqual([])

    expect(
      checkCollectionLaw({
        name: "bad-pagination",
        items: [{ id: "1" }, { id: "2" }, { id: "3" }],
        keyOf: (i) => i.id,
        filter: (xs) => xs,
        sort: (xs) => [...xs].sort((a, b) => a.id.localeCompare(b.id)),
        select: () => ["999"],
        paginate: (xs) => [xs.slice(0, 2)],
      }).map((v) => v.law)
    ).toEqual(["collection-selection", "collection-pagination"])

    expect(
      checkValidationSchemaLaw({
        name: "email",
        samples: ["a@b.co", "bad"],
        validate: (x) => x.includes("@"),
        schemaAccepts: (x) => x.length > 0,
      })[0]?.law
    ).toBe("validation-schema")

    expect(
      checkCrdtMergeLaw({
        name: "g-counter",
        replicas: [
          { a: 1, b: 0 },
          { a: 0, b: 2 },
          { a: 3, b: 1 },
        ],
        merge: (x, y) => ({ a: Math.max(x.a, y.a), b: Math.max(x.b, y.b) }),
      })
    ).toEqual([])

    expect(checkCurrencyValue(1999).ok).toBe(true)
    expect(checkCurrencyValue(19.99).ok).toBe(false)
    expect(checkCurrencyValue(900719925474099100n).ok).toBe(true)
    expect(checkCurrencyOperation(Number.MAX_SAFE_INTEGER, "add", 10).ok).toBe(false)
  })
})
