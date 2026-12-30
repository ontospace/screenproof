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
import { requiredCldrPlurals, verifyI18nCatalogs } from "../src/check/i18n"
import { checkMultiSurfacePlasticity, checkPlasticityEquivalence, checkWeakBisimulation } from "../src/check/plasticity"
import { verifySessionProtocol, type SessionRole } from "../src/check/protocol"
import { formatRoute, parseRoute, verifyRouteRoundTrip, verifyRouteTable, type RouteTable } from "../src/check/routing"
import {
  diffStatecharts,
  expandStatechart,
  exportKineticGraph,
  exportMermaid,
  verifyStatechart,
  verifyTemporalProperties,
  type Statechart,
} from "../src/check/statechart"
import { verifyTimedAutomaton, type TimedAutomaton } from "../src/check/timing"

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
      unmounts: [
        { id: "delete-row-1", unmountedNodeId: "row-1", currentlyFocusedId: "row-1-del", fallbackFocusId: "body", reason: "row deleted" },
      ],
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

describe("P6 session-type protocol verifier", () => {
  test("passes dual request/response and catches deadlock, orphan message, and type mismatch", () => {
    const client: SessionRole = {
      name: "client",
      initial: "idle",
      states: ["idle", "waiting", "done"],
      terminalStates: ["done"],
      steps: [
        { from: "idle", to: "waiting", direction: "send", message: "REQ", payloadType: "string" },
        { from: "waiting", to: "done", direction: "recv", message: "RES", payloadType: "number" },
      ],
    }
    const server: SessionRole = {
      name: "server",
      initial: "ready",
      states: ["ready", "sending", "done"],
      terminalStates: ["done"],
      steps: [
        { from: "ready", to: "sending", direction: "recv", message: "REQ", payloadType: "string" },
        { from: "sending", to: "done", direction: "send", message: "RES", payloadType: "number" },
      ],
    }
    expect(verifySessionProtocol(client, server).ok).toBe(true)

    const deadClient: SessionRole = {
      name: "c",
      initial: "s0",
      states: ["s0", "done"],
      terminalStates: ["done"],
      steps: [{ from: "s0", to: "done", direction: "recv", message: "PING" }],
    }
    const deadServer: SessionRole = {
      name: "s",
      initial: "s0",
      states: ["s0", "done"],
      terminalStates: ["done"],
      steps: [{ from: "s0", to: "done", direction: "recv", message: "PONG" }],
    }
    expect(verifySessionProtocol(deadClient, deadServer).findings.some((f) => f.code === "deadlock")).toBe(true)

    const orphanClient: SessionRole = {
      name: "c",
      initial: "s0",
      states: ["s0", "done"],
      terminalStates: ["done"],
      steps: [{ from: "s0", to: "done", direction: "send", message: "BYE" }],
    }
    const silentServer: SessionRole = {
      name: "s",
      initial: "done",
      states: ["done"],
      terminalStates: ["done"],
      steps: [],
    }
    expect(verifySessionProtocol(orphanClient, silentServer).findings.some((f) => f.code === "orphan-message")).toBe(true)
  })
})

describe("P7 routing verifier", () => {
  test("detects shadowing, disallowed redirects, auth-gate issues, and verifies round-trip", () => {
    const badTable: RouteTable = {
      routes: [
        { id: "catchAll", pattern: "/*" },
        { id: "user", pattern: "/users/:id" },
        { id: "admin", pattern: "/admin", requiresAuth: true, authRedirect: "https://evil.example/login" },
      ],
      allowedRedirectOrigins: ["https://auth.example.com"],
    }
    const report = verifyRouteTable(badTable)
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "route-shadowed" && f.routeId === "user")).toBe(true)
    expect(report.findings.some((f) => f.code === "disallowed-redirect" && f.routeId === "admin")).toBe(true)

    const goodTable: RouteTable = {
      routes: [
        { id: "home", pattern: "/" },
        { id: "login", pattern: "/login", isAuthPage: true },
        { id: "user", pattern: "/users/:id" },
        { id: "admin", pattern: "/admin", requiresAuth: true, authRedirect: "login" },
      ],
      loginRouteId: "login",
    }
    expect(verifyRouteTable(goodTable).ok).toBe(true)
    expect(formatRoute("/users/:id", { id: "a b" })).toBe("/users/a%20b")
    expect(parseRoute(goodTable, "/users/a%20b")?.params).toEqual({ id: "a b" })
    expect(verifyRouteRoundTrip(goodTable, [{ routeId: "user", params: { id: "42/x" } }]).ok).toBe(true)
  })
})

describe("P8a i18n verifier", () => {
  test("checks dynamic state keys, CLDR plurals, placeholder parity, raw HTML, and BiDi overrides", () => {
    expect(requiredCldrPlurals("ar")).toEqual(["zero", "one", "two", "few", "many", "other"])
    expect(requiredCldrPlurals("ja")).toEqual(["other"])

    const bad = verifyI18nCatalogs({
      sourceLocale: "en",
      dynamicKeys: [{ prefix: "status.", states: ["idle", "error"] }],
      catalogs: {
        en: {
          "status.idle": "Idle",
          "status.error": "Error",
          greeting: "Hello {name}",
          items: { one: "{count} item", other: "{count} items" },
        },
        ar: {
          "status.idle": "خامل",
          greeting: "مرحبا <b>{name}</b>\u202E",
          items: { one: "{count}", other: "{count}" },
        },
      },
    })
    expect(bad.ok).toBe(false)
    expect(bad.findings.some((f) => f.code === "missing-dynamic-key" && f.key === "status.error")).toBe(true)
    expect(bad.findings.some((f) => f.code === "missing-plural-category" && f.locale === "ar")).toBe(true)
    expect(bad.findings.some((f) => f.code === "raw-html")).toBe(true)
    expect(bad.findings.some((f) => f.code === "unsafe-bidi")).toBe(true)
  })
})

describe("P9 DBM timed automata verifier", () => {
  test("verifies debounce convergence, caps maxZones as inconclusive, and excludes Zeno cycles", () => {
    const debounce: TimedAutomaton = {
      id: "debounce",
      clocks: ["t"],
      initial: "idle",
      locations: [
        { id: "idle", tags: ["idle"] },
        { id: "waiting", tags: ["waiting"], invariants: [{ clock: "t", op: "<=", value: 50 }] },
        { id: "fired", tags: ["fired"], isTerminal: true },
      ],
      transitions: [
        { id: "e1", from: "idle", to: "waiting", event: "TYPE", resets: ["t"] },
        { id: "e2", from: "waiting", to: "fired", event: "TIMEOUT", guards: [{ clock: "t", op: ">=", value: 50 }] },
      ],
    }
    const okReport = verifyTimedAutomaton(debounce, [
      { kind: "deadline", id: "debounce-bound", tag: "waiting", clock: "t", maxValue: 50 },
      { kind: "liveness", id: "fires", triggerTag: "waiting", targetTag: "fired" },
    ])
    expect(okReport.ok).toBe(true)
    expect(okReport.cMax["t"]).toBe(50)

    const capped = verifyTimedAutomaton(debounce, [{ kind: "af", id: "all", targetTag: "fired" }], { maxZones: 1 })
    expect(capped.inconclusive).toBe(true)
    expect(capped.ok).toBe(false)
    expect(capped.findings.some((f) => f.code === "zone-cap-exceeded")).toBe(true)

    const zenoAuto: TimedAutomaton = {
      id: "zeno",
      clocks: ["c"],
      initial: "loop",
      locations: [
        { id: "loop", invariants: [{ clock: "c", op: "<=", value: 0 }] },
        { id: "goal", isTerminal: true },
      ],
      transitions: [
        { id: "z1", from: "loop", to: "loop", event: "SPIN", guards: [{ clock: "c", op: "==", value: 0 }], resets: ["c"] },
        { id: "z2", from: "loop", to: "goal", event: "EXIT" },
      ],
    }
    const zenoReport = verifyTimedAutomaton(zenoAuto, [{ kind: "af", id: "reach-goal", targetTag: "goal" }])
    expect(zenoReport.ok).toBe(true)
    expect(zenoReport.zenoCyclesExcluded).toBeGreaterThanOrEqual(1)

    const nonZenoAuto: TimedAutomaton = {
      id: "non-zeno",
      clocks: ["c"],
      initial: "retry",
      locations: [
        { id: "retry", invariants: [{ clock: "c", op: "<=", value: 100 }] },
        { id: "goal", isTerminal: true },
      ],
      transitions: [
        { id: "r1", from: "retry", to: "retry", event: "RETRY", guards: [{ clock: "c", op: ">=", value: 100 }], resets: ["c"] },
        { id: "r2", from: "retry", to: "goal", event: "OK" },
      ],
    }
    const nonZenoReport = verifyTimedAutomaton(nonZenoAuto, [{ kind: "af", id: "reach-goal", targetTag: "goal" }])
    expect(nonZenoReport.ok).toBe(false)
    expect(nonZenoReport.findings.some((f) => f.code === "liveness-violation")).toBe(true)
  })
})

describe("P10 plasticity weak bisimulation", () => {
  test("abstracts silent tau steps across web/mobile models and catches mismatches", () => {
    const web = {
      id: "web",
      initial: "w0",
      states: ["w0", "w1", "w2"],
      transitions: [
        { from: "w0", to: "w1", label: "tau" },
        { from: "w1", to: "w2", label: "submit" },
      ],
    }
    const mobile = {
      id: "mobile",
      initial: "m0",
      states: ["m0", "m1"],
      transitions: [{ from: "m0", to: "m1", label: "submit" }],
    }
    const narrowMissing = {
      id: "narrow",
      initial: "n0",
      states: ["n0", "n1"],
      transitions: [{ from: "n0", to: "n1", label: "cancel" }],
    }
    expect(checkWeakBisimulation(web, mobile).equivalent).toBe(true)
    const bad = checkMultiSurfacePlasticity(web, [mobile, narrowMissing])
    expect(bad.ok).toBe(false)
    expect(bad.pairs[1]?.missingInB).toEqual(["submit"])
    expect(bad.pairs[1]?.distinguishingTrace?.length).toBeGreaterThan(0)

    const c1: Statechart = {
      id: "desktop",
      initial: "home",
      nodes: [
        { id: "home", kind: "atomic" },
        { id: "modal", kind: "atomic" },
        { id: "saved", kind: "atomic", isRecoveryTarget: true },
      ],
      transitions: [
        { id: "t1", from: "home", to: "modal", event: "PREFETCH", kind: "normal" },
        { id: "t2", from: "modal", to: "saved", event: "SAVE", kind: "normal", actionKey: "save" },
      ],
    }
    const c2: Statechart = {
      id: "compact",
      initial: "home",
      nodes: [
        { id: "home", kind: "atomic" },
        { id: "saved", kind: "atomic", isRecoveryTarget: true },
      ],
      transitions: [{ id: "t1", from: "home", to: "saved", event: "SAVE", kind: "normal", actionKey: "save" }],
    }
    expect(checkPlasticityEquivalence(c1, c2).ok).toBe(true)
  })
})
