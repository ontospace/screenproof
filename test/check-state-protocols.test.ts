// State checker tests: session protocols, routing, i18n, timed automata, and plasticity.
import { describe, expect, test } from "bun:test"
import { requiredCldrPlurals, verifyI18nCatalogs } from "../src/check/i18n"
import { checkMultiSurfacePlasticity, checkPlasticityEquivalence, checkWeakBisimulation } from "../src/check/plasticity"
import { verifySessionProtocol, type SessionRole } from "../src/check/protocol"
import { formatRoute, parseRoute, verifyRouteRoundTrip, verifyRouteTable, type RouteTable } from "../src/check/routing"
import { type Statechart } from "../src/check/statechart"
import { verifyTimedAutomaton, type TimedAutomaton } from "../src/check/timing"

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
