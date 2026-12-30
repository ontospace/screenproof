import { describe, expect, test } from "bun:test"
import type { UiMachineModule } from "../src"
import {
  CounterexampleError,
  DroppedReplyError,
  InjectedStatusError,
  StorageQuotaError,
  checkInvariantStrength,
  createFaultClock,
  createFaultStorage,
  createFaultTransport,
  createFaultWebSocket,
  decodeReplayToken,
  encodeReplayToken,
  expectAgentPolicy,
  expectAlgebra,
  expectCompliance,
  expectContrast,
  expectFocusGraph,
  expectHeaders,
  expectI18n,
  expectLayout,
  expectLens,
  expectMachine,
  expectPage,
  expectProtocol,
  expectRoutes,
  expectSignals,
  expectStatechart,
  expectStream,
  expectView,
  exploreRaces,
  fuzzUiMachine,
  generateBoundaryValues,
  generateBoundaryWitnesses,
} from "../src/testing"

type CounterState = { count: number; max: number }
type CounterMsg = { type: "inc" } | { type: "dec" } | { type: "noop" } | { type: "reset" }

const buggyCounter: UiMachineModule<CounterState, CounterMsg> = {
  init: () => ({ count: 0, max: 2 }),
  update: (state, msg) => {
    if (msg.type === "inc") return { state: { ...state, count: state.count + 1 } }
    if (msg.type === "dec") return { state: { ...state, count: Math.max(0, state.count - 1) } }
    if (msg.type === "reset") return { state: { ...state, count: 0 } }
    return { state }
  },
  invariant: (state) => state.count >= 0 && state.count <= state.max,
}

const goodCounter: UiMachineModule<CounterState, CounterMsg> = {
  init: () => ({ count: 0, max: 3 }),
  update: (state, msg) => {
    if (msg.type === "inc") return { state: { ...state, count: Math.min(state.max, state.count + 1) } }
    if (msg.type === "dec") return { state: { ...state, count: Math.max(0, state.count - 1) } }
    if (msg.type === "reset") return { state: { ...state, count: 0 } }
    return { state }
  },
  invariant: (state) => state.count >= 0 && state.count <= state.max,
}

describe("fuzzer, delta-shrinking, and sp1 replay tokens", () => {
  test("encodeReplayToken and decodeReplayToken round-trip Unicode payloads", () => {
    const token = encodeReplayToken({
      v: 1,
      kind: "fuzz",
      seed: 99,
      runs: 50,
      maxSteps: 10,
      messages: [{ type: "note", text: "مرحبا 🚀 café" }],
    })
    expect(token.startsWith("sp1_")).toBe(true)
    const decoded = decodeReplayToken(token)
    expect(decoded.seed).toBe(99)
    expect(decoded.kind).toBe("fuzz")
    expect(decoded.messages).toEqual([{ type: "note", text: "مرحبا 🚀 café" }])
    expect(() => decodeReplayToken("bad_token")).toThrow()
  })

  test("fuzzUiMachine delta-shrinks, emits deterministic sp1 replay token, and supports --twice", () => {
    const gens = [
      () => ({ type: "inc" as const }),
      () => ({ type: "dec" as const }),
      () => ({ type: "noop" as const }),
      () => ({ type: "reset" as const }),
    ]
    const first = fuzzUiMachine(buggyCounter, gens, { runs: 200, maxSteps: 30, seed: 42, twice: true })
    expect(first.ok).toBe(false)
    expect(first.reproducible).toBe(true)
    expect(first.replayToken?.startsWith("sp1_")).toBe(true)
    expect(first.failure?.shrunkMessages).toEqual([{ type: "inc" }, { type: "inc" }, { type: "inc" }])

    const replayed = fuzzUiMachine(buggyCounter, gens, { replayToken: first.replayToken })
    expect(replayed.ok).toBe(false)
    expect(replayed.failure?.shrunkMessages).toEqual([{ type: "inc" }, { type: "inc" }, { type: "inc" }])
  })

  test("fuzzUiMachine flags non-deterministic machines when twice is enabled", () => {
    let calls = 0
    const flaky: UiMachineModule<{ count: number }, { type: "inc" }> = {
      init: () => ({ count: 0 }),
      update: (state) => {
        calls += 1
        return { state: { count: calls % 3 === 0 ? 10 : state.count + 1 } }
      },
      invariant: (state) => state.count < 5,
    }
    const report = fuzzUiMachine(flaky, [() => ({ type: "inc" as const })], { runs: 20, maxSteps: 6, seed: 11, twice: true })
    expect(report.ok).toBe(false)
    expect(report.reproducible).toBe(false)
  })
})

describe("bounded DPOR async race explorer", () => {
  test("catches planted HTTP x Timer race and replays via sp1 token", () => {
    type SyncState = { savedVersion: number; staleOverwrite: boolean; draft: string }
    const report = exploreRaces<SyncState>({
      init: () => ({ savedVersion: 0, staleOverwrite: false, draft: "v1" }),
      operations: [
        {
          id: "http-save",
          channel: "http",
          label: "HTTP commit v2",
          reads: ["draft"],
          writes: ["savedVersion", "draft"],
          apply: (s) => ({ savedVersion: 2, staleOverwrite: s.savedVersion === 1, draft: "v2" }),
        },
        {
          id: "timer-autosave",
          channel: "timer",
          label: "Timer autosave v1",
          reads: ["draft"],
          writes: ["savedVersion"],
          apply: (s) => ({
            ...s,
            savedVersion: s.savedVersion === 2 ? 1 : 1,
            staleOverwrite: s.savedVersion === 2,
          }),
        },
        {
          id: "ws-ping",
          channel: "ws",
          label: "WS heartbeat",
          reads: ["heartbeat"],
          writes: ["heartbeat"],
          apply: (s) => s,
        },
      ],
      invariant: (s) => !s.staleOverwrite,
      maxDepth: 5,
      maxInterleavings: 100,
      maxConcurrency: 4,
      seed: 7,
    })

    expect(report.status).toBe("violated")
    expect(report.replayToken?.startsWith("sp1_")).toBe(true)
    expect(report.trace?.some((t) => t.channel === "http")).toBe(true)
    expect(report.trace?.some((t) => t.channel === "timer")).toBe(true)

    const replay = exploreRaces<SyncState>({
      init: () => ({ savedVersion: 0, staleOverwrite: false, draft: "v1" }),
      operations: [
        {
          id: "http-save",
          channel: "http",
          reads: ["draft"],
          writes: ["savedVersion", "draft"],
          apply: (s) => ({ savedVersion: 2, staleOverwrite: s.savedVersion === 1, draft: "v2" }),
        },
        {
          id: "timer-autosave",
          channel: "timer",
          reads: ["draft"],
          writes: ["savedVersion"],
          apply: (s) => ({
            ...s,
            savedVersion: 1,
            staleOverwrite: s.savedVersion === 2,
          }),
        },
        {
          id: "ws-ping",
          channel: "ws",
          reads: ["heartbeat"],
          writes: ["heartbeat"],
          apply: (s) => s,
        },
      ],
      invariant: (s) => !s.staleOverwrite,
      replayToken: report.replayToken,
    })
    expect(replay.status).toBe("violated")
  })

  test("reduces independent operations via DPOR and returns inconclusive at cap", () => {
    const indep = exploreRaces({
      init: () => ({ a: 0, b: 0, c: 0 }),
      operations: [
        { id: "http-a", channel: "http", writes: ["a"], apply: (s) => ({ ...s, a: 1 }) },
        { id: "ws-b", channel: "ws", writes: ["b"], apply: (s) => ({ ...s, b: 1 }) },
        { id: "tab-c", channel: "tab", writes: ["c"], apply: (s) => ({ ...s, c: 1 }) },
      ],
      invariant: () => true,
      maxDepth: 5,
      maxInterleavings: 50,
      maxConcurrency: 4,
    })
    expect(indep.status).toBe("ok")
    expect(indep.explored).toBe(1)
    expect(indep.pruned).toBeGreaterThan(0)

    const depthCapped = exploreRaces({
      init: () => ({ n: 0 }),
      operations: [
        { id: "op1", channel: "http", writes: ["n"], apply: (s) => ({ n: s.n + 1 }) },
        { id: "op2", channel: "timer", writes: ["n"], apply: (s) => ({ n: s.n + 2 }) },
        { id: "op3", channel: "tab", writes: ["n"], apply: (s) => ({ n: s.n + 3 }) },
      ],
      invariant: () => true,
      maxDepth: 1,
      maxInterleavings: 50,
      maxConcurrency: 4,
    })
    expect(depthCapped.status).toBe("inconclusive")
    expect(depthCapped.capHit).toBe("maxDepth")

    const concCapped = exploreRaces({
      init: () => ({ n: 0 }),
      operations: [
        { id: "op1", channel: "http", writes: ["n"], apply: (s) => ({ n: s.n + 1 }) },
        { id: "op2", channel: "ws", writes: ["n"], apply: (s) => ({ n: s.n + 2 }) },
      ],
      invariant: () => true,
      maxDepth: 4,
      maxInterleavings: 50,
      maxConcurrency: 1,
    })
    expect(concCapped.status).toBe("inconclusive")
    expect(concCapped.capHit).toBe("maxConcurrency")
  })
})

describe("fault doubles", () => {
  test("FaultTransport supports seeded probabilistic failures alongside explicit faults", async () => {
    const t = createFaultTransport(
      { send: async (x: string) => `ok:${x}` },
      [],
      { seed: 7, failRate: 1, failStatus: 502 }
    )
    await expect(t.send("ping")).rejects.toBeInstanceOf(InjectedStatusError)

    const d = createFaultTransport(
      { send: async (x: string) => `ok:${x}` },
      [{ kind: "dropReplyAfterCommit", onCall: 1 }],
      { seed: 7 }
    )
    await expect(d.send("ping")).rejects.toBeInstanceOf(DroppedReplyError)
  })

  test("FaultWebSocket handles connect, dropNext, duplicate, closeOnSend, and reconnect", () => {
    const received: string[] = []
    const closed: number[] = []
    const ws = createFaultWebSocket({ seed: 5, duplicateRate: 1, closeOnSend: 3, closeCode: 1006 })
    ws.onMessage((msg) => received.push(msg))
    ws.onClose((code) => closed.push(code))

    ws.connect()
    expect(ws.readyState()).toBe("open")
    ws.dropNext(1)
    ws.receive("dropped")
    expect(received).toEqual([])

    ws.receive("hello")
    expect(received).toEqual(["hello", "hello"])

    ws.send("a")
    ws.send("b")
    ws.send("c")
    expect(ws.readyState()).toBe("closed")
    expect(closed).toEqual([1006])

    ws.reconnect()
    expect(ws.readyState()).toBe("open")
  })

  test("FaultStorage enforces quotaBytes, failOnWrite, and seeded dropWriteRate", () => {
    const s = createFaultStorage({ quotaBytes: 6, seed: 3 })
    s.setItem("ab", "12")
    expect(s.getItem("ab")).toBe("12")
    expect(() => s.setItem("cd", "345")).toThrow(StorageQuotaError)

    const dropStorage = createFaultStorage({ dropWriteRate: 1, seed: 3 })
    dropStorage.setItem("k", "v")
    expect(dropStorage.getItem("k")).toBeNull()
    expect(dropStorage.events.some((e) => e.kind === "drop")).toBe(true)

    const failStorage = createFaultStorage({ failOnWrite: 1 })
    expect(() => failStorage.setItem("k", "v")).toThrow(StorageQuotaError)
  })

  test("FaultClock advances virtual time deterministically with jitter and intervals", () => {
    const clockA = createFaultClock({ startMs: 100, seed: 42, jitterMs: 5 })
    const clockB = createFaultClock({ startMs: 100, seed: 42, jitterMs: 5 })
    const firesA: number[] = []
    const firesB: number[] = []

    clockA.setTimeout(() => firesA.push(clockA.now()), 10)
    clockB.setTimeout(() => firesB.push(clockB.now()), 10)
    clockA.tick(50)
    clockB.tick(50)
    expect(firesA).toEqual(firesB)

    let ticks = 0
    const id = clockA.setInterval(() => {
      ticks += 1
    }, 20)
    clockA.tick(70)
    expect(ticks).toBeGreaterThanOrEqual(2)
    clockA.clearInterval(id)
    const beforeJump = clockA.now()
    clockA.jump(500)
    expect(clockA.now()).toBe(beforeJump + 500)
  })
})

describe("boundary witnesses and invariant strength", () => {
  test("generateBoundaryWitnesses produces canonical boundaries and machine witnesses", () => {
    const boundaries = generateBoundaryWitnesses({ maxLength: 32 })
    const categories = new Set(boundaries.map((b) => b.category))
    expect(categories.has("empty")).toBe(true)
    expect(categories.has("singleton")).toBe(true)
    expect(categories.has("max-length")).toBe(true)
    expect(categories.has("unicode-rtl")).toBe(true)
    expect(categories.has("safe-integer")).toBe(true)

    expect(generateBoundaryValues({ maxLength: 16 }).some((w) => typeof w.value === "string" && w.value.length === 16)).toBe(true)

    const machineWitnesses = generateBoundaryWitnesses(goodCounter, [{ label: "inc", message: { type: "inc" } }])
    expect(machineWitnesses.length).toBe(1)
    expect(machineWitnesses[0]?.after.count).toBe(1)
  })

  test("checkInvariantStrength flags vacuous invariants and accepts real invariants", () => {
    const vacuous: UiMachineModule<CounterState, CounterMsg> = {
      ...goodCounter,
      invariant: () => true,
    }
    const weakReport = checkInvariantStrength(vacuous)
    expect(weakReport.strong).toBe(false)
    expect(weakReport.vacuous).toBe(true)

    const tautologyReport = checkInvariantStrength(goodCounter, {
      source: "export const invariant = (s: CounterState): boolean => true",
    })
    expect(tautologyReport.isTautology).toBe(true)
    expect(tautologyReport.vacuous).toBe(true)

    const strongReport = checkInvariantStrength(goodCounter)
    expect(strongReport.strong).toBe(true)
    expect(strongReport.vacuous).toBe(false)
    expect(strongReport.perturbationsRejected).toBeGreaterThan(0)
  })
})

describe("assertion matchers", () => {
  test("all 17 matchers pass on valid inputs and throw CounterexampleError on failures", () => {
    const gens = [() => ({ type: "inc" as const }), () => ({ type: "dec" as const })]
    expect(expectMachine(goodCounter, gens, { runs: 20, maxSteps: 10, seed: 1 }).ok).toBe(true)
    expect(() => expectMachine(buggyCounter, gens, { runs: 50, maxSteps: 10, seed: 1 })).toThrow(CounterexampleError)

    expect(expectStatechart({ ok: true }).ok).toBe(true)
    expect(() => expectStatechart({ ok: false, deadEndNodes: ["stuck"] })).toThrow(CounterexampleError)

    expect(expectLayout({ ok: true }).ok).toBe(true)
    expect(() => expectLayout({ ok: false, issues: ["overlap"] })).toThrow(CounterexampleError)

    expect(
      expectView((s: string) => ({ text: s, controls: ["Retry"], roles: ["status"] }), { empty: "empty", refused: "refused" }).ok
    ).toBe(true)
    expect(() =>
      expectView(() => ({ text: "same", controls: [], roles: [] }), { empty: "empty", refused: "refused" })
    ).toThrow(CounterexampleError)

    expect(expectFocusGraph({ ok: true }).ok).toBe(true)
    expect(() => expectFocusGraph({ ok: false, traps: ["modal"] })).toThrow(CounterexampleError)

    expect(expectAlgebra({ ok: true }).ok).toBe(true)
    expect(() => expectAlgebra({ ok: false, law: "idempotence", counterexample: "x" })).toThrow(CounterexampleError)

    expect(expectProtocol({ ok: true }).ok).toBe(true)
    expect(() => expectProtocol({ ok: false, trace: ["send", "drop"] })).toThrow(CounterexampleError)

    expect(expectRoutes({ ok: true }).ok).toBe(true)
    expect(() => expectRoutes({ ok: false, issues: ["/missing"] })).toThrow(CounterexampleError)

    expect(expectI18n({ ok: true }).ok).toBe(true)
    expect(() => expectI18n({ ok: false, issues: ["missing:save"] })).toThrow(CounterexampleError)

    expect(expectContrast({ ratio: 7.0 })).toEqual({ ratio: 7.0 })
    expect(() => expectContrast({ ratio: 2.1, label: "muted text" })).toThrow(CounterexampleError)

    expect(expectCompliance({ ok: true }).ok).toBe(true)
    expect(() => expectCompliance({ ok: false, violations: ["WCAG-2.4.7"] })).toThrow(CounterexampleError)

    expectHeaders({
      "content-security-policy": "default-src 'self'",
      "x-content-type-options": "nosniff",
      "strict-transport-security": "max-age=31536000",
    })
    expect(() => expectHeaders({ "x-content-type-options": "nosniff" })).toThrow(CounterexampleError)

    expect(expectSignals({ ok: true }).ok).toBe(true)
    expect(() => expectSignals({ ok: false, issues: ["leak"] })).toThrow(CounterexampleError)

    expect(expectStream({ ok: true }).ok).toBe(true)
    expect(() => expectStream({ ok: false, violations: ["out-of-order"] })).toThrow(CounterexampleError)

    expect(expectLens({ ok: true }).ok).toBe(true)
    expect(() => expectLens({ ok: false, failedLaw: "put-get", counterexample: 42 })).toThrow(CounterexampleError)

    expect(expectAgentPolicy({ ok: true }).ok).toBe(true)
    expect(() => expectAgentPolicy({ ok: false, violations: ["delete-all"] })).toThrow(CounterexampleError)

    expect(expectPage({ ok: true, layout: { ok: true }, contrast: { ratio: 5.0 } }).ok).toBe(true)
    expect(() => expectPage({ ok: true, contrast: { ratio: 1.5 } })).toThrow(CounterexampleError)
  })
})
