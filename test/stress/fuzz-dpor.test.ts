// lemmascript-exempt(test-harness): Stress tests for deterministic 10k-step fuzzing, replay tokens, and seeded DPOR race exploration.
import { describe, expect, test } from "bun:test"
import type { UiMachineModule } from "../../src/machine"
import { decodeReplayToken, encodeReplayToken, exploreRaces, fuzzUiMachine, type MessageGenerator, type RaceOperation } from "../../src/testing/index"

interface CartState {
  readonly items: number
  readonly maxItems: number
  readonly discountPct: number
  readonly couponsUsed: number
  readonly totalCents: number
}

type CartMsg =
  | { readonly kind: "add"; readonly qty: number; readonly unitCents: number }
  | { readonly kind: "remove"; readonly qty: number }
  | { readonly kind: "applyCoupon"; readonly pct: number }
  | { readonly kind: "clear" }

const clamp = (value: number, min: number, max: number): number => (value < min ? min : value > max ? max : value)

const SAFE_CART_MACHINE: UiMachineModule<CartState, CartMsg> = {
  init: () => ({ items: 0, maxItems: 25, discountPct: 0, couponsUsed: 0, totalCents: 0 }),
  update: (state, msg) => {
    switch (msg.kind) {
      case "add": {
        const added = clamp(msg.qty, 0, state.maxItems - state.items)
        const nextItems = state.items + added
        return { state: { ...state, items: nextItems, totalCents: state.totalCents + added * Math.max(0, msg.unitCents) } }
      }
      case "remove": {
        const removed = clamp(msg.qty, 0, state.items)
        const nextItems = state.items - removed
        return { state: { ...state, items: nextItems, totalCents: nextItems === 0 ? 0 : state.totalCents } }
      }
      case "applyCoupon": {
        if (state.couponsUsed >= 1) return { state }
        const pct = clamp(msg.pct, 0, 50)
        return { state: { ...state, discountPct: pct, couponsUsed: state.couponsUsed + 1 } }
      }
      case "clear":
        return { state: { ...state, items: 0, discountPct: 0, couponsUsed: 0, totalCents: 0 } }
    }
  },
  invariant: (state) => state.items >= 0 && state.items <= state.maxItems && state.discountPct >= 0 && state.discountPct <= 50 && state.couponsUsed <= 1 && state.totalCents >= 0,
}

const BUGGY_CART_MACHINE: UiMachineModule<CartState, CartMsg> = {
  ...SAFE_CART_MACHINE,
  update: (state, msg) => {
    if (msg.kind === "applyCoupon" && state.items >= 3) {
      // Planted bug: stacks coupon discount past 50% without checking couponsUsed.
      return { state: { ...state, discountPct: state.discountPct + msg.pct, couponsUsed: state.couponsUsed + 1 } }
    }
    return SAFE_CART_MACHINE.update(state, msg)
  },
}

const CART_GENERATORS: readonly MessageGenerator<CartMsg>[] = [
  (nextInt) => ({ kind: "add", qty: nextInt(5) + 1, unitCents: (nextInt(20) + 1) * 100 }),
  (nextInt) => ({ kind: "remove", qty: nextInt(4) + 1 }),
  (nextInt) => ({ kind: "applyCoupon", pct: (nextInt(4) + 1) * 10 }),
  () => ({ kind: "clear" }),
]

interface AsyncRaceState {
  readonly draftVersion: number
  readonly draftText: string
  readonly theme: string
  readonly analyticsCount: number
  readonly timerTicks: number
  readonly toastOpen: boolean
}

const makeIndependentOps = (): readonly RaceOperation<AsyncRaceState>[] => [
  {
    id: "http_analytics",
    channel: "http",
    label: "http:analytics",
    reads: ["analytics"],
    writes: ["analytics"],
    apply: (s) => ({ ...s, analyticsCount: s.analyticsCount + 1 }),
  },
  {
    id: "ws_theme",
    channel: "ws",
    label: "ws:theme",
    reads: ["theme"],
    writes: ["theme"],
    apply: (s) => ({ ...s, theme: s.theme === "light" ? "dark" : "light" }),
  },
  {
    id: "timer_tick",
    channel: "timer",
    label: "timer:tick",
    reads: ["timer"],
    writes: ["timer"],
    apply: (s) => ({ ...s, timerTicks: s.timerTicks + 1 }),
  },
  {
    id: "tab_toast",
    channel: "tab",
    label: "tab:toast",
    reads: ["toast"],
    writes: ["toast"],
    apply: (s) => ({ ...s, toastOpen: !s.toastOpen }),
  },
]

const makeStaleWriteOps = (): readonly RaceOperation<AsyncRaceState>[] => [
  {
    id: "ws_newer_draft",
    channel: "ws",
    label: "ws:draft-v2",
    reads: ["draft"],
    writes: ["draft"],
    apply: (s) => ({ ...s, draftVersion: 2, draftText: "server-v2" }),
  },
  {
    id: "http_stale_draft",
    channel: "http",
    label: "http:draft-v1-stale",
    reads: ["draft"],
    writes: ["draft"],
    // Planted race bug: overwrites draft unconditionally even if a newer version arrived.
    apply: (s) => ({ ...s, draftVersion: 1, draftText: "stale-v1" }),
  },
  {
    id: "timer_heartbeat",
    channel: "timer",
    label: "timer:heartbeat",
    reads: ["timer"],
    writes: ["timer"],
    apply: (s) => ({ ...s, timerTicks: s.timerTicks + 1 }),
  },
  {
    id: "tab_sync_theme",
    channel: "tab",
    label: "tab:theme",
    reads: ["theme"],
    writes: ["theme"],
    apply: (s) => ({ ...s, theme: "dark" }),
  },
]

const makeInitialRaceState = (): AsyncRaceState => ({
  draftVersion: 0,
  draftText: "",
  theme: "light",
  analyticsCount: 0,
  timerTicks: 0,
  toastOpen: false,
})

describe("stress: deterministic 10k-step fuzzer and replay tokens", () => {
  test("10,000+ step deterministic fuzzUiMachine run with twice: true is reproducible", () => {
    const first = fuzzUiMachine(SAFE_CART_MACHINE, CART_GENERATORS, {
      runs: 400,
      maxSteps: 60,
      seed: 20261230,
      twice: true,
    })
    const second = fuzzUiMachine(SAFE_CART_MACHINE, CART_GENERATORS, {
      runs: 400,
      maxSteps: 60,
      seed: 20261230,
      twice: true,
    })

    expect(first.ok).toBe(true)
    expect(first.reproducible).toBe(true)
    expect(first.runs).toBe(400)
    expect(first.steps).toBeGreaterThanOrEqual(10_000)
    expect(second).toEqual(first)
  })

  test("fuzz failure shrinks, validates twice: true, and round-trips through decodeReplayToken", () => {
    const report = fuzzUiMachine(BUGGY_CART_MACHINE, CART_GENERATORS, {
      runs: 500,
      maxSteps: 40,
      seed: 1337,
      twice: true,
    })

    expect(report.ok).toBe(false)
    expect(report.reproducible).toBe(true)
    expect(report.replayToken).toBeDefined()
    expect(report.replayToken?.startsWith("sp1_")).toBe(true)
    expect(report.failure).toBeDefined()
    expect(report.failure?.shrunkMessages.length).toBeGreaterThan(0)
    expect(report.failure?.shrunkMessages.length).toBeLessThanOrEqual(report.failure?.originalLength ?? 0)

    const token = report.replayToken ?? ""
    const decoded = decodeReplayToken(token)
    expect(decoded.v).toBe(1)
    expect(decoded.kind).toBe("fuzz")
    expect(decoded.seed).toBe(1337)
    expect(decoded.messages).toHaveLength(report.failure?.shrunkMessages.length ?? -1)

    const reEncoded = encodeReplayToken(decoded)
    expect(decodeReplayToken(reEncoded)).toEqual(decoded)

    const replayed = fuzzUiMachine(BUGGY_CART_MACHINE, CART_GENERATORS, { replayToken: token, twice: true })
    expect(replayed.ok).toBe(false)
    expect(replayed.reproducible).toBe(true)
    expect(replayed.failure?.shrunkMessages).toEqual(report.failure?.shrunkMessages)
  })
})

describe("stress: seeded DPOR async race explorer", () => {
  test("independent ops across http/ws/timer/tab are pruned deterministically", () => {
    const ops = makeIndependentOps()
    const runA = exploreRaces({
      init: makeInitialRaceState,
      operations: ops,
      invariant: (s) => s.analyticsCount <= 1 && s.timerTicks <= 1,
      seed: 4242,
      maxDepth: 6,
      maxInterleavings: 500,
      maxConcurrency: 4,
    })
    const runB = exploreRaces({
      init: makeInitialRaceState,
      operations: ops,
      invariant: (s) => s.analyticsCount <= 1 && s.timerTicks <= 1,
      seed: 4242,
      maxDepth: 6,
      maxInterleavings: 500,
      maxConcurrency: 4,
    })

    expect(runA.status).toBe("ok")
    expect(runA.pruned).toBeGreaterThan(0)
    expect(runA.explored).toBeLessThan(24)
    expect(runB).toEqual(runA)
  })

  test("detects stale HTTP overwriting newer WS draft and round-trips race replay token", () => {
    const ops = makeStaleWriteOps()
    let maxSeen = 0
    const report = exploreRaces({
      init: makeInitialRaceState,
      operations: ops,
      invariant: (s) => {
        if (s.draftVersion > maxSeen) maxSeen = s.draftVersion
        return s.draftVersion === 0 || s.draftVersion >= maxSeen
      },
      seed: 9001,
      maxDepth: 6,
      maxInterleavings: 100,
      maxConcurrency: 4,
    })

    expect(report.status).toBe("violated")
    expect(report.replayToken).toBeDefined()
    expect(report.replayToken?.startsWith("sp1_")).toBe(true)

    const token = report.replayToken ?? ""
    const decoded = decodeReplayToken(token)
    expect(decoded.kind).toBe("race")
    expect(decoded.trace?.length).toBeGreaterThan(0)

    let replayMax = 0
    const replayed = exploreRaces({
      init: makeInitialRaceState,
      operations: ops,
      invariant: (s) => {
        if (s.draftVersion > replayMax) replayMax = s.draftVersion
        return s.draftVersion === 0 || s.draftVersion >= replayMax
      },
      replayToken: token,
    })
    expect(replayed.status).toBe("violated")
    expect(replayed.explored).toBe(1)
  })

  test("reports inconclusive cleanly for maxDepth and maxConcurrency caps", () => {
    const conflictingOps: RaceOperation<{ readonly log: readonly string[] }>[] = Array.from({ length: 5 }, (_, i) => ({
      id: `op_${i}`,
      channel: (["http", "ws", "timer", "tab", "http"] as const)[i] ?? "http",
      reads: ["shared"],
      writes: ["shared"],
      apply: (s) => ({ log: [...s.log, `op_${i}`] }),
    }))

    const byDepth = exploreRaces({
      init: () => ({ log: [] }),
      operations: conflictingOps,
      invariant: () => true,
      maxInterleavings: 500,
      maxDepth: 2,
      maxConcurrency: 5,
      seed: 7,
    })
    expect(byDepth.status).toBe("inconclusive")
    expect(byDepth.capHit).toBe("maxDepth")
    expect(byDepth.reason).toContain("maxDepth")

    const byConcurrency = exploreRaces({
      init: () => ({ log: [] }),
      operations: conflictingOps,
      invariant: () => true,
      maxInterleavings: 500,
      maxDepth: 5,
      maxConcurrency: 2,
      seed: 7,
    })
    expect(byConcurrency.status).toBe("inconclusive")
    expect(byConcurrency.capHit).toBe("maxConcurrency")
    expect(byConcurrency.reason).toContain("maxConcurrency")
  })

  // Known src/ bug: src/testing/race-explorer.ts:242-261 checks frame.executedIds[last] (previous frame's op)
  // and adds pickedOp to the current frame's backtrack set (already in done), then breaks.
  // On 5 mutually conflicting ops, exploreRaces stops at explored=1 instead of backtracking to hit maxInterleavings.
  test.failing("BUG src/testing/race-explorer.ts:242: conflicting ops must backtrack and hit maxInterleavings cap", () => {
    const conflictingOps: RaceOperation<{ readonly log: readonly string[] }>[] = Array.from({ length: 5 }, (_, i) => ({
      id: `op_${i}`,
      channel: (["http", "ws", "timer", "tab", "http"] as const)[i] ?? "http",
      reads: ["shared"],
      writes: ["shared"],
      apply: (s) => ({ log: [...s.log, `op_${i}`] }),
    }))

    const byInterleavings = exploreRaces({
      init: () => ({ log: [] }),
      operations: conflictingOps,
      invariant: () => true,
      maxInterleavings: 3,
      maxDepth: 5,
      maxConcurrency: 5,
      seed: 7,
    })
    expect(byInterleavings.status).toBe("inconclusive")
    expect(byInterleavings.capHit).toBe("maxInterleavings")
    expect(byInterleavings.reason).toContain("maxInterleavings")
  })
})
