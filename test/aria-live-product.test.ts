import { test, expect } from "bun:test"
import { verifyAriaLiveTrace, verifyAriaLiveAutomaton as explore, type AriaLiveTransition } from "../src/check/aria-live"
const graph = (edges: AriaLiveTransition[]) => ({ initial: "0", states: [...new Set(["0", ...edges.flatMap((e) => [e.from, e.to])])], transitions: edges })
const cycle = (dtMs: number, delay = 0) =>
  graph([
    { from: "0", to: "M", event: "mount" },
    { from: "M", to: "R", event: "tick", dtMs: delay },
    { from: "R", to: "R", event: "announce", dtMs },
  ])
test("a clock tick has its stated duration, and zero-delay cycles reach the actual storm threshold", () => {
  const immediate = explore(cycle(0), "toast")
  expect(immediate.findings.find((f) => f.code === "announce-on-mount-tick")?.path).toEqual([0, 1, 2])
  expect(immediate.findings.find((f) => f.code === "rate-limit-storm")?.path).toEqual([0, 1, 2, 2, 2, 2])
  expect(immediate.checkedEvents).toBeLessThan(10)
  expect(explore(cycle(0, 16), "toast").findings.map((x) => x.code)).toEqual(["rate-limit-storm"])
  const late = explore(cycle(1, 16), "toast", { maxAnnouncementsPerWindow: 33 })
  expect(late.findings[0]?.path).toHaveLength(36)
  expect(late.findings[0]?.timeMs).toBe(50)
  expect(explore(cycle(10, 16), "toast", {}, { maxStates: 2 })).toMatchObject({ ok: false, proofLevel: "unverified", inconclusive: true })
})
test("other regions advance time and share a global assertive rate budget", () => {
  const flow = graph([
    { from: "0", to: "1", event: "mount", regionId: "a", politeness: "assertive" },
    { from: "1", to: "2", event: "mount", dtMs: 16, regionId: "b", politeness: "assertive" },
    { from: "2", to: "3", event: "announce", regionId: "a" },
    { from: "3", to: "4", event: "announce", regionId: "b", dtMs: 16 },
    { from: "4", to: "5", event: "announce", regionId: "a", dtMs: 10 },
    { from: "5", to: "6", event: "unmount", regionId: "a", dtMs: 49 },
    { from: "6", to: "7", event: "announce", regionId: "a", dtMs: 1000 },
  ])
  const result = explore(flow, "a")
  expect(result.findings.map((f) => f.code)).toEqual(["assertive-storm", "unmount-before-persist", "announce-after-unmount"])
  expect(result.maxWindowCount).toBe(2)
  expect(result.maxAssertiveWindowCount).toBe(3)
  expect(explore(flow, "b").findings.map((f) => f.code)).toEqual(["assertive-storm"])
})
test("fractional times use exact decimal thresholds and open left windows", () => {
  const policy = { minPreMountLeadMs: 0.3, windowMs: 0.3, maxAnnouncementsPerWindow: 3 }
  expect(explore(cycle(0.1, 0.2), "r", policy)).toMatchObject({ ok: true, maxWindowCount: 3 })
  expect(explore(cycle(0.1, 0.1999), "r", policy).findings[0]?.code).toBe("announce-on-mount-tick")
  const events = Array.from({ length: 21 }, (_, i) => ({ kind: "announce" as const, timeMs: i / 10 + 1, message: String(i), regionId: "r" }))
  const integral = events.map((e, i) => ({ ...e, timeMs: (i + 10) / 10 }))
  const report = verifyAriaLiveTrace([{ kind: "mount", regionId: "r", politeness: "polite", timeMs: 0 }, ...integral], policy)
  expect(report).toMatchObject({ ok: true, maxWindowCount: 3 })
  expect(explore(cycle(-1)).inconclusive).toBe(true)
  expect(explore(cycle(Number.NaN)).inconclusive).toBe(true)
  expect(explore(cycle(0), undefined, { windowMs: NaN }).inconclusive).toBe(true)
  expect(explore({ ...cycle(1), initial: "lost" }).inconclusive).toBe(true)
})
test("parallel paths preserve the identity of repeated messages until expiry", () => {
  const result = explore(
    graph([
      { from: "0", to: "1", event: "mount" },
      { from: "1", to: "2", event: "announce", dtMs: 50, message: "x" },
      { from: "1", to: "2", event: "announce", dtMs: 50, message: "y" },
      { from: "2", to: "3", event: "announce", dtMs: 999, message: "y" },
      { from: "3", to: "4", event: "announce", dtMs: 1000, message: "y" },
    ])
  )
  expect(result.findings).toHaveLength(1)
  expect(result.findings[0]).toMatchObject({ path: [0, 2, 3], code: "duplicate-announcement", severity: "warn" })
})
test("periodic rate limits agree with an independent count for complete infinite streams", () => {
  for (let dt = 1; dt <= 29; dt++)
    for (let width = 1; width <= 60; width += 3)
      for (let max = 1; max <= 5; max++) {
        const result = explore(cycle(dt, 16), "x", { windowMs: width, maxAnnouncementsPerWindow: max })
        expect(result.ok).toBe(Math.ceil(width / dt) <= max)
        expect(result.inconclusive).toBeUndefined()
      }
})
