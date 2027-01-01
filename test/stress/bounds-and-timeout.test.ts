// Stress tests for 500-state/config statecharts, DBM maxZones cap, and Z3/prove timeouts under --strict.
import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { expandStatechart, verifyStatechart, verifyTemporalProperties, type StateNode, type Statechart, type Transition } from "../../src/check/statechart/index"
import { verifyTimedAutomaton, type TimedAutomaton, type TimedLocation, type TimedTransition } from "../../src/check/timing/index"
import { createVcCache, findZ3Binary, getActiveBayleafChildCount, getActiveSmtChildCount, proveUiMachineSource, runZ3Smt2 } from "../../src/verify/core"

const ROOT = resolve(import.meta.dir, "../..")
const CLI_PATH = join(ROOT, "src/bin/screenproof.ts")

const tempDirs: string[] = []
const makeTempDir = (): string => {
  const dir = mkdtempSync(join(tmpdir(), "screenproof-stress-bounds-"))
  tempDirs.push(dir)
  return dir
}

afterEach(() => {
  while (tempDirs.length > 0) {
    const dir = tempDirs.pop()
    if (dir !== undefined) rmSync(dir, { recursive: true, force: true })
  }
})

/** Build a 2-region parallel statechart with `regionSize x regionSize` reachable configurations. */
const buildParallelChart = (regionSize: number): Statechart => {
  const nodes: StateNode[] = [
    { id: "root", kind: "parallel", regions: ["rA", "rB"] },
    { id: "rA", kind: "compound", parent: "root", initialChild: "a0" },
    { id: "rB", kind: "compound", parent: "root", initialChild: "b0" },
  ]
  const transitions: Transition[] = []
  for (let i = 0; i < regionSize; i += 1) {
    nodes.push({ id: `a${i}`, kind: "atomic", parent: "rA", tags: ["alive", i === regionSize - 1 ? "a_done" : "a_mid"] })
    nodes.push({ id: `b${i}`, kind: "atomic", parent: "rB", tags: ["alive", i === regionSize - 1 ? "b_done" : "b_mid"] })
    const next = (i + 1) % regionSize
    transitions.push({ id: `ta_${i}`, from: `a${i}`, to: `a${next}`, event: `NEXT_A_${i}`, kind: "normal" })
    transitions.push({ id: `tb_${i}`, from: `b${i}`, to: `b${next}`, event: `NEXT_B_${i}`, kind: "normal" })
  }
  return { id: `parallel-${regionSize}x${regionSize}`, initial: "root", nodes, transitions }
}

/** Build a flat 500-state ring statechart. */
const buildRingChart = (count: number): Statechart => {
  const nodes: StateNode[] = Array.from({ length: count }, (_, i) => ({
    id: `s${i}`,
    kind: "atomic",
    tags: ["ring", i === count - 1 ? "last" : "step"],
  }))
  const transitions: Transition[] = Array.from({ length: count }, (_, i) => ({
    id: `step_${i}`,
    from: `s${i}`,
    to: `s${(i + 1) % count}`,
    event: `STEP_${i}`,
    kind: "normal",
  }))
  return { id: `ring-${count}`, initial: "s0", nodes, transitions }
}

/** Build a multi-clock timed automaton generating at least `steps` distinct DBM zones. */
const buildManyZonesAutomaton = (steps: number): TimedAutomaton => {
  const locations: TimedLocation[] = Array.from({ length: steps }, (_, i) => ({
    id: `L${i}`,
    invariants: [
      { clock: "x", op: "<=", value: 5 + (i % 7) },
      { clock: "y", op: "<=", value: 8 + (i % 5) },
    ],
    tags: [i === steps - 1 ? "done" : "active"],
  }))
  const transitions: TimedTransition[] = []
  for (let i = 0; i < steps - 1; i += 1) {
    transitions.push({
      id: `t_fast_${i}`,
      from: `L${i}`,
      to: `L${i + 1}`,
      event: "tick",
      guards: [{ clock: "x", op: ">=", value: 1 }],
      resets: i % 2 === 0 ? ["x"] : ["y"],
    })
  }
  return {
    id: `many-zones-${steps}`,
    clocks: ["x", "y"],
    initial: "L0",
    locations,
    transitions,
  }
}

const VALID_MACHINE_SOURCE = `
type State = { count: number; limit: number }
type Msg = { kind: "inc" } | { kind: "dec" } | { kind: "reset" }

export const init = (): State => ({ count: 0, limit: 100 })

export const update = (state: State, msg: Msg) => {
  if (msg.kind === "inc") {
    return { state: { ...state, count: state.count < state.limit ? state.count + 1 : state.limit } }
  }
  if (msg.kind === "dec") {
    return { state: { ...state, count: state.count > 0 ? state.count - 1 : 0 } }
  }
  return { state: { ...state, count: 0 } }
}

export const invariant = (state: State): boolean =>
  state.limit >= 0 && state.count >= 0 && state.count <= state.limit
`

describe("stress: statechart and temporal configuration bounds", () => {
  test("625-config parallel statechart hits maxConfigurations=500 cleanly as inconclusive", () => {
    const chart = buildParallelChart(25)

    const expanded = expandStatechart(chart, { maxConfigurations: 500 })
    expect(expanded.inconclusive).toBe(true)
    expect(expanded.configurations.length).toBe(500)

    const report = verifyStatechart(chart, { maxConfigurations: 500 })
    expect(report.inconclusive).toBe(true)
    expect(report.configurationCount).toBe(500)
    expect(report.findings.some((f) => f.severity === "inconclusive" && f.code === "configuration-cap-exceeded")).toBe(true)

    const temporal = verifyTemporalProperties(
      chart,
      [
        { kind: "always", id: "always-alive", tag: "alive" },
        { kind: "neverTogether", id: "never-impossible", tagA: "a_done", tagB: "missing" },
        { kind: "af", id: "eventually-done", tag: "a_done" },
      ],
      { maxConfigurations: 500 }
    )
    expect(temporal.ok).toBe(false)
    expect(temporal.inconclusive).toBe(true)
    expect(temporal.configurationCount).toBe(500)
    expect(temporal.findings).toHaveLength(3)
    expect(temporal.checkedCount).toBe(1)
    expect(temporal.findings.map((f) => [f.propertyId, f.ok, f.reason])).toEqual([
      ["always-alive", false, "inconclusive"],
      ["never-impossible", false, "inconclusive"],
      ["eventually-done", false, "cycle"],
    ])
    // A closed B-only cycle can avoid a_done forever. Replay the prefix
    // and closing edge inside the explored subgraph despite the cap.
    const { counterexample: prefix, cycle } = temporal.findings[2]!
    expect(prefix?.[0]).toBe(expanded.initialKey)
    expect(cycle?.length).toBeGreaterThan(0)
    expect(prefix?.at(-1)).toBe(cycle![0])
    const path = [...prefix!, ...cycle!.slice(1), cycle![0]!]
    for (const [i, key] of path.entries()) {
      expect(expanded.configurations.find((c) => c.key === key)?.tags).not.toContain("a_done")
      if (i > 0) expect(expanded.edges.some((e) => e.fromKey === path[i - 1] && e.toKey === key && !e.guardAbstracted)).toBe(true)
    }
  })

  test("500-state ring completes at cap=500 and flags inconclusive below cap", () => {
    const ring = buildRingChart(500)
    const exact = verifyStatechart(ring, { maxConfigurations: 500 })
    expect(exact.ok).toBe(true)
    expect(exact.inconclusive).toBe(false)
    expect(exact.configurationCount).toBe(500)

    const capped = verifyStatechart(ring, { maxConfigurations: 400 })
    expect(capped.inconclusive).toBe(true)
    expect(capped.configurationCount).toBe(400)
    expect(capped.findings.some((f) => f.code === "configuration-cap-exceeded")).toBe(true)
  })

  test("verifyStatechart returns ok: false when inconclusive", () => {
    const chart = buildParallelChart(25)
    const report = verifyStatechart(chart, { maxConfigurations: 500 })
    expect(report.inconclusive).toBe(true)
    expect(report.ok).toBe(false)
  })
})

describe("stress: DBM timed automaton maxZones cap", () => {
  test("verifyTimedAutomaton reports inconclusive cleanly when hitting maxZones", () => {
    const automaton = buildManyZonesAutomaton(60)
    const capped = verifyTimedAutomaton(
      automaton,
      [
        { kind: "invariant", id: "no-forbidden", forbiddenTag: "forbidden" },
        { kind: "deadline", id: "x-bound", tag: "active", clock: "x", maxValue: 20 },
      ],
      { maxZones: 25 }
    )

    expect(capped.ok).toBe(false)
    expect(capped.inconclusive).toBe(true)
    expect(capped.zoneCount).toBe(25)
    expect(capped.findings.some((f) => f.severity === "inconclusive" && f.code === "zone-cap-exceeded" && f.propertyId === automaton.id)).toBe(true)
    expect(capped.findings.some((f) => f.propertyId === "no-forbidden" && f.code === "zone-cap-exceeded")).toBe(true)
    expect(capped.findings.some((f) => f.propertyId === "x-bound" && f.code === "zone-cap-exceeded")).toBe(true)

    const uncapped = verifyTimedAutomaton(automaton, [{ kind: "invariant", id: "no-forbidden", forbiddenTag: "forbidden" }], { maxZones: 500 })
    expect(uncapped.inconclusive).toBe(false)
    expect(uncapped.zoneCount).toBeGreaterThanOrEqual(60)
    expect(uncapped.ok).toBe(false)
    expect(uncapped.findings).toContainEqual(
      expect.objectContaining({
        code: "deadlock",
        location: "L5",
        counterexampleTransitions: ["t_fast_0", "t_fast_1", "t_fast_2", "t_fast_3", "t_fast_4"],
      })
    )
    expect(uncapped.findings).toContainEqual(expect.objectContaining({ code: "deadlock", location: "L59" }))

    const fixed: TimedAutomaton = {
      ...automaton,
      locations: automaton.locations.map((loc) => ({ ...loc, isTerminal: loc.tags?.includes("done") })),
      transitions: automaton.transitions.map((tx) => ({ ...tx, resets: ["x", "y"] })),
    }
    const verified = verifyTimedAutomaton(fixed, [{ kind: "invariant", id: "no-forbidden", forbiddenTag: "forbidden" }], { maxZones: 500 })
    expect(verified).toMatchObject({ inconclusive: false, ok: true, zoneCount: 60, findings: [] })
  })
})

describe("stress: Z3 timeout and prove --strict exit code 3", () => {
  test("runZ3Smt2 times out cleanly on a hard QF_NIA query with zero leaked children", async () => {
    if (findZ3Binary() === undefined) {
      console.warn("[skip] z3 binary unavailable on host; skipping direct Z3 timeout stress test.")
      return
    }
    const hardSmt = [
      "(set-logic QF_NIA)",
      "(declare-const p Int)",
      "(declare-const q Int)",
      "(assert (> p 100000))",
      "(assert (> q 100000))",
      // 1000003 * 1000033 = 1000036000099 (hard semiprime factorization for Z3 within 25ms)
      "(assert (= (* p q) 1000036000099))",
      "(check-sat)",
    ].join("\n")

    const res = await runZ3Smt2(hardSmt, {
      logic: "QF_NIA",
      timeoutMs: 25,
      cache: createVcCache(),
      skipVacuityCheck: true,
    })
    expect(res.status).toBe("timeout")
    expect(res.reason).toContain("timeout")
    expect(getActiveSmtChildCount()).toBe(0)
  })

  test("proveUiMachineSource cleans up child processes under tiny timeoutMs", async () => {
    const res = await proveUiMachineSource(VALID_MACHINE_SOURCE, {
      fileName: "tiny-timeout-machine.ts",
      timeoutMs: 1,
      cache: createVcCache(),
    })
    expect(["timeout", "proved", "unknown", "unavailable"]).toContain(res.status)
    expect(getActiveBayleafChildCount()).toBe(0)
    expect(getActiveSmtChildCount()).toBe(0)
  })

  test("screenproof prove --strict exits 3 when inconclusive due to tight --max-duration (relative path)", () => {
    const dir = makeTempDir()
    const machinePath = join(dir, "counter.machine.ts")
    writeFileSync(machinePath, VALID_MACHINE_SOURCE, "utf8")

    const res = spawnSync(process.execPath, [CLI_PATH, "prove", "counter.machine.ts", "--max-duration", "1", "--strict", "--json"], {
      cwd: dir,
      encoding: "utf8",
      timeout: 15_000,
    })

    expect(res.stderr).not.toContain("ENOENT")
    expect([0, 3]).toContain(res.status ?? -1)
    const receipt = JSON.parse(res.stdout) as { inconclusive: boolean; proved: unknown[]; findings: Array<{ code: string; severity: string }> }
    if (res.status === 3) {
      expect(receipt.inconclusive).toBe(true)
      expect(receipt.findings.some((f) => f.severity === "inconclusive" && (f.code === "cap/max-duration" || f.code === "prove/timeout"))).toBe(true)
    } else {
      expect(receipt.proved.length).toBeGreaterThanOrEqual(1)
    }
  })

  test("screenproof prove with absolute path exits cleanly without ENOENT", () => {
    const dir = makeTempDir()
    const machinePath = join(dir, "counter.machine.ts")
    writeFileSync(machinePath, VALID_MACHINE_SOURCE, "utf8")

    const tight = spawnSync(process.execPath, [CLI_PATH, "prove", machinePath, "--max-duration", "1", "--strict", "--json"], {
      cwd: dir,
      encoding: "utf8",
      timeout: 15_000,
    })

    expect(tight.stderr).not.toContain("ENOENT")
    expect([0, 3]).toContain(tight.status ?? -1)
    const tightReceipt = JSON.parse(tight.stdout) as { schemaVersion: number; engine?: string }
    expect(tightReceipt.schemaVersion).toBe(1)

    const normal = spawnSync(process.execPath, [CLI_PATH, "prove", machinePath, "--json"], {
      cwd: dir,
      encoding: "utf8",
      timeout: 20_000,
    })
    expect(normal.stderr).not.toContain("ENOENT")
    expect(normal.status).toBe(0)
    const normalReceipt = JSON.parse(normal.stdout) as { schemaVersion: number; proved: unknown[] }
    expect(normalReceipt.schemaVersion).toBe(1)
    expect(normalReceipt.proved.length).toBeGreaterThanOrEqual(1)
  }, 20_000)
})
