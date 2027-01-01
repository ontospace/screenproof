import { describe, expect, test } from "bun:test"
import {
  checkMultiSurfacePlasticity,
  checkPlasticityEquivalence,
  checkWeakBisimulation,
  statechartToPlasticityLts,
  type PlasticityLts,
  type PlasticityTransition,
} from "../src/check/plasticity"
import type { Statechart } from "../src/check/statechart"

const edge = (from: string, label: string, to: string): PlasticityTransition => ({ from, label, to })
const lts = (id: string, transitions: readonly PlasticityTransition[]): PlasticityLts => ({
  id,
  states: ["a", "b", "c", "d"],
  initial: "a",
  transitions,
})

describe("weak bisimulation evidence", () => {
  test("a shared prefix cannot be presented as a distinguishing trace", () => {
    const a = lts("web", [edge("a", "x", "b"), edge("b", "y", "c"), edge("c", "z", "d")])
    const b = lts("compact", [edge("a", "x", "b"), edge("b", "z", "c"), edge("c", "y", "d")])
    const report = checkWeakBisimulation(a, b)
    expect(report.equivalent).toBe(false)
    expect(report.missingInA).toEqual([])
    expect(report.missingInB).toEqual([])
    expect(report.distinguishingTrace).toEqual(["x", "y"])
    expect(report.witness?.surface).toBe("web")
    const truncated = checkWeakBisimulation(a, b, { maxWitnessDepth: 1 })
    expect(truncated.ok).toBe(false)
    expect(truncated.distinguishingTrace).toBeUndefined()
  })

  test("nondeterministic alternatives can have equal traces without bisimulation", () => {
    const early = lts("early", [edge("a", "x", "b"), edge("a", "x", "c"), edge("b", "y", "d"), edge("c", "z", "d")])
    const late = lts("late", [edge("a", "x", "b"), edge("b", "y", "d"), edge("b", "z", "d")])
    const report = checkWeakBisimulation(early, late)
    expect(report.equivalent).toBe(false)
    expect(report.inconclusive).toBe(false)
    expect(report.distinguishingTrace).toBeUndefined()
  })

  test("label separators, recovery markers and unreachable edges preserve their meaning", () => {
    const two = lts("two", [edge("a", "x", "b"), edge("a", "y", "b")])
    const one = lts("one", [edge("a", "x:0|y", "b")])
    expect(checkWeakBisimulation(two, one).ok).toBe(false)
    const inaccessible = lts("ghost", [...two.transitions, { ...edge("c", "r", "a"), isRecovery: true }])
    expect(checkWeakBisimulation(two, inaccessible).ok).toBe(true)
    const left = lts("left", [{ ...edge("a", "x", "b"), isRecovery: true }, edge("b", "x", "a")])
    const right = lts("right", [edge("a", "x", "b"), { ...edge("b", "x", "a"), isRecovery: true }])
    expect(checkWeakBisimulation(left, right).witness?.steps[0]?.isRecovery).toBe(true)
    expect(checkWeakBisimulation({ ...two, recoveryTargets: ["a"] }, two).ok).toBe(false)
    expect(checkWeakBisimulation({ ...two, recoveryTargets: ["a"] }, two, { preserveRecoveryTargets: false }).ok).toBe(true)
  })

  test("optional guarded behavior can be redundant, decisive or genuinely unknown", () => {
    const must = edge("a", "go", "b")
    const optional = { ...edge("a", "go", "c"), optional: true }
    const a = lts("a", [must])
    expect(checkWeakBisimulation(a, lts("b", [optional, must])).ok).toBe(true)
    expect(checkWeakBisimulation(a, lts("b", [optional])).inconclusive).toBe(true)
    const violation = checkWeakBisimulation(a, lts("b", [optional, edge("a", "stop", "c")]))
    expect(violation.inconclusive).toBe(false)
    expect(violation.distinguishingTrace).toEqual(["stop"])
    const dead = lts("dead", [])
    expect(checkWeakBisimulation(dead, lts("maybe", [optional])).ok).toBe(false)
    expect(checkWeakBisimulation(dead, lts("maybe", [optional])).witness).toBeUndefined()
  })

  test("unknown endpoints and exhausted source products cannot prove equivalence", () => {
    const valid = lts("v", [])
    for (const invalid of [
      { ...valid, initial: "lost" },
      { ...valid, states: [] },
      { ...valid, states: ["a", "a"] },
      { ...valid, recoveryTargets: ["lost"] },
      lts("no", [edge("a", "x", "lost")]),
    ]) {
      const report = checkWeakBisimulation(invalid, invalid)
      expect(report.ok).toBe(false)
      expect(report.inconclusive).toBe(true)
    }
    expect(checkMultiSurfacePlasticity(valid, []).ok).toBe(false)
    const chart: Statechart = {
      id: "bounded",
      initial: "a",
      nodes: [
        { id: "a", kind: "atomic" },
        { id: "b", kind: "atomic", isTerminal: true },
      ],
      transitions: [{ id: "t", from: "a", to: "b", event: "GO", actionKey: "go", kind: "normal" }],
    }
    expect(checkPlasticityEquivalence(chart, chart, { maxConfigurations: 2 }).ok).toBe(true)
    const capped = statechartToPlasticityLts(chart, { maxConfigurations: 1 })
    expect(checkWeakBisimulation(capped, capped).inconclusive).toBe(true)
    const guarded: Statechart = { ...chart, transitions: chart.transitions.map((x) => ({ ...x, guard: "isAuthed" })) }
    expect(checkPlasticityEquivalence(guarded, chart).inconclusive).toBe(true)
  })
})
