import { describe, expect, test } from "bun:test"
import { checkPlasticityEquivalence } from "../src/check/plasticity"
import { verifyStatechart, verifyTemporalProperties, type Statechart } from "../src/check/statechart"
import { choices, classifyGuard } from "../src/check/statechart/guards"

const flow = (...guards: string[]): Statechart => ({
  id: "gate",
  initial: "a",
  nodes: [
    { id: "a", kind: "atomic" },
    { id: "b", kind: "atomic", isTerminal: true },
  ],
  transitions: guards.map((guard, i) => ({ id: "t" + i, event: "go", from: "a", to: "b", actionKey: "save", kind: "normal", guard })),
  expectedActions: ["save"],
})
const goal = [{ kind: "af", id: "eventual", tag: "b" }] as const

describe("Boolean guards over one event", () => {
  test("Boolean partition covers all valuations with no event overlap", () => {
    const total = flow("ready && same", "ready && !same", "!ready")
    expect(verifyStatechart(total)).toMatchObject({ ok: true, inconclusive: false, reachableNodes: ["a", "b"] })
    expect(verifyTemporalProperties(total, goal).ok).toBe(true)
    expect(checkPlasticityEquivalence(total, flow("true")).ok).toBe(true)
    expect(verifyTemporalProperties(flow("ready && same", "!ready"), goal)).toMatchObject({ ok: false, inconclusive: true })
    expect(verifyStatechart(flow("ready", "ready || !same")).findings.some((f) => f.code === "nondeterministic-transition")).toBe(true)
    expect(verifyStatechart(flow("ready", "!ready", "true")).findings).toContainEqual(expect.objectContaining({ severity: "error", code: "nondeterministic-transition" }))
  })

  test("complements on different input events and calls are independent", () => {
    const chart = flow("p", "!p")
    const separate = { ...chart, transitions: chart.transitions.map((tx, i) => ({ ...tx, event: "event" + i })) }
    expect(verifyTemporalProperties(separate, goal).inconclusive).toBe(true)
    expect(verifyTemporalProperties(flow("test()", "!test()"), goal).inconclusive).toBe(true)
    expect(classifyGuard("x && !x")).toBe("never")
    expect(classifyGuard("!(x && y) || (y && x)")).toBe("always")
    expect(classifyGuard("x ||")).toBe("opaque")
    expect(classifyGuard("!__proto__ || __proto__")).toBe("always")
  })

  test("decision diagrams agree with all valuations of two-predicate expressions", () => {
    const formulas: [string, number][] = [
      ["a", 12],
      ["b", 10],
      ["!a", 3],
      ["!b", 5],
      ["false", 0],
      ["true", 15],
    ]
    for (const [left, l] of formulas.slice())
      for (const [right, r] of formulas.slice(0, 6)) {
        formulas.push(["(" + left + " && " + right + ")", l & r], ["!(" + left + " || " + right + ")", 15 ^ (l | r)])
      }
    const status = (bits: number) => (bits === 15 ? "always" : bits === 0 ? "never" : "opaque")
    for (const [first, a] of formulas)
      for (const [second, b] of formulas) {
        const decision = choices([{ guard: first }, { guard: second }])
        if (decision.enabled !== status(a | b) || decision.overlap !== status(a & b)) throw new Error(JSON.stringify({ first, second, a, b, decision }))
      }
    expect(formulas.length).toBe(78)
  })

  test("a partial product retains true counterexamples without inventing deadlocks at its frontier", () => {
    const chart = flow("true")
    const partial = verifyTemporalProperties(chart, [...goal, { id: "already-wrong", kind: "always", tag: "b" }], { maxConfigurations: 1 })
    expect(partial).toMatchObject({ ok: false, inconclusive: true, checkedCount: 1 })
    expect(partial.findings[0]?.reason).toBe("inconclusive")
    expect(partial.findings[1]).toMatchObject({ reason: "invariant", counterexample: ["a"] })
    expect(verifyStatechart(chart, { maxConfigurations: 1 }).deadEndNodes).toEqual([])
    const loop = { ...chart, transitions: [...chart.transitions, { ...chart.transitions[0]!, id: "stay", event: "wait", to: "a" }] }
    expect(verifyTemporalProperties(loop, goal, { maxConfigurations: 1 }).findings[0]).toMatchObject({ reason: "cycle", cycle: ["a"] })
  })
})
