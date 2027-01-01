import { expect, test } from "bun:test"
import { verifyTimedAutomaton, type TimedAutomaton } from "../src/check/timing"

test("one unexplored timed successor cannot conceal a reachable refutation", () => {
  const model: TimedAutomaton = {
    id: "checkout",
    initial: "form",
    clocks: ["age"],
    locations: [
      { id: "form", tags: ["editing"] },
      { id: "done", isTerminal: true },
    ],
    transitions: [{ id: "commit", from: "form", to: "done", event: "save" }],
  }
  const report = verifyTimedAutomaton(
    model,
    [
      { kind: "invariant", id: "unsafe", forbiddenTag: "editing" },
      { kind: "deadline", id: "too-late", tag: "editing", clock: "age", maxValue: 2 },
      { kind: "af", id: "stall", targetTag: "done" },
      { kind: "invariant", id: "open", forbiddenTag: "done" },
    ],
    { maxZones: 1 }
  )
  expect(report.inconclusive).toBe(true)
  expect(report.zoneCount).toBe(1)
  expect(report.findings.filter((f) => f.severity === "error").map((f) => f.propertyId)).toEqual(["unsafe", "too-late", "stall"])
  expect(report.findings.find((f) => f.propertyId === "too-late")?.clockWitness?.age).toBeDefined()
  expect(report.findings.find((f) => f.propertyId === "open")?.severity).toBe("inconclusive")
  expect(report.findings.some((f) => f.code === "deadlock")).toBe(false)
})

test("time-bounded and terminal coverage is independent of declined successors", () => {
  const model: TimedAutomaton = {
    id: "protocol",
    initial: "a",
    clocks: [],
    locations: [
      { id: "a", urgent: true },
      { id: "b", urgent: true },
      { id: "c", isTerminal: true },
    ],
    transitions: [
      { id: "enter", from: "a", to: "b", event: "go" },
      { id: "leave", from: "a", to: "c", event: "skip" },
    ],
  }
  const report = verifyTimedAutomaton(model, [], { maxZones: 2 })
  expect(report.inconclusive).toBe(true)
  expect(report.findings.find((f) => f.code === "deadlock")).toMatchObject({ location: "b", counterexampleTransitions: ["enter"] })
})
