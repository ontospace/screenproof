import { describe, expect, test } from "bun:test"
import { exportKineticGraph, exportStatechartMermaid, verifyStatechart, type Statechart } from "../src/statechart"

describe("hierarchical statechart verifier", () => {
  test("inherits ancestor global transitions so child states are not dead-ends", () => {
    const chart: Statechart = {
      id: "auth-flow",
      initial: "app",
      nodes: [
        { id: "signedOut", kind: "atomic", isRecoveryTarget: true },
        { id: "app", kind: "compound", initialChild: "home", isRecoveryTarget: true },
        { id: "home", kind: "atomic", parent: "app" },
        { id: "settings", kind: "atomic", parent: "app" },
      ],
      transitions: [
        { id: "t1", from: "app", to: "signedOut", event: "SIGN_OUT", kind: "global" },
        { id: "t2", from: "signedOut", to: "app", event: "SIGN_IN", kind: "normal" },
        { id: "t3", from: "home", to: "settings", event: "OPEN_SETTINGS", kind: "normal", actionKey: "openSettings" },
      ],
      expectedActions: ["openSettings"],
    }

    const report = verifyStatechart(chart)
    expect(report.ok).toBe(true)
    expect(report.deadEndNodes).toEqual([])
    expect(report.unreachableNodes).toEqual([])
    expect(report.unreachableActions).toEqual([])
    expect(report.reachableNodes).toEqual(["app", "home", "settings", "signedOut"])
  })

  test("detects dead-end, unreachable state, unreachable action, and unrecoverable error", () => {
    const chart: Statechart = {
      id: "broken",
      initial: "start",
      nodes: [
        { id: "start", kind: "atomic", isRecoveryTarget: true },
        { id: "trap", kind: "atomic" },
        { id: "island", kind: "atomic" },
      ],
      transitions: [{ id: "t1", from: "start", to: "trap", event: "FAIL", kind: "normal" }],
      expectedActions: ["neverWired"],
      errorStates: ["trap"],
    }

    const report = verifyStatechart(chart)
    expect(report.ok).toBe(false)
    expect(report.deadEndNodes).toEqual(["island", "trap"])
    expect(report.unreachableNodes).toEqual(["island"])
    expect(report.unreachableActions).toEqual(["neverWired"])
    expect(report.unrecoverableErrorStates).toEqual(["trap"])
  })

  test("exports Mermaid and kinetic graph JSON safely with initial-child cycles", () => {
    const cyclic: Statechart = {
      id: "cyclic",
      initial: "a",
      nodes: [
        { id: "a", kind: "compound", initialChild: "b" },
        { id: "b", kind: "compound", initialChild: "a" },
      ],
      transitions: [],
    }
    const report = verifyStatechart(cyclic)
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "initial-cycle")).toBe(true)

    const mermaid = exportStatechartMermaid(cyclic)
    expect(mermaid).toContain("stateDiagram-v2")
    const kinetic = exportKineticGraph(cyclic)
    expect(kinetic.nodes.length).toBe(2)
    expect(kinetic.id).toBe("cyclic")
  })
})
