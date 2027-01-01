import { describe, expect, test } from "bun:test"
import { verifySessionProtocol, type ProtocolTraceStep, type SessionRole, type SessionStep } from "../src/check/protocol"
import {
  diffStatecharts,
  expandStatechart,
  verifyStatechart,
  verifyTemporalProperties,
  type Statechart,
  type StatechartFindingCode,
  type StateNode,
  type TemporalProperty,
  type Transition,
} from "../src/check/statechart"

const leaf = (id: string, final = false): StateNode => ({ id, kind: "atomic", tags: ["visible"], isTerminal: final })
const tx = (from: string, to: string, event: string, guard?: string): Transition => ({ id: JSON.stringify([from, to, event]), from, to, event, kind: "normal", guard })
const smooth: Statechart = {
  id: "visibility",
  initial: "A",
  nodes: [leaf("A"), leaf("B", true)],
  transitions: [tx("A", "B", "go")],
}
const properties: readonly TemporalProperty[] = [
  { id: "always-visible", kind: "always", tag: "visible" },
  { id: "not-both", kind: "neverTogether", tagA: "A", tagB: "B" },
  { id: "will-finish", kind: "af", tag: "B" },
  { id: "request-finishes", kind: "agImpliesAf", triggerTag: "A", targetTag: "B" },
  { id: "visible-until-done", kind: "strongUntil", holdTag: "visible", targetTag: "B" },
  { id: "eventually-finishes", kind: "eventuallyAfter", triggerTag: "A", targetTag: "B" },
  { id: "next-finishes", kind: "nextMustBe", fromTag: "A", allowedNextTags: ["B"] },
  { id: "no-bad-before-done", kind: "forbiddenUntil", startTag: "A", forbiddenTag: "bad", releaseTag: "B" },
]

describe("statechart reachability and temporal evidence", () => {
  test("all temporal formulas require a valid complete model", () => {
    expect(verifyTemporalProperties(smooth, properties)).toMatchObject({ ok: true, inconclusive: false, configurationCount: 2, checkedCount: 8 })
    const invalid: readonly [StatechartFindingCode, Partial<Statechart>][] = [
      ["invalid-initial", { initial: "missing" }],
      ["invalid-target", { transitions: [...smooth.transitions, tx("B", "missing", "unused")] }],
      ["duplicate-node", { nodes: [...smooth.nodes, leaf("B")] }],
      ["duplicate-transition", { transitions: [...smooth.transitions, { ...smooth.transitions[0]!, event: "other" }] }],
      ["orphan-parent", { nodes: [{ ...leaf("A"), parent: "missing" }, leaf("B", true)] }],
      [
        "parent-cycle",
        {
          nodes: [
            { ...leaf("A"), parent: "B" },
            { ...leaf("B"), parent: "A" },
          ],
        },
      ],
      ["empty-parallel-region", { nodes: [{ id: "A", kind: "parallel", regions: [] }, leaf("B", true)] }],
      ["invalid-hierarchy", { nodes: [{ id: "A", kind: "parallel", regions: ["B"] }, leaf("B", true)] }],
      ["invalid-initial", { nodes: [{ id: "A", kind: "compound", initialChild: "B" }, leaf("B", true)] }],
    ]
    for (const [code, change] of invalid) {
      const chart = { ...smooth, ...change }
      expect(verifyStatechart(chart)).toMatchObject({ ok: false, configurationCount: 0, findings: expect.arrayContaining([expect.objectContaining({ code, severity: "error" })]) })
      const rejected = verifyTemporalProperties(chart, properties)
      expect(rejected).toMatchObject({ ok: false, inconclusive: true, configurationCount: 0, checkedCount: 0 })
      expect(rejected.findings.map(({ propertyId, reason, ok }) => [propertyId, reason, ok])).toEqual(properties.map(({ id }) => [id, "inconclusive", false]))
    }
    for (const bound of [0, 1, -1, 0.5, Number.NaN, Number.POSITIVE_INFINITY]) {
      const expanded = expandStatechart(smooth, { maxConfigurations: bound })
      expect(expanded).toMatchObject({ inconclusive: true, edges: [] })
      const result = verifyTemporalProperties(smooth, properties, { maxConfigurations: bound })
      expect(result).toMatchObject({ ok: false, inconclusive: true, checkedCount: 0 })
      expect(result.configurationCount).toBe(bound === 1 ? 1 : 0)
    }
    expect(verifyTemporalProperties(smooth, properties, { maxConfigurations: 2 }).ok).toBe(true)
  })

  test("unsupported and duplicate declarations cannot borrow a sibling's temporal proof", () => {
    const requested = [
      { id: "unsupported", kind: "not-a-property" },
      { id: "missing-body", kind: "af" },
      { id: "duplicate", kind: "always", tag: "visible" },
      { id: "duplicate", kind: "af", tag: "B" },
      { id: "independent", kind: "af", tag: "B" },
    ] as unknown as TemporalProperty[]
    const report = verifyTemporalProperties(smooth, requested)
    expect(report).toMatchObject({ ok: false, inconclusive: true, checkedCount: 1 })
    expect(report.findings.map(({ propertyId, kind, ok, reason }) => [propertyId, kind, ok, reason])).toEqual([
      ["unsupported", "invalid", false, "inconclusive"],
      ["missing-body", "af", false, "inconclusive"],
      ["duplicate", "always", false, "inconclusive"],
      ["duplicate", "af", false, "inconclusive"],
      ["independent", "af", true, undefined],
    ])
  })

  test("checks simultaneous eligibility of choices for one event in a reachable configuration", () => {
    const original = tx("A", "B", "go")
    const alternative = { ...original, id: "another action", actionKey: "side effect" }
    const unsafe = { ...smooth, transitions: [original, alternative] }
    expect(verifyStatechart(unsafe)).toMatchObject({
      ok: false,
      inconclusive: false,
      findings: [
        expect.objectContaining({
          code: "nondeterministic-transition",
          severity: "error",
          path: ["A"],
          transitionIds: [original.id, alternative.id].sort(),
        }),
      ],
    })
    expect(verifyStatechart({ ...unsafe, transitions: [original, { ...alternative, event: "separate" }] }).ok).toBe(true)
    expect(verifyStatechart({ ...unsafe, transitions: [original, { ...alternative, guard: "!(true && true)" }] }).ok).toBe(true)
    const guarded = verifyStatechart({ ...unsafe, transitions: [original, { ...alternative, guard: "ready()" }] })
    expect(guarded).toMatchObject({ ok: false, inconclusive: true, guardAbstracted: true })
    expect(guarded.findings.find((f) => f.code === "nondeterministic-transition")).toMatchObject({ severity: "inconclusive", transitionIds: [original.id, alternative.id].sort() })
  })

  test("liveness considers the possibility that every opaque exit is disabled", () => {
    const change = (guard: string): Statechart => ({ ...smooth, transitions: [{ ...tx("A", "B", "go", guard), actionKey: "finish" }], expectedActions: ["finish"] })
    const check = (guard: string) => verifyTemporalProperties(change(guard), properties)
    expect(check("!false && (true || readiness)")).toMatchObject({ ok: true, inconclusive: false, guardAbstracted: false })
    const exact = check("false")
    expect(exact).toMatchObject({ ok: false, inconclusive: false, guardAbstracted: false, configurationCount: 1 })
    expect(exact.findings.find((f) => f.propertyId === "will-finish")).toMatchObject({ ok: false, reason: "sink", counterexample: ["A"] })
    expect(verifyStatechart(change("false"))).toMatchObject({ ok: false, deadEndNodes: ["A"], unreachableActions: ["finish"], unreachableNodes: ["B"] })

    const opaque = check("readiness > 0")
    expect(opaque).toMatchObject({ ok: false, inconclusive: true, guardAbstracted: true, configurationCount: 2 })
    expect(opaque.findings.find((f) => f.propertyId === "always-visible")).toMatchObject({ ok: true })
    expect(opaque.findings.find((f) => f.propertyId === "will-finish")).toMatchObject({ ok: false, reason: "inconclusive", guardAbstracted: true, counterexample: ["A"] })
    expect(verifyStatechart(change("readiness > 0"))).toMatchObject({ ok: false, inconclusive: true, reachableNodes: ["A"], deadEndNodes: [], unreachableActions: [] })
    expect(check("   ").findings.find((f) => f.propertyId === "will-finish")).toMatchObject({ ok: false, reason: "inconclusive" })
  })

  test("does not lose a definite failure when another branch depends on guards", () => {
    const chart: Statechart = {
      ...smooth,
      nodes: [leaf("A"), { ...leaf("B", true), tags: ["bad"] }, { ...leaf("C", true), tags: ["bad"] }],
      transitions: [tx("A", "B", "potential", "app.ready"), tx("A", "C", "definite")],
    }
    const report = verifyTemporalProperties(chart, [properties[0]!, properties[6]!, properties[7]!])
    expect(report).toMatchObject({ ok: false, inconclusive: false, guardAbstracted: true })
    expect(report.findings.map((f) => [f.propertyId, f.reason, f.counterexample])).toEqual([
      ["always-visible", "invariant", ["A", "C"]],
      ["next-finishes", "next", ["A", "C"]],
      ["no-bad-before-done", "forbidden", ["A", "C"]],
    ])
    const opaqueOnly = verifyTemporalProperties({ ...chart, transitions: [chart.transitions[0]!] }, [properties[0]!])
    expect(opaqueOnly.findings[0]).toMatchObject({ ok: false, reason: "inconclusive", counterexample: ["A", "B"], guardAbstracted: true })
  })

  test("temporal cycle witnesses follow real directed edges, including the closing edge", () => {
    const chart: Statechart = {
      ...smooth,
      initial: "start",
      nodes: [leaf("start"), leaf("A"), leaf("B"), leaf("C"), leaf("done", true)],
      transitions: [tx("start", "C", "enter"), tx("A", "C", "go"), tx("C", "B", "go"), tx("B", "A", "loop"), tx("B", "done", "finish")],
    }
    const property = { kind: "af", id: "liveness", tag: "done" } as const
    const failure = verifyTemporalProperties(chart, [property]).findings[0]!
    expect(failure).toMatchObject({ ok: false, reason: "cycle", counterexample: ["start", "C", "B", "A"], cycle: ["A", "C", "B"] })
    const path = [...failure.counterexample!, ...failure.cycle!.slice(1), failure.cycle![0]!]
    for (let i = 1; i < path.length; i++) {
      expect(chart.transitions.some(({ from, to }) => from === path[i - 1] && to === path[i])).toBe(true)
    }
    expect(verifyTemporalProperties({ ...chart, transitions: chart.transitions.filter(({ event }) => event !== "loop") }, [property]).ok).toBe(true)
    const opaque = { ...chart, transitions: chart.transitions.map((edge) => (edge.event === "loop" ? { ...edge, guard: "callback()" } : edge)) }
    expect(verifyTemporalProperties(opaque, [property]).findings[0]).toMatchObject({ ok: false, reason: "inconclusive", cycle: ["A", "C", "B"], guardAbstracted: true })
  })

  test("parallel target entry and reserved-looking IDs retain every distinct configuration", () => {
    const composite = "A|B"
    const reserved = '#[["A","B"],[]]'
    const chart: Statechart = {
      id: "product",
      initial: composite,
      nodes: [leaf(composite), { id: "P", kind: "parallel", regions: ["A", "B"] }, { ...leaf("A"), parent: "P" }, { ...leaf("B"), parent: "P" }, leaf(reserved, true)],
      transitions: [tx(composite, "B", "open"), tx("B", reserved, "close")],
    }
    const expanded = expandStatechart(chart)
    expect(expanded.configurations.map((cfg) => cfg.activeLeaves)).toEqual([[composite], ["A", "B"], [reserved]])
    expect(new Set(expanded.configurations.map((cfg) => cfg.key)).size).toBe(3)
    expect(expanded.edges.map(({ fromKey, toKey }) => [fromKey, toKey])).toEqual([
      [expanded.configurations[0]!.key, expanded.configurations[1]!.key],
      [expanded.configurations[1]!.key, expanded.configurations[2]!.key],
    ])
    expect(verifyTemporalProperties(chart, [properties[1]!]).findings[0]).toMatchObject({
      ok: false,
      reason: "invariant",
      counterexample: [expanded.configurations[0]!.key, expanded.configurations[1]!.key],
    })
    expect(expandStatechart({ ...chart, initial: "B" }).configurations[0]?.activeLeaves).toEqual(["A", "B"])
  })

  test("history saves exits before re-entry, with exact deep leaves or shallow defaults", () => {
    const historyChart = (mode: "shallow" | "deep"): Statechart => ({
      id: "history",
      initial: "__proto__",
      nodes: [
        { id: "__proto__", kind: "compound", initialChild: "nested", history: mode },
        { id: "nested", kind: "compound", parent: "__proto__", initialChild: "default" },
        { ...leaf("default"), parent: "nested" },
        { ...leaf("remembered"), parent: "nested" },
        leaf("away"),
      ],
      transitions: [tx("default", "remembered", "step"), tx("remembered", "away", "leave"), tx("away", "__proto__", "return"), tx("__proto__", "__proto__", "reenter")],
    })
    const deep = historyChart("deep")
    const sameState = expandStatechart(deep)
    const exit = sameState.configurations.find((cfg) => cfg.activeLeaves.includes("away"))!
    expect(Object.hasOwn(exit.history, "__proto__")).toBe(true)
    expect(exit.history.__proto__).toEqual(["remembered"])
    const reentry = sameState.edges.find(
      ({ event, toKey }) => event === "reenter" && sameState.configurations.find(({ key }) => key === toKey)?.history.__proto__?.[0] === "remembered"
    )
    expect(reentry).toBeDefined()
    const property = { id: "preserve-history", kind: "nextMustBe", fromTag: "away", allowedNextTags: ["remembered"] } as const
    expect(verifyTemporalProperties(deep, [property]).ok).toBe(true)
    expect(verifyTemporalProperties(historyChart("shallow"), [property]).findings[0]).toMatchObject({ ok: false, reason: "next" })
  })

  test("recovery uses reachable configurations and requires leaving errors", () => {
    const recover = { ...tx("errorLeaf", "safe", "recover"), kind: "recovery" as const }
    const good: Statechart = {
      id: "recovery",
      initial: "error",
      nodes: [{ id: "error", kind: "compound", initialChild: "errorLeaf" }, { ...leaf("errorLeaf"), parent: "error" }, leaf("safe", true)],
      transitions: [recover],
      errorStates: ["error"],
    }
    expect(verifyStatechart(good)).toMatchObject({ ok: true, unrecoverableErrorStates: [] })
    const bad = {
      ...good,
      nodes: [...good.nodes, { ...leaf("independentTarget"), parent: "error", isRecoveryTarget: true }],
      transitions: [{ ...recover, to: "independentTarget" }, tx("independentTarget", "independentTarget", "loop")],
    }
    expect(verifyStatechart(bad)).toMatchObject({
      ok: false,
      unrecoverableErrorStates: ["error"],
      findings: expect.arrayContaining([expect.objectContaining({ code: "unrecoverable-error", nodeId: "error", path: ["errorLeaf"], severity: "error" })]),
    })
    const uncertain = verifyStatechart({ ...good, transitions: [{ ...recover, guard: "permission()" }] })
    expect(uncertain.findings.find((f) => f.code === "unrecoverable-error")).toMatchObject({ severity: "inconclusive", guardAbstracted: true })
  })

  test("equally named error configurations can have different recovery paths through history", () => {
    const chart: Statechart = {
      id: "history-recovery",
      initial: "begin",
      nodes: [
        leaf("begin"),
        { id: "mode", kind: "compound", initialChild: "healthy", history: "deep" },
        { ...leaf("healthy"), parent: "mode", isRecoveryTarget: true },
        { ...leaf("broken"), parent: "mode" },
        leaf("error"),
      ],
      transitions: [tx("begin", "healthy", "good"), tx("begin", "broken", "bad"), tx("mode", "error", "leave"), tx("error", "mode", "return")],
      errorStates: ["error"],
    }
    const brokenReport = verifyStatechart(chart)
    const failure = brokenReport.findings.find((f) => f.code === "unrecoverable-error")!
    expect(failure).toMatchObject({ nodeId: "error", severity: "error" })
    const graph = expandStatechart(chart)
    const byKey = new Map(graph.configurations.map((cfg) => [cfg.key, cfg]))
    expect(byKey.get(failure.path!.at(-1)!)?.history.mode).toEqual(["broken"])
    for (let i = 1; i < failure.path!.length; i++) {
      expect(graph.edges.some(({ fromKey, toKey }) => fromKey === failure.path![i - 1] && toKey === failure.path![i])).toBe(true)
    }
    const safeReport = verifyStatechart({ ...chart, transitions: [...chart.transitions, tx("broken", "healthy", "repair")] })
    expect(safeReport).toMatchObject({ ok: true, unrecoverableErrorStates: [] })
  })

  test("diff compares behavior-relevant declarations and refuses equivalence at a cap", () => {
    const same = { ...smooth, nodes: [...smooth.nodes].reverse(), transitions: [{ ...smooth.transitions[0]!, id: "renamed" }] }
    expect(diffStatecharts(smooth, same)).toMatchObject({ equivalent: true, inconclusive: false })
    expect(diffStatecharts(smooth, { ...same, initial: "B" })).toMatchObject({ equivalent: false, initialChanged: true })
    expect(diffStatecharts(smooth, { ...same, nodes: [leaf("A"), { id: "B", kind: "atomic", isTerminal: false }] })).toMatchObject({
      equivalent: false,
      changedStates: ["B"],
      addedDeadEnds: ["B"],
    })
    expect(diffStatecharts(smooth, { ...same, transitions: [tx("A", "B", "go", "false")] })).toMatchObject({ equivalent: false, addedDeadEnds: ["A"] })
    expect(diffStatecharts(smooth, same, { maxConfigurations: 1 })).toMatchObject({ equivalent: false, inconclusive: true, addedDeadEnds: [], resolvedDeadEnds: [] })
  })
})

const step = (from: string, to: string, direction: "send" | "recv", message: string, payloadType?: string): SessionStep => ({ from, to, direction, message, payloadType })
const role = (name: string, steps: readonly SessionStep[], states = ["initial", "done"]): SessionRole => ({
  name,
  states,
  steps,
  initial: states[0]!,
  terminalStates: [states.at(-1)!],
})

const replay = (a: SessionRole, b: SessionRole, trace: readonly ProtocolTraceStep[]) => {
  const states = { A: a.initial, B: b.initial }
  const queues: Record<"A" | "B", SessionStep[]> = { A: [], B: [] }
  for (const { role: side, index } of trace) {
    const acting = (side === "A" ? a : b).steps[index]!
    expect(acting.from).toBe(states[side])
    if (acting.direction === "send") {
      queues[side === "A" ? "B" : "A"].push(acting)
    } else {
      expect(queues[side].shift()?.message).toBe(acting.message)
    }
    states[side] = acting.to
  }
  return { states, queues }
}

describe("asynchronous FIFO reachability", () => {
  test("message and payload identity do not depend on text formatting or scheduling order", () => {
    const receive = role("server", [step("initial", "done", "recv", "ack", "ok")])
    const good = step("initial", "done", "send", "ack", "ok")
    const bad = step("initial", "done", "send", "ack:ok")
    expect(verifySessionProtocol(role("client", [good]), receive)).toMatchObject({ ok: true, inconclusive: false, exploredStates: 3 })
    for (const order of [
      [good, bad],
      [bad, good],
    ]) {
      const send = role("client", order)
      const result = verifySessionProtocol(send, receive)
      expect(result).toMatchObject({ ok: false, inconclusive: false, exploredStates: 4, unreachableStatesB: [] })
      const finding = result.findings.find((f) => f.code === "unexpected-message")!
      expect(finding).toMatchObject({ severity: "error", location: "server:initial", trace: ["client!ack:ok"], steps: [{ role: "A", index: order.indexOf(bad) }] })
      expect(replay(send, receive, finding.steps!).queues.B[0]?.message).toBe("ack:ok")
    }
  })

  test("product positions are distinct even when delimiters occur in state IDs", () => {
    const a = role("sender", [step("a", "a|b", "send", "go")], ["a", "a|b"])
    const b = role("receiver", [step("b|c", "c", "recv", "go")], ["b|c", "c"])
    expect(verifySessionProtocol(a, b)).toMatchObject({ ok: true, inconclusive: false, exploredStates: 3 })
  })

  test("ordered FIFO entries and comma-containing payloads have separate identities", () => {
    const a = role(
      "sender",
      [step("initial", "middle", "send", "first"), step("middle", "done", "send", "second"), step("initial", "done", "send", "first,second")],
      ["initial", "middle", "done"]
    )
    const b = role("receiver", [step("initial", "middle", "recv", "first"), step("middle", "done", "recv", "second")], ["initial", "middle", "done"])
    const report = verifySessionProtocol(a, b)
    expect(report).toMatchObject({ ok: false, inconclusive: false, unreachableStatesA: [], unreachableStatesB: [] })
    const mismatch = report.findings.find((f) => f.code === "unexpected-message")!
    expect(replay(a, b, mismatch.steps!).queues.B.map(({ message }) => message)).toEqual(["first,second"])
    expect(verifySessionProtocol({ ...a, steps: a.steps.slice(0, 2) }, b).ok).toBe(true)

    const reversed = { ...a, steps: [step("initial", "middle", "send", "second"), step("middle", "done", "send", "first")] }
    const outOfOrder = verifySessionProtocol(reversed, b).findings.find((f) => f.code === "unexpected-message")!
    expect(replay(reversed, b, outOfOrder.steps!).queues.B[0]?.message).toBe("second")
  })

  test("receive dispatch uses the full label and checks unreachable declared branches", () => {
    const a = role("sender", [step("initial", "done", "send", "ack", "string"), step("initial", "done", "send", "ack", "number")])
    const b = role("receiver", [step("initial", "done", "recv", "ack", "number"), step("initial", "done", "recv", "ack", "string")])
    expect(verifySessionProtocol(a, b)).toMatchObject({ ok: true, inconclusive: false })
    const unused = verifySessionProtocol({ ...a, steps: a.steps.slice(0, 1) }, b)
    expect(unused).toMatchObject({ ok: false, unreachableStatesB: [], findings: [expect.objectContaining({ code: "unreachable-branch", location: "receiver:initial" })] })
    const wrong = verifySessionProtocol({ ...a, steps: [step("initial", "done", "send", "ack", "boolean")] }, b)
    expect(wrong.findings.find((f) => f.code === "type-mismatch")).toMatchObject({ severity: "error", steps: [{ role: "A", index: 0 }] })
  })

  test("caps retain independent counterexamples and never invent a deadlock", () => {
    const a = role("sender", [step("initial", "done", "send", "good")])
    const b = role("receiver", [step("initial", "done", "recv", "good")])
    for (const [options, count, code] of [
      [{ maxQueueDepth: 0 }, 1, "queue-cap-exceeded"],
      [{ maxProductStates: 0 }, 0, "state-cap-exceeded"],
      [{ maxProductStates: 1 }, 1, "state-cap-exceeded"],
      [{ maxProductStates: -1 }, 0, "invalid-bound"],
    ] as const) {
      expect(verifySessionProtocol(a, b, options)).toMatchObject({
        ok: false,
        inconclusive: true,
        exploredStates: count,
        unreachableStatesB: [],
        findings: [expect.objectContaining({ code, severity: "inconclusive" })],
      })
    }
    expect(verifySessionProtocol(a, b, { maxQueueDepth: 1, maxProductStates: 3 }).ok).toBe(true)
    const partial = verifySessionProtocol({ ...a, steps: [step("initial", "done", "send", "bad"), ...a.steps] }, b, { maxProductStates: 2 })
    expect(partial).toMatchObject({ ok: false, inconclusive: true, exploredStates: 2 })
    expect(partial.findings.map((f) => f.code)).toEqual(["state-cap-exceeded", "unexpected-message"])
  })

  test("invalid initial, terminal, and transition references cannot yield a partial protocol pass", () => {
    const send = role("sender", [step("initial", "done", "send", "ack")])
    const recv = role("receiver", [step("initial", "done", "recv", "ack")])
    for (const [change, code] of [
      [{ initial: "missing" }, "invalid-initial"],
      [{ terminalStates: ["missing"] }, "invalid-terminal"],
      [{ steps: [step("done", "initial", "send", "ack")] }, "invalid-terminal"],
      [{ steps: [step("initial", "missing", "send", "ack")] }, "invalid-target"],
    ] as const) {
      expect(verifySessionProtocol({ ...send, ...change }, recv)).toMatchObject({
        ok: false,
        inconclusive: true,
        exploredStates: 0,
        findings: [expect.objectContaining({ code, severity: "error" })],
      })
    }
  })
})
