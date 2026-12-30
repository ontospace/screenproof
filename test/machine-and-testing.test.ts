import { describe, expect, test } from "bun:test"
import { InvariantViolationError, bindUiMachine, type UiMachineModule } from "../src"
import {
  DroppedReplyError,
  InjectedStatusError,
  StorageQuotaError,
  checkStateProjections,
  createFaultTransport,
  fuzzUiMachine,
  generateBoundaryWitnesses,
} from "../src/testing"

type CounterState = { count: number; max: number }
type CounterMsg = { type: "inc" } | { type: "dec" } | { type: "reset" }

const goodCounter: UiMachineModule<CounterState, CounterMsg, string> = {
  init: () => ({ count: 0, max: 3 }),
  update: (state, msg) => {
    if (msg.type === "inc") {
      return { state: { ...state, count: Math.min(state.max, state.count + 1) }, effects: ["log:inc"] }
    }
    if (msg.type === "dec") {
      return { state: { ...state, count: Math.max(0, state.count - 1) } }
    }
    return { state: { ...state, count: 0 } }
  },
  invariant: (state) => state.count >= 0 && state.count <= state.max,
}

const buggyCounter: UiMachineModule<CounterState, CounterMsg> = {
  init: () => ({ count: 0, max: 2 }),
  update: (state, msg) => {
    if (msg.type === "inc") return { state: { ...state, count: state.count + 1 } }
    if (msg.type === "dec") return { state: { ...state, count: Math.max(0, state.count - 1) } }
    return { state: { ...state, count: 0 } }
  },
  invariant: (state) => state.count >= 0 && state.count <= state.max,
}

describe("ui machine binding and testing oracles", () => {
  test("bindUiMachine tracks bounded log, emits effects, and monitors invariants", () => {
    const effects: string[] = []
    const controller = bindUiMachine(goodCounter, {
      maxLogEntries: 2,
      onEffect: (e) => effects.push(e),
    })
    controller.dispatch({ type: "inc" })
    controller.dispatch({ type: "inc" })
    controller.dispatch({ type: "dec" })
    expect(controller.getState().count).toBe(1)
    expect(effects).toEqual(["log:inc", "log:inc"])
    expect(controller.getLog().length).toBe(2)
    expect(controller.getLog()[0]?.seq).toBe(2)

    const buggy = bindUiMachine(buggyCounter, { throwOnViolation: true })
    buggy.dispatch({ type: "inc" })
    buggy.dispatch({ type: "inc" })
    expect(() => buggy.dispatch({ type: "inc" })).toThrow(InvariantViolationError)
  })

  test("fuzzUiMachine passes good machines and shrinks counterexamples for buggy machines", () => {
    const gens = [() => ({ type: "inc" as const }), () => ({ type: "dec" as const }), () => ({ type: "reset" as const })]
    const ok = fuzzUiMachine(goodCounter, gens, { runs: 200, maxSteps: 20, seed: 7 })
    expect(ok.ok).toBe(true)

    const fail = fuzzUiMachine(buggyCounter, gens, { runs: 200, maxSteps: 20, seed: 7 })
    expect(fail.ok).toBe(false)
    expect(fail.failure?.shrunkMessages.length).toBe(3)
    expect(fail.failure?.shrunkMessages.every((m) => m.type === "inc")).toBe(true)

    const witnesses = generateBoundaryWitnesses(goodCounter, [
      { label: "first increment", message: { type: "inc" } },
      { label: "reset", message: { type: "reset" } },
    ])
    expect(witnesses.length).toBe(2)
    expect(witnesses.every((w) => w.invariantOk)).toBe(true)
  })

  test("createFaultTransport injects dropped reply, WS close, status error, and storage quota error", async () => {
    let commits = 0
    let wsClosed = 0
    const transport = createFaultTransport<string, string>(
      {
        send: async (req) => {
          commits += 1
          return `ok:${req}`
        },
        closeWebSocket: (code) => {
          wsClosed = code
        },
      },
      [
        { kind: "dropReplyAfterCommit", onCall: 1 },
        { kind: "websocketClose", code: 1006, onCall: 2 },
        { kind: "failWithStatus", status: 503, onCall: 2 },
        { kind: "storageQuotaError", onWrite: 1 },
      ]
    )

    await expect(transport.send("a")).rejects.toBeInstanceOf(DroppedReplyError)
    expect(commits).toBe(1)
    await expect(transport.send("b")).rejects.toBeInstanceOf(InjectedStatusError)
    expect(wsClosed).toBe(1006)
    expect(() => transport.writeStorage?.("k", "v")).toThrow(StorageQuotaError)
  })

  test("checkStateProjections catches refused === empty and missing recovery affordance", () => {
    const bad = checkStateProjections(
      (state: string) => {
        if (state === "refused" || state === "empty") return { text: "No items", controls: [], roles: [] }
        return { text: state, controls: ["Retry"], roles: ["status"] }
      },
      { empty: "empty", refused: "refused", uncertain: "uncertain" }
    )
    expect(bad.ok).toBe(false)
    expect(bad.issues.some((i) => i.code === "indistinguishable-states")).toBe(true)
    expect(bad.issues.some((i) => i.code === "missing-recovery-affordance" && i.state === "refused")).toBe(true)
  })
})
