// React conformance verifier tests (external store, reducer, transition schedule).
import { describe, expect, test } from "bun:test"
import { verifyReactExternalStoreContract, verifyReactReducerContract, verifyReactTransitionScheduleContract } from "../src/react/conformance"
import { assertLegibleReceipt } from "./helpers/react-contract-asserts"

describe("react conformance verifiers", () => {
  test("verifyReactExternalStoreContract passes valid store and flags idempotency, missing SSR, leak, and missed notify", () => {
    const valid = verifyReactExternalStoreContract({
      name: "CounterStore",
      createStore: () => {
        let count = 0
        const listeners = new Set<() => void>()
        return {
          store: {
            subscribe: (l) => {
              listeners.add(l)
              return () => {
                listeners.delete(l)
              }
            },
            getSnapshot: () => count,
            getServerSnapshot: () => 0,
          },
          actions: [
            {
              name: "inc",
              expectChange: true,
              run: () => {
                count += 1
                for (const l of listeners) l()
              },
            },
          ],
        }
      },
    })
    expect(valid.passed).toBe(true)
    expect(valid.findings).toEqual([])

    const bad = verifyReactExternalStoreContract({
      name: "LeakyStore",
      createStore: () => {
        let count = 0
        const listeners: Array<() => void> = []
        return {
          store: {
            subscribe: (l) => {
              listeners.push(l)
              return () => {}
            },
            getSnapshot: () => ({ count }),
          },
          actions: [
            {
              name: "loudInc",
              run: () => {
                count += 1
                for (const l of listeners) l()
              },
            },
            {
              name: "silentInc",
              run: () => {
                count += 1
              },
            },
          ],
        }
      },
    })
    expect(bad.passed).toBe(false)
    const codes = new Set(bad.findings.map((f) => f.code))
    expect(codes.has("store-snapshot-not-idempotent")).toBe(true)
    expect(codes.has("store-missing-server-snapshot")).toBe(true)
    expect(codes.has("store-leaked-listener")).toBe(true)
    assertLegibleReceipt(bad)

    const silent = verifyReactExternalStoreContract({
      name: "SilentStore",
      createStore: () => {
        let count = 0
        const listeners = new Set<() => void>()
        return {
          store: {
            subscribe: (l) => {
              listeners.add(l)
              return () => {
                listeners.delete(l)
              }
            },
            getSnapshot: () => count,
            getServerSnapshot: () => 0,
          },
          actions: [
            {
              name: "silentInc",
              run: () => {
                count += 1
              },
            },
          ],
        }
      },
    })
    expect(silent.passed).toBe(false)
    expect(silent.findings.some((f) => f.code === "store-missing-notify")).toBe(true)
    assertLegibleReceipt(silent)
  })

  test("verifyReactReducerContract passes pure reducer and flags mutation, nondeterminism, and broken bailout", () => {
    const valid = verifyReactReducerContract({
      name: "GoodReducer",
      initialState: () => ({ count: 0 }),
      actions: [{ type: "inc" }, { type: "noop" }],
      noOpActions: [{ type: "noop" }],
      reducer: (state, action) => (action.type === "inc" ? { count: state.count + 1 } : state),
    })
    expect(valid.passed).toBe(true)
    expect(valid.findings).toEqual([])

    const mutating = verifyReactReducerContract({
      name: "MutatingReducer",
      initialState: () => ({ count: 0 }),
      actions: [{ type: "inc" }],
      reducer: (state) => {
        state.count += 1
        return state
      },
    })
    expect(mutating.passed).toBe(false)
    expect(mutating.findings.some((f) => f.code === "reducer-in-place-mutation")).toBe(true)
    assertLegibleReceipt(mutating)

    const brokenBailout = verifyReactReducerContract({
      name: "BailoutReducer",
      initialState: () => ({ count: 0 }),
      actions: [{ type: "noop" }],
      noOpActions: [{ type: "noop" }],
      reducer: (state) => ({ ...state }),
    })
    expect(brokenBailout.passed).toBe(false)
    expect(brokenBailout.findings.some((f) => f.code === "reducer-bailout-broken")).toBe(true)
    assertLegibleReceipt(brokenBailout)

    let nonce = 0
    const nondet = verifyReactReducerContract({
      name: "RandomReducer",
      initialState: () => ({ count: 0 }),
      actions: [{ type: "bump" }],
      reducer: (state) => {
        nonce += 1
        return { count: state.count + nonce }
      },
    })
    expect(nondet.passed).toBe(false)
    expect(nondet.findings.some((f) => f.code === "reducer-nondeterministic")).toBe(true)
    assertLegibleReceipt(nondet)
  })

  test("verifyReactTransitionScheduleContract passes convergent schedule and flags rollback leak and invariant failure", () => {
    const valid = verifyReactTransitionScheduleContract({
      name: "GoodSchedule",
      initialState: () => ({ count: 0 }),
      actions: [
        { name: "inc", lane: "urgent", apply: (s) => ({ count: s.count + 1 }) },
        { name: "optInc", lane: "optimistic", apply: (s) => ({ count: s.count + 1 }) },
        { name: "defInc", lane: "deferred", apply: (s) => ({ count: s.count + 1 }) },
      ],
      invariant: (s) => s.count >= 0,
    })
    expect(valid.passed).toBe(true)
    expect(valid.findings).toEqual([])

    const leaky = verifyReactTransitionScheduleContract({
      name: "LeakyOptimistic",
      initialState: () => ({ count: 0 }),
      actions: [
        {
          name: "badOpt",
          lane: "optimistic",
          outcome: "rollback",
          apply: (s) => {
            s.count += 99
            return s
          },
        },
      ],
    })
    expect(leaky.passed).toBe(false)
    expect(leaky.findings.some((f) => f.code === "transition-rollback-leak")).toBe(true)
    assertLegibleReceipt(leaky)

    const invFail = verifyReactTransitionScheduleContract({
      name: "BadInvariant",
      initialState: () => ({ count: 0 }),
      actions: [{ name: "sub", lane: "deferred", apply: (s) => ({ count: s.count - 5 }) }],
      invariant: (s) => s.count >= 0,
    })
    expect(invFail.passed).toBe(false)
    expect(invFail.findings.some((f) => f.code === "transition-invariant-violation")).toBe(true)
    assertLegibleReceipt(invFail)
  })
})
