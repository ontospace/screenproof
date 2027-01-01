import { describe, expect, test } from "bun:test"
import { createVcCache } from "../src/verify/cache"
import { verifyReactComponent } from "../src/verify/react/index"
import {
  verifyBailoutContracts,
  verifyCommitOrder,
  verifyConcurrent,
  verifyIdentityLeak,
  verifyReactTreeDeep,
  verifyReconcileHydration,
  verifyRefsLifecycle,
  verifySyncStore,
  verifyTransitionsSuspense,
} from "../src/verify/deep/react-tree"

const GIBBERISH_RE = /DafnyDt!|poly!|\bv_\d+__|_module\.|\(define-fun|\$Is_|\$Heap|!val!|http:cmd\d|(?<!\.)\.\.(?!\.|\/)/

const assertLegible = (res: { readonly findings: readonly { readonly message: string; readonly counterexample?: string }[] }): void => {
  for (const f of res.findings) {
    expect(f.message.trim().length).toBeGreaterThan(10)
    expect(f.message).not.toMatch(GIBBERISH_RE)
    if (f.counterexample !== undefined) {
      expect(f.counterexample.trim().length).toBeGreaterThan(10)
      expect(f.counterexample).not.toMatch(GIBBERISH_RE)
    }
  }
}

describe("React Bayleaf & Z3 kernel composition", () => {
  const sharedCache = createVcCache()

  test("ExternalStore: catches conditional silent store mutation and proves clean notifying store", async () => {
    const bad = await verifySyncStore(
      [
        {
          path: "ConditionalSilentStore.tsx",
          code: `
            import { useSyncExternalStore } from "react"
            const listeners = new Set<() => void>()
            let count = 0
            const subscribe = (cb: () => void) => {
              listeners.add(cb)
              return () => { listeners.delete(cb) }
            }
            export const updateCount = (silent: boolean) => {
              if (silent) {
                count += 1
                return
              }
              count += 1
              for (const l of listeners) l()
            }
            export const Counter = () => <div>{useSyncExternalStore(subscribe, () => count, () => 0)}</div>
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe("smt-proved")
    const hit = bad.findings.find((f) => f.code === "react-sync-store-silent-mutation")
    expect(hit).toBeDefined()
    expect(hit?.level).toBe("smt-proved")
    expect(hit?.message).toContain("silent")
    assertLegible(bad)

    const good = await verifySyncStore(
      [
        {
          path: "CleanStore.tsx",
          code: `
            import { useSyncExternalStore } from "react"
            const listeners = new Set<() => void>()
            let count = 0
            const subscribe = (cb: () => void) => {
              listeners.add(cb)
              return () => { listeners.delete(cb) }
            }
            const getSnapshot = () => count
            export const updateCount = (delta: number) => {
              if (delta === 0) return
              count += delta
              for (const l of listeners) l()
            }
            export const Counter = () => <div>{useSyncExternalStore(subscribe, getSnapshot, getSnapshot)}</div>
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(good.ok).toBe(true)
    expect(good.proofLevel).toBe("smt-proved")
    expect(good.receipts.length).toBeGreaterThan(0)
  }, 30_000)

  test("UpdateQueue + Z3: catches conditional in-place reducer mutation and proves immutable reducer + memo", async () => {
    const bad = await verifyBailoutContracts(
      [
        {
          path: "ConditionalReducer.tsx",
          code: `
            import { memo, useReducer } from "react"
            function todoReducer(state: { items: string[]; version: number }, action: { type: string; item: string }) {
              switch (action.type) {
                case "add":
                  state.items.push(action.item)
                  return state
                case "reset":
                  return { items: [], version: state.version + 1 }
                default:
                  return { ...state }
              }
            }
            const View = memo((p: { count: number }) => <div>{p.count}</div>, (a, b) => a.count === b.count)
            export const Todos = () => {
              const [state] = useReducer(todoReducer, { items: [], version: 0 })
              return <View count={state.items.length} />
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe("smt-proved")
    const hit = bad.findings.find((f) => f.code === "react-reducer-inplace-mutation-bailout")
    expect(hit).toBeDefined()
    expect(hit?.level).toBe("smt-proved")
    assertLegible(bad)

    const good = await verifyBailoutContracts(
      [
        {
          path: "CleanReducer.tsx",
          code: `
            import { memo, useReducer } from "react"
            function todoReducer(state: { items: string[] }, action: { type: string; item: string }) {
              switch (action.type) {
                case "add":
                  return { items: [...state.items, action.item] }
                default:
                  return state
              }
            }
            const View = memo((p: { count: number }) => <div>{p.count}</div>, (a, b) => a.count === b.count)
            export const Todos = () => {
              const [state] = useReducer(todoReducer, { items: [] })
              return <View count={state.items.length} />
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(good.ok).toBe(true)
    expect(good.proofLevel).toBe("smt-proved")
    expect(good.receipts.length).toBeGreaterThanOrEqual(2)
  }, 30_000)

  test("TransitionsSuspense: catches branched post-await escape and proves fully re-wrapped branches", async () => {
    const bad = await verifyTransitionsSuspense(
      [
        {
          path: "BranchedTransition.tsx",
          code: `
            import { startTransition, useState } from "react"
            declare const save: () => Promise<{ ok: boolean; msg: string }>
            export function Editor() {
              const [, setStatus] = useState("idle")
              const [, setError] = useState("")
              const submit = () => {
                startTransition(async () => {
                  const res = await save()
                  if (res.ok) {
                    startTransition(() => setStatus("saved"))
                  } else {
                    setError(res.msg)
                  }
                })
              }
              return <button onClick={submit}>Save</button>
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe("smt-proved")
    const hit = bad.findings.find((f) => f.code === "react-transition-post-await-scope-loss")
    expect(hit).toBeDefined()
    expect(hit?.level).toBe("smt-proved")
    expect(bad.findings).toContainEqual(expect.objectContaining({ code: "react-action-unhandled-failure", level: "smt-proved" }))
    assertLegible(bad)

    const good = await verifyTransitionsSuspense(
      [
        {
          path: "CleanBranchedTransition.tsx",
          code: `
            import { startTransition, useState } from "react"
            declare const save: () => Promise<{ ok: boolean; msg: string }>
            export function Editor() {
              const [, setStatus] = useState("idle")
              const [, setError] = useState("")
              const submit = () => {
                startTransition(async () => {
                  let res
                  try {
                    res = await save()
                  } catch {
                    startTransition(() => setError("Could not save"))
                    return
                  }
                  if (res.ok) {
                    startTransition(() => setStatus("saved"))
                  } else {
                    startTransition(() => setError(res.msg))
                  }
                })
              }
              return <button onClick={submit}>Save</button>
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(good.ok).toBe(true)
    expect(good.proofLevel).toBe("smt-proved")
    expect(good.receipts.length).toBeGreaterThan(0)
  }, 30_000)

  test("TransitionsSuspense (concurrent): catches non-commutative useOptimistic reducer and proves id-keyed reducer", async () => {
    const bad = await verifyConcurrent(
      [
        {
          path: "NonCommOpt.tsx",
          code: `
            import { useOptimistic } from "react"
            export function Counter() {
              const [val] = useOptimistic(1, (state: number, action: { type: "add" | "mul"; n: number }) =>
                action.type === "mul" ? state * action.n : state + action.n
              )
              return <div>{val}</div>
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe("smt-proved")
    expect(bad.findings.some((f) => f.code === "concurrent-optimistic-rollback-clobber" && f.level === "smt-proved")).toBe(true)
    assertLegible(bad)

    const good = await verifyConcurrent(
      [
        {
          path: "IdKeyedOpt.tsx",
          code: `
            import { Suspense, use, useOptimistic } from "react"
            import { ErrorBoundary } from "react-error-boundary"
            type Item = { id: string; liked: boolean }
            function Inner({ itemsPromise }: { itemsPromise: Promise<Item[]> }) {
              const items = use(itemsPromise)
              const [opt] = useOptimistic(items, (list: Item[], action: { id: string; liked: boolean }) =>
                list.map((it) => (it.id === action.id ? { ...it, liked: action.liked } : it))
              )
              return <div>{opt.length}</div>
            }
            export function App({ p }: { p: Promise<Item[]> }) {
              return (
                <ErrorBoundary fallback={<p>err</p>}>
                  <Suspense fallback={<p>load</p>}>
                    <Inner itemsPromise={p} />
                  </Suspense>
                </ErrorBoundary>
              )
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(good.ok).toBe(true)
    expect(good.proofLevel).toBe("smt-proved")
    expect(good.receipts.length).toBeGreaterThan(0)
  }, 30_000)

  test("RenderCommit: verifies commit-order and ref lifecycle against ReactRenderCommit", async () => {
    const bad = await verifyCommitOrder(
      [
        {
          path: "BadCommitOrder.tsx",
          code: `
            import { useLayoutEffect, useRef } from "react"
            function Child({ boxRef }: { boxRef: React.MutableRefObject<HTMLElement | null> }) {
              useLayoutEffect(() => {
                void boxRef.current?.clientHeight
              }, [])
              return <div />
            }
            export function Parent() {
              const boxRef = useRef<HTMLElement | null>(null)
              useLayoutEffect(() => {
                boxRef.current = document.body
              }, [])
              return <Child boxRef={boxRef} />
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe("smt-proved")
    assertLegible(bad)

    const goodRefs = await verifyRefsLifecycle(
      [
        {
          path: "GoodRefs.tsx",
          code: `
            import { useEffect, useRef } from "react"
            export function Box() {
              const elRef = useRef<HTMLDivElement | null>(null)
              useEffect(() => {
                const node = elRef.current
                return () => { node?.blur() }
              }, [])
              return <div ref={(el) => { elRef.current = el }} />
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(goodRefs.ok).toBe(true)
    expect(goodRefs.proofLevel).toBe("smt-proved")
    expect(goodRefs.receipts.length).toBeGreaterThan(0)
  }, 30_000)

  test("ReconcileHydration + Z3: verifies keys, hydration determinism, and identity isolation", async () => {
    const badHyd = await verifyReconcileHydration(
      [
        {
          path: "BadRecon.tsx",
          code: `
            export function List() {
              const t = Date.now()
              return <div><span key="dup">{t}</span><span key="dup" /></div>
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(badHyd.ok).toBe(false)
    expect(badHyd.proofLevel).toBe("smt-proved")
    assertLegible(badHyd)

    const goodRecon = await verifyReconcileHydration(
      [
        {
          path: "GoodRecon.tsx",
          code: `export function List({ items }: { items: { id: string }[] }) { return <ul>{items.map((x) => <li key={x.id}>{x.id}</li>)}</ul> }`,
        },
      ],
      { cache: sharedCache }
    )
    expect(goodRecon.ok).toBe(true)
    expect(goodRecon.proofLevel).toBe("smt-proved")
    expect(goodRecon.receipts.length).toBeGreaterThanOrEqual(2)

    const goodIdent = await verifyIdentityLeak(
      [
        {
          path: "GoodIdent.tsx",
          code: `
            import { useState } from "react"
            function Editor({ userId }: { userId: string }) {
              const [draft] = useState(userId)
              return <input value={draft} />
            }
            export function Page({ userId }: { userId: string }) {
              return <Editor key={userId} userId={userId} />
            }
          `,
        },
      ],
      { cache: sharedCache }
    )
    expect(goodIdent.ok).toBe(true)
    expect(goodIdent.proofLevel).toBe("smt-proved")
    expect(goodIdent.receipts.length).toBeGreaterThan(0)

    const combined = await verifyReactTreeDeep([
      { path: "CleanPage.tsx", code: `export function CleanPage({ items }: { items: { id: string }[] }) { return <ul>{items.map((x) => <li key={x.id}>{x.id}</li>)}</ul> }` },
    ])
    expect(combined.ok).toBe(true)
    expect(combined.proofLevel).toBe("smt-proved")
    expect(combined.receipts.length).toBeGreaterThan(0)
  }, 30_000)

  test("hook-order ignores member-chain store calls and lost-updates ignores shadowed/independent values", async () => {
    const memberChain = await verifyReactComponent(`
      export function SheetButton({ ready }: { ready: boolean }) {
        if (ready) {
          useSheetStore.getState().open()
        }
        return <button onClick={() => useSheetStore.getState().open()}>Open</button>
      }
    `)
    expect(memberChain.findings.some((f) => f.code === "hook-slot-conditional")).toBe(false)

    const directCond = await verifyReactComponent(`
      export function BadHook({ ready }: { ready: boolean }) {
        if (ready) {
          React.useEffect(() => {}, [])
        }
        return <div />
      }
    `)
    expect(directCond.findings.some((f) => f.code === "hook-slot-conditional")).toBe(true)

    const shadowedCatch = await verifyReactComponent(`
      export function SaveForm() {
        const [error, setError] = useState<string | null>(null)
        const submit = async () => {
          try {
            await save()
          } catch (error) {
            setError(failureText(error))
          }
        }
        return <button onClick={submit}>{error}</button>
      }
    `)
    expect(shadowedCatch.findings.some((f) => f.code === "batched-lost-update")).toBe(false)

    const propAccess = await verifyReactComponent(`
      export function SaveForm2() {
        const [error, setError] = useState<string | null>(null)
        const submit = async (err: { error: string }) => {
          await save()
          setError(failureText(err.error))
        }
        return <button onClick={() => submit({ error: "" })}>{error}</button>
      }
    `)
    expect(propAccess.findings.some((f) => f.code === "batched-lost-update")).toBe(false)

    const realStale = await verifyReactComponent(`
      export function Counter() {
        const [count, setCount] = useState(0)
        const incLater = async () => {
          await save()
          setCount(count + 1)
        }
        return <button onClick={incLater}>{count}</button>
      }
    `)
    expect(realStale.findings.some((f) => f.code === "batched-lost-update")).toBe(true)
  })
})
