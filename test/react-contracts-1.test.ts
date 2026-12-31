import { describe, expect, test } from "bun:test"
import { verifyBailoutContracts } from "../src/verify/deep/react-tree/bailout-contracts"
import { lowerMemoComparatorToSmt } from "../src/verify/deep/react-tree/bailout-contracts-lower"
import { checkMemoComparatorZ3 } from "../src/verify/deep/react-tree/bayleaf-lower"
import { loadTypeScript, parseSourceFile } from "../src/verify/ast-utils"
import { verifyRefsLifecycle } from "../src/verify/deep/react-tree/refs-lifecycle"
import { verifySyncStore } from "../src/verify/deep/react-tree/sync-store"

const assertLegible = (finding: { readonly message: string; readonly counterexample?: string }): void => {
  expect(finding.message.length).toBeGreaterThan(15)
  expect(finding.counterexample).toBeDefined()
  expect(finding.counterexample!.length).toBeGreaterThan(15)
  expect(finding.message).not.toMatch(/\(declare-|smt2|UNSAT|SAT\b|∀|∃|λ/i)
  expect(finding.counterexample!).not.toMatch(/\(declare-|smt2|UNSAT|SAT\b|∀|∃|λ/i)
}

describe("verifySyncStore", () => {
  test("cue gate skips files without useSyncExternalStore", async () => {
    const res = await verifySyncStore([{ path: "Plain.tsx", code: "export const Plain = () => <div>ok</div>" }])
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
  })

  test("flags unstable getSnapshot allocations and allows cached snapshots", async () => {
    const bad = await verifySyncStore([
      {
        path: "BadSnap.tsx",
        code: `
          import { useSyncExternalStore } from "react"
          const items = [1, 2, 3]
          const subscribe = (cb: () => void) => () => {}
          export const List = () => {
            const snap = useSyncExternalStore(subscribe, () => ({ count: items.length }), () => ({ count: 0 }))
            const active = useSyncExternalStore(subscribe, () => items.filter((x) => x > 1), () => [])
            return <div>{snap.count}{active.length}</div>
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-sync-store-unstable-snapshot")
    expect(hits).toHaveLength(2)
    for (const h of hits) assertLegible(h)

    const good = await verifySyncStore([
      {
        path: "GoodSnap.tsx",
        code: `
          import { useSyncExternalStore } from "react"
          const listeners = new Set<() => void>()
          let snapshot = { count: 0 }
          const subscribe = (cb: () => void) => {
            listeners.add(cb)
            return () => { listeners.delete(cb) }
          }
          const getSnapshot = () => snapshot
          export const Counter = () => {
            const snap = useSyncExternalStore(subscribe, getSnapshot, getSnapshot)
            return <div>{snap.count}</div>
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-sync-store-unstable-snapshot")).toHaveLength(0)
  })

  test("flags missing getServerSnapshot under SSR cues only", async () => {
    const bad = await verifySyncStore([
      {
        path: "ClientComp.tsx",
        code: `
          "use client"
          import { useSyncExternalStore } from "react"
          const subscribe = (cb: () => void) => () => {}
          const getSnapshot = () => 1
          export const C = () => <div>{useSyncExternalStore(subscribe, getSnapshot)}</div>
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-sync-store-missing-server-snapshot")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const noSsr = await verifySyncStore([
      {
        path: "SpaOnly.tsx",
        code: `
          import { useSyncExternalStore } from "react"
          const subscribe = (cb: () => void) => () => {}
          const getSnapshot = () => 1
          export const C = () => <div>{useSyncExternalStore(subscribe, getSnapshot)}</div>
        `,
      },
    ])
    expect(noSsr.findings.filter((f) => f.code === "react-sync-store-missing-server-snapshot")).toHaveLength(0)
  })

  test("flags silent external store mutation and allows notifying setters", async () => {
    const bad = await verifySyncStore([
      {
        path: "Store.tsx",
        code: `
          import { useSyncExternalStore } from "react"
          const listeners = new Set<() => void>()
          let count = 0
          const subscribe = (cb: () => void) => {
            listeners.add(cb)
            return () => listeners.delete(cb)
          }
          export const bumpSilent = () => { count += 1 }
          export const bumpLoud = () => {
            count += 1
            for (const l of listeners) l()
          }
          export const C = () => <div>{useSyncExternalStore(subscribe, () => count, () => 0)}</div>
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-sync-store-silent-mutation")
    expect(hits).toHaveLength(1)
    expect(hits[0]!.component).toBe("bumpSilent")
    assertLegible(hits[0]!)
  })

  test("flags synchronous external store write inside useLayoutEffect", async () => {
    const bad = await verifySyncStore([
      {
        path: "CommitWrite.tsx",
        code: `
          import { useLayoutEffect, useSyncExternalStore } from "react"
          const listeners = new Set<() => void>()
          let state = { ready: false }
          const subscribe = (cb: () => void) => { listeners.add(cb); return () => listeners.delete(cb) }
          const setReady = () => { state = { ready: true }; listeners.forEach((l) => l()) }
          export const C = () => {
            useLayoutEffect(() => {
              setReady()
            }, [])
            return <div>{String(useSyncExternalStore(subscribe, () => state, () => state).ready)}</div>
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-sync-store-commit-write")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifySyncStore([
      {
        path: "DomMeasure.tsx",
        code: `
          import { useLayoutEffect, useRef, useSyncExternalStore } from "react"
          const subscribe = (cb: () => void) => () => {}
          const getSnapshot = () => 0
          export const C = () => {
            const ref = useRef<HTMLInputElement>(null)
            useLayoutEffect(() => {
              ref.current?.focus()
              ref.current?.setSelectionRange(0, 1)
              ref.current?.setAttribute("data-ready", "1")
              ref.current?.setPointerCapture(1)
              ref.current?.setCustomValidity("")
              ref.current?.setRangeText("x")
            }, [])
            return <input ref={ref} value={useSyncExternalStore(subscribe, getSnapshot, getSnapshot)} readOnly />
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-sync-store-commit-write")).toHaveLength(0)
  })

  test("flags inline subscribe callback that leaks without unsubscribe", async () => {
    const bad = await verifySyncStore([
      {
        path: "LeakSub.tsx",
        code: `
          import { useSyncExternalStore } from "react"
          export const C = () => {
            const w = useSyncExternalStore(
              (cb) => { window.addEventListener("resize", cb) },
              () => window.innerWidth,
              () => 0
            )
            const h = useSyncExternalStore(
              (cb) => window.addEventListener("resize", cb),
              () => window.innerHeight,
              () => 0
            )
            return <div>{w}x{h}</div>
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-sync-store-subscribe-leak")
    expect(hits).toHaveLength(2)
    for (const h of hits) assertLegible(h)
  })
})

describe("verifyBailoutContracts", () => {
  test("flags in-place mutation returning same reference in useReducer and setState", async () => {
    const bad = await verifyBailoutContracts([
      {
        path: "ReducerBug.tsx",
        code: `
          import { useReducer, useState } from "react"
          function reducer(state: { items: string[] }, action: string) {
            state.items.push(action)
            return state
          }
          export const C = () => {
            const [s] = useReducer(reducer, { items: [] })
            const [, setList] = useState<string[]>([])
            const add = () => setList((prev) => { prev.push("x"); return prev })
            return <button onClick={add}>{s.items.length}</button>
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-reducer-inplace-mutation-bailout")
    expect(hits).toHaveLength(2)
    for (const h of hits) assertLegible(h)

    const good = await verifyBailoutContracts([
      {
        path: "ReducerOk.tsx",
        code: `
          import { useReducer, useState } from "react"
          const reducer = (state: { items: string[] }, action: string) => ({ items: [...state.items, action] })
          export const C = () => {
            const [s] = useReducer(reducer, { items: [] })
            const [, setList] = useState<string[]>([])
            const add = () => setList((prev) => [...prev, "x"])
            return <button onClick={add}>{s.items.length}</button>
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-reducer-inplace-mutation-bailout")).toHaveLength(0)
  })

  test("flags unguarded render-phase setState and allows previous-state guard", async () => {
    const bad = await verifyBailoutContracts([
      {
        path: "RenderSet.tsx",
        code: `
          import { useState } from "react"
          export const C = () => {
            const [count, setCount] = useState(0)
            setCount(count + 1)
            return <div>{count}</div>
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-render-phase-state-adjustment")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifyBailoutContracts([
      {
        path: "RenderAdjustOk.tsx",
        code: `
          import { useEffect, useState } from "react"
          export const C = ({ id }: { id: string }) => {
            const [prevId, setPrevId] = useState(id)
            const [sel, setSel] = useState<string | null>(null)
            if (id !== prevId) {
              setPrevId(id)
              setSel(null)
            }
            useEffect(() => { setSel("init") }, [])
            return <button onClick={() => setSel("click")}>{sel}</button>
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-render-phase-state-adjustment")).toHaveLength(0)
  })

  test("flags unstable inline Context.Provider value and allows memoized value", async () => {
    const bad = await verifyBailoutContracts([
      {
        path: "CtxBad.tsx",
        code: `
          export const App = ({ children, user }: any) => (
            <UserCtx.Provider value={{ user }}>{children}</UserCtx.Provider>
          )
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-context-unstable-value")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifyBailoutContracts([
      {
        path: "CtxOk.tsx",
        code: `
          import { useMemo } from "react"
          export const App = ({ children, user }: any) => {
            const value = useMemo(() => ({ user }), [user])
            return <UserCtx.Provider value={value}>{children}</UserCtx.Provider>
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-context-unstable-value")).toHaveLength(0)
  })

  test("flags unsafe React.memo comparators and allows guarded/optional-chained ones", async () => {
    const bad = await verifyBailoutContracts([
      {
        path: "MemoBad.tsx",
        code: `
          import { memo } from "react"
          const Card = (p: { user?: { name: string } }) => <div>{p.user?.name}</div>
          export const UnsafeRead = memo(Card, (prev, next) => prev.user.name === next.user.name)
          export const AlwaysTrue = memo(Card, () => true)
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-memo-unsafe-comparator")
    expect(hits).toHaveLength(2)
    for (const h of hits) assertLegible(h)

    const good = await verifyBailoutContracts([
      {
        path: "MemoOk.tsx",
        code: `
          import { memo } from "react"
          const Card = (p: { user?: { name: string } }) => <div>{p.user?.name}</div>
          export const OptChain = memo(Card, (prev, next) => prev.user?.name === next.user?.name)
          export const Guarded = memo(Card, (prev, next) => {
            if (!prev.user || !next.user) return false
            return prev.user.name === next.user.name
          })
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-memo-unsafe-comparator")).toHaveLength(0)
  })

  test("lowers real React.memo comparator AST into Z3 QF_LIA checking reflexivity, symmetry, and transitivity", async () => {
    const ts = (await loadTypeScript())!
    const evalCmp = async (arrowSrc: string) => {
      const sf = parseSourceFile(ts, "cmp.ts", `const cmp = ${arrowSrc}`)
      const stmt = sf.statements[0]! as import("typescript").VariableStatement
      const fn = stmt.declarationList.declarations[0]!.initializer! as import("typescript").ArrowFunction
      const lowered = lowerMemoComparatorToSmt(ts, fn)
      expect(lowered).toBeDefined()
      return checkMemoComparatorZ3({ constTrue: false, constFalse: false, unsafeNested: false, symmetric: true, lowered }, "test/memo-ast", {})
    }

    const eqRes = await evalCmp("(prev, next) => prev.id === next.id && prev.version === next.version")
    expect(eqRes.status).toBe("unsat")
    expect(eqRes.receipt).toBeDefined()

    const nonReflexive = await evalCmp("(prev, next) => prev.id !== next.id")
    expect(nonReflexive.status).toBe("sat")

    const asymmetric = await evalCmp("(prev, next) => prev.ts <= next.ts")
    expect(asymmetric.status).toBe("sat")

    const nonTransitive = await evalCmp("(prev, next) => prev.a === next.a || prev.b === next.b")
    expect(nonTransitive.status).toBe("sat")
  })

  test("flags StrictMode render-phase writes to module vars and refs while allowing lazy init", async () => {
    const bad = await verifyBailoutContracts([
      {
        path: "ImpureRender.tsx",
        code: `
          import { useRef } from "react"
          let renderCount = 0
          export const C = () => {
            const countRef = useRef(0)
            renderCount += 1
            countRef.current = 10
            return <div>{renderCount}</div>
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-strict-mode-render-write")
    expect(hits).toHaveLength(2)
    for (const h of hits) assertLegible(h)

    const good = await verifyBailoutContracts([
      {
        path: "PureRender.tsx",
        code: `
          import { useEffect, useRef } from "react"
          export const C = () => {
            const boxRef = useRef<object | null>(null)
            if (boxRef.current === null) {
              boxRef.current = {}
            }
            useEffect(() => { boxRef.current = { mounted: true } }, [])
            return <div />
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-strict-mode-render-write")).toHaveLength(0)
  })
})

describe("verifyRefsLifecycle", () => {
  test("flags React 19 implicit-return callback refs and allows block bodies", async () => {
    const bad = await verifyRefsLifecycle([
      {
        path: "RefCbBad.tsx",
        code: `
          import { useRef } from "react"
          export const C = () => {
            const elRef = useRef<HTMLDivElement | null>(null)
            return <div ref={(el) => (elRef.current = el)} />
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-callback-ref-implicit-return")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifyRefsLifecycle([
      {
        path: "RefCbOk.tsx",
        code: `
          import { useRef } from "react"
          export const C = () => {
            const elRef = useRef<HTMLDivElement | null>(null)
            return <div ref={(el) => { elRef.current = el }} />
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-callback-ref-implicit-return")).toHaveLength(0)
  })

  test("flags stale ref reads inside effect cleanup and allows captured locals and writes", async () => {
    const bad = await verifyRefsLifecycle([
      {
        path: "StaleRef.tsx",
        code: `
          import { useEffect, useRef } from "react"
          export const C = () => {
            const btnRef = useRef<HTMLButtonElement | null>(null)
            useEffect(() => {
              const onClick = () => {}
              btnRef.current?.addEventListener("click", onClick)
              return () => { btnRef.current?.removeEventListener("click", onClick) }
            }, [])
            return <button ref={btnRef} />
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-cleanup-stale-ref-read")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifyRefsLifecycle([
      {
        path: "CapturedRef.tsx",
        code: `
          import { useEffect, useRef } from "react"
          export const C = () => {
            const btnRef = useRef<HTMLButtonElement | null>(null)
            const mountedRef = useRef(true)
            useEffect(() => {
              const node = btnRef.current
              return () => {
                mountedRef.current = false
                node?.blur()
              }
            }, [])
            return <button ref={btnRef} />
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-cleanup-stale-ref-read")).toHaveLength(0)

    const imperativeRefs = await verifyRefsLifecycle([
      {
        path: "ImperativeCleanup.tsx",
        code: `
          import { useEffect, useRef } from "react"
          export const C = () => {
            const active = useRef<AbortController | null>(null)
            const visit = useRef<{ close: () => void } | undefined>(undefined)
            const seq = useRef(0)
            useEffect(() => {
              return () => {
                active.current?.abort()
                active.current = null
                visit.current?.close()
                seq.current += 1
                seq.current++
              }
            }, [])
            return <div />
          }
        `,
      },
    ])
    expect(imperativeRefs.findings.filter((f) => f.code === "react-cleanup-stale-ref-read")).toHaveLength(0)
  })

  test("flags useImperativeHandle missing deps array and allows explicit deps", async () => {
    const bad = await verifyRefsLifecycle([
      {
        path: "ImpBad.tsx",
        code: `
          import { useImperativeHandle } from "react"
          export const C = ({ ref }: { ref: any }) => {
            useImperativeHandle(ref, () => ({ focus: () => {} }))
            return <input />
          }
        `,
      },
    ])
    const hits = bad.findings.filter((f) => f.code === "react-imperative-handle-missing-deps")
    expect(hits).toHaveLength(1)
    assertLegible(hits[0]!)

    const good = await verifyRefsLifecycle([
      {
        path: "ImpOk.tsx",
        code: `
          import { useImperativeHandle } from "react"
          export const C = ({ ref }: { ref: any }) => {
            useImperativeHandle(ref, () => ({ focus: () => {} }), [])
            return <input />
          }
        `,
      },
    ])
    expect(good.findings.filter((f) => f.code === "react-imperative-handle-missing-deps")).toHaveLength(0)
  })
})
