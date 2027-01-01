// React contract verification tests: transitions and Suspense.
import { describe, expect, test } from "bun:test"
import { verifyRefsLifecycle } from "../src/verify/deep/react-tree/refs-lifecycle"
import { verifyTransitionsSuspense } from "../src/verify/deep/react-tree/transitions-suspense"
import { assertLegibleResult } from "./helpers/react-contract-asserts"

describe("verifyTransitionsSuspense", () => {
  test("skips files with no relevant cues", async () => {
    const res = await verifyTransitionsSuspense([{ path: "src/math.ts", code: "export const add = (a: number, b: number) => a + b" }])
    expect(res.ok).toBe(true)
    expect(res.findings).toEqual([])
  })

  test("react-transition-post-await-scope-loss: flags setter after await and passes when re-wrapped", async () => {
    const bad = await verifyTransitionsSuspense([
      {
        path: "src/Search.tsx",
        code: `
          import {startTransition,useTransition,useState} from "react"
          const loadRows=()=>Promise.resolve(["result"])
          export function Search() {
            const [, setResults] = useState<string[]>([])
            const run = () => {
              startTransition(async () => {
                const rows = await loadRows()
                setResults(rows)
              })
            }
            return <button onClick={run}>Go</button>
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.some((f) => f.code === "react-transition-post-await-scope-loss")).toBe(true)
    assertLegibleResult(bad)

    const good = await verifyTransitionsSuspense([
      {
        path: "src/Search.tsx",
        code: `
          import {startTransition,useTransition,useState} from "react"
          const loadRows=()=>Promise.resolve(["result"])
          export function Search() {
            const [, setResults] = useState<string[]>([])
            const [, startNav] = useTransition()
            const run = () => {
              startNav(async () => {
                const rows = await loadRows()
                startTransition(() => {
                  setResults(rows)
                })
              })
            }
            return <button onClick={run}>Go</button>
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-deferred-value-unstable-input: flags inline objects/arrays/calls and passes stable refs", async () => {
    const bad = await verifyTransitionsSuspense([
      {
        path: "src/Filter.tsx",
        code: `
          export function Filter({ q, items }: { q: string; items: string[] }) {
            const a = useDeferredValue({ query: q })
            const b = useDeferredValue([q])
            const c = useDeferredValue(items.filter(Boolean))
            return <div>{a.query}{b.length}{c.length}</div>
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.filter((f) => f.code === "react-deferred-value-unstable-input").length).toBe(3)
    assertLegibleResult(bad)

    const good = await verifyTransitionsSuspense([
      {
        path: "src/Filter.tsx",
        code: `
          export function Filter({ q }: { q: string }) {
            const stable = useMemo(() => ({ query: q }), [q])
            const deferred = useDeferredValue(stable)
            return <div>{deferred.query}</div>
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-action-unhandled-failure: flags async action without catch and passes with try/catch or sync", async () => {
    const bad = await verifyTransitionsSuspense([
      {
        path: "src/Form.tsx",
        code: `
          import {useActionState} from "react"
          export function Form() {
            const [state, action] = useActionState(async (_prev: unknown, fd: FormData) => {
              const res = await fetch("/api/save", { method: "POST", body: fd })
              return res.json()
            }, null)
            return <form action={action}>{String(state)}</form>
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.some((f) => f.code === "react-action-unhandled-failure")).toBe(true)
    assertLegibleResult(bad)

    const good = await verifyTransitionsSuspense([
      {
        path: "src/Form.tsx",
        code: `
          import {useActionState} from "react"
          export function Form() {
            const [state, action] = useActionState(async (_prev: unknown, fd: FormData) => {
              try {
                const res = await fetch("/api/save", { method: "POST", body: fd })
                return await res.json()
              } catch (err) {
                return { error: String(err) }
              }
            }, null)
            return <form action={action}>{String(state)}</form>
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-error-boundary-async-or-event: checks synchronous and asynchronous handlers, including a boundary declared in the handler's own component", async () => {
    const testHandlers = async (handlers: string) =>
      verifyTransitionsSuspense([
        {
          path: "src/Save.tsx",
          code: `
          import {ErrorBoundary} from "react-error-boundary"
          export function Save(){
            return <ErrorBoundary fallback={<p>Oops</p>}>
              ${handlers}
            </ErrorBoundary>
          }
      `,
        },
      ])
    const bad = await testHandlers(`
      <button onClick={()=>{throw new Error("boom")}}>Throw</button>
      <button onClick={async()=>{await Promise.resolve();throw new Error("late")}}>Reject</button>
    `)
    expect(bad.findings.filter((f) => f.code === "react-error-boundary-async-or-event" && f.severity === "error")).toHaveLength(2)
    assertLegibleResult(bad)
    const good = await testHandlers(`<button onClick={async()=>{try{await Promise.reject("oops")}catch{return}}}>Caught</button>`)
    expect(good.findings).toEqual([])
    expect(good.proved.some((p) => p.ruleId === "deep/react/react-error-boundary-async-or-event")).toBe(true)
  })

  test("react-effect-cleanup-throw: flags synchronous throw in cleanup and passes guarded cleanup", async () => {
    const bad = await verifyRefsLifecycle([
      {
        path: "src/Socket.tsx",
        code: `
          import {useEffect,useLayoutEffect} from "react"
          export function Socket() {
            useEffect(() => {
              return () => {
                throw new Error("teardown failed")
              }
            }, [])
            return <div />
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.some((f) => f.code === "react-effect-cleanup-throw")).toBe(true)
    assertLegibleResult(bad)

    const good = await verifyRefsLifecycle([
      {
        path: "src/Socket.tsx",
        code: `
          import {useEffect,useLayoutEffect} from "react"
          export function Socket() {
            useLayoutEffect(() => {
              return () => {
                try {
                  throw new Error("close failed")
                } catch (err) {
                  console.error(err)
                }
              }
            }, [])
            return <div />
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })
})
