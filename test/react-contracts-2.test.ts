// React contract verification tests: transitions and Suspense.
import { describe, expect, test } from "bun:test"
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

  test("react-error-boundary-async-or-event: flags missing resetKeys, event throws, and async expectations", async () => {
    const badRoute = await verifyTransitionsSuspense([
      {
        path: "src/Order.tsx",
        code: `
          export function Order({ entityId }: { entityId: string }) {
            return (
              <ErrorBoundary fallback={<p>Oops</p>}>
                <OrderDetail entityId={entityId} />
              </ErrorBoundary>
            )
          }
        `,
      },
    ])
    expect(badRoute.ok).toBe(false)
    expect(badRoute.findings.some((f) => f.code === "react-error-boundary-async-or-event")).toBe(true)
    assertLegibleResult(badRoute)

    const badEvent = await verifyTransitionsSuspense([
      {
        path: "src/Save.tsx",
        code: `
          export function Save() {
            // ErrorBoundary will catch async fetch rejections here
            return (
              <ErrorBoundary resetKeys={["save"]} fallback={<p>Err</p>}>
                <button onClick={() => { throw new Error("boom") }}>Save</button>
              </ErrorBoundary>
            )
          }
        `,
      },
    ])
    expect(badEvent.ok).toBe(false)
    expect(badEvent.findings.filter((f) => f.code === "react-error-boundary-async-or-event").length).toBeGreaterThanOrEqual(2)
    assertLegibleResult(badEvent)

    const good = await verifyTransitionsSuspense([
      {
        path: "src/Order.tsx",
        code: `
          export function Order({ entityId }: { entityId: string }) {
            return (
              <ErrorBoundary resetKeys={[entityId]} fallback={<p>Oops</p>}>
                <OrderDetail entityId={entityId} />
              </ErrorBoundary>
            )
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-effect-cleanup-throw: flags synchronous throw in cleanup and passes guarded cleanup", async () => {
    const bad = await verifyTransitionsSuspense([
      {
        path: "src/Socket.tsx",
        code: `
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

    const good = await verifyTransitionsSuspense([
      {
        path: "src/Socket.tsx",
        code: `
          export function Socket() {
            useLayoutEffect(() => {
              return () => {
                try {
                  closeSocket()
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
