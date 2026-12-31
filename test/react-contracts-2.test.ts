import { describe, expect, test } from "bun:test"
import { verifyReactExternalStoreContract, verifyReactReducerContract, verifyReactTransitionScheduleContract } from "../src/react/conformance"
import type { VerificationReceipt } from "../src/receipt"
import { verifyReconcileHydration } from "../src/verify/deep/react-tree/reconcile-hydration"
import { verifyTransitionsSuspense } from "../src/verify/deep/react-tree/transitions-suspense"
import type { ReactTreeCheckResult } from "../src/verify/deep/react-tree"

const GIBBERISH_RE = /DafnyDt!|poly!|\bv_\d+__|_module\.|\(define-fun|\$Is_|\$Heap|!val!|http:cmd\d|(?<!\.)\.\.(?!\.|\/)/

const assertLegibleResult = (res: ReactTreeCheckResult): void => {
  for (const f of res.findings) {
    expect(f.message.trim().length).toBeGreaterThan(10)
    expect(f.message).not.toMatch(GIBBERISH_RE)
    if (f.counterexample !== undefined) {
      expect(f.counterexample.trim().length).toBeGreaterThan(10)
      expect(f.counterexample).not.toMatch(GIBBERISH_RE)
    }
  }
}

const assertLegibleReceipt = (receipt: VerificationReceipt): void => {
  for (const f of receipt.findings) {
    expect(f.message.trim().length).toBeGreaterThan(10)
    expect(f.message).not.toMatch(GIBBERISH_RE)
    if (f.counterexample !== undefined) {
      expect(f.counterexample.trim().length).toBeGreaterThan(10)
      expect(f.counterexample).not.toMatch(GIBBERISH_RE)
    }
  }
}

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

describe("verifyReconcileHydration", () => {
  test("skips files with no relevant cues", async () => {
    const res = await verifyReconcileHydration([{ path: "src/util.ts", code: "export const id = (x: string) => x" }])
    expect(res.ok).toBe(true)
    expect(res.findings).toEqual([])
  })

  test("react-unstable-or-duplicate-key: flags unstable keys, duplicates, and key after spread", async () => {
    const bad = await verifyReconcileHydration([
      {
        path: "src/List.tsx",
        code: `
          export function List({ items, props }: { items: { id: string }[]; props: Record<string, unknown> }) {
            return (
              <div>
                <div key={Math.random()} />
                <div key={Date.now()} />
                <div key={crypto.randomUUID()} />
                <div key="dup" />
                <div key="dup" />
                <div {...props} key="k" />
              </div>
            )
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.filter((f) => f.code === "react-unstable-or-duplicate-key").length).toBe(5)
    assertLegibleResult(bad)

    const good = await verifyReconcileHydration([
      {
        path: "src/List.tsx",
        code: `
          export function List({ items, props }: { items: { id: string }[]; props: Record<string, unknown> }) {
            return (
              <div>
                {items.map((item) => <div key={item.id} {...props} />)}
                <span key="a" />
                <span key="b" />
              </div>
            )
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-index-key-stateful-list: flags index key with input/stateful child and passes plain list", async () => {
    const bad = await verifyReconcileHydration([
      {
        path: "src/Rows.tsx",
        code: `
          function CustomRow({ label }: { label: string }) {
            const [open] = useState(false)
            return <div>{label}{String(open)}</div>
          }
          export function Rows({ items }: { items: string[] }) {
            return (
              <div>
                {items.map((item, idx) => <div key={idx}><input defaultValue={item} /></div>)}
                {items.map((item, idx) => <CustomRow key={idx} label={item} />)}
              </div>
            )
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.filter((f) => f.code === "react-index-key-stateful-list").length).toBe(2)
    assertLegibleResult(bad)

    const good = await verifyReconcileHydration([
      {
        path: "src/Rows.tsx",
        code: `
          function StaticBadge({ label }: { label: string }) {
            return <span>{label}</span>
          }
          export function Rows({ items }: { items: string[] }) {
            return (
              <div>
                {items.map((item, idx) => <StaticBadge key={idx} label={item} />)}
              </div>
            )
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-hydration-nondeterministic-render: flags direct render reads and passes effect/handler reads", async () => {
    const bad = await verifyReconcileHydration([
      {
        path: "src/Clock.tsx",
        code: `
          export function Clock() {
            const now = Date.now()
            const dt = new Date()
            const r = Math.random()
            const w = window.innerWidth
            const host = navigator.userAgent
            const saved = localStorage.getItem("k")
            const title = document.title
            return <div>{now}{dt.toISOString()}{r}{w}{host}{saved}{title}</div>
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.filter((f) => f.code === "react-hydration-nondeterministic-render").length).toBe(7)
    assertLegibleResult(bad)

    const good = await verifyReconcileHydration([
      {
        path: "src/Clock.tsx",
        code: `
          export function Clock({ iso }: { iso: string }) {
            useEffect(() => {
              void window.innerWidth
              void document.title
            }, [])
            const handleSave = () => {
              localStorage.setItem("k", iso)
            }
            const copy = async () => {
              await navigator.clipboard.writeText(iso)
            }
            return <button onClick={handleSave} onDoubleClick={copy}>{new Date(iso).toUTCString()}</button>
          }
        `,
      },
      {
        path: "src/NativeClock.tsx",
        code: `
          import { Text } from "react-native"
          export function NativeClock() {
            return <Text>{Date.now()}</Text>
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-activity-hidden-effect-assumption: flags timer child without mode awareness and passes aware child", async () => {
    const bad = await verifyReconcileHydration([
      {
        path: "src/Poller.tsx",
        code: `
          function PollingWidget() {
            useEffect(() => {
              const id = setInterval(() => {}, 1000)
              return () => clearInterval(id)
            }, [])
            return <div>poll</div>
          }
          export function App() {
            return <Activity mode="hidden"><PollingWidget /></Activity>
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.some((f) => f.code === "react-activity-hidden-effect-assumption")).toBe(true)
    assertLegibleResult(bad)

    const good = await verifyReconcileHydration([
      {
        path: "src/Poller.tsx",
        code: `
          function PollingWidget({ mode }: { mode: string }) {
            useEffect(() => {
              if (mode === "hidden") return
              const id = setInterval(() => {}, 1000)
              return () => clearInterval(id)
            }, [mode])
            return <div>poll</div>
          }
          export function App() {
            return <Activity mode="hidden"><PollingWidget mode="hidden" /></Activity>
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-flight-non-serializable-prop: flags non-serializable RSC props and passes JSON / server actions", async () => {
    const bad = await verifyReconcileHydration([
      {
        path: "src/Widget.tsx",
        code: `"use client"\nexport function Widget(props: Record<string, unknown>) { return <div /> }`,
      },
      {
        path: "src/Page.tsx",
        code: `
          import { Widget } from "./Widget"
          export default async function Page() {
            return <Widget onDone={() => {}} map={new Map()} set={new Set()} wm={new WeakMap()} tok={Symbol("x")} />
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.filter((f) => f.code === "react-flight-non-serializable-prop").length).toBe(5)
    assertLegibleResult(bad)

    const good = await verifyReconcileHydration([
      {
        path: "src/Widget.tsx",
        code: `"use client"\nexport function Widget(props: Record<string, unknown>) { return <div /> }`,
      },
      {
        path: "src/Page.tsx",
        code: `
          import { Widget } from "./Widget"
          export default async function Page() {
            return <Widget title="ok" count={3} action={async () => { "use server"; return 1 }} />
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })

  test("react-flush-sync-reentry: flags flushSync in render/effect and passes event handler", async () => {
    const bad = await verifyReconcileHydration([
      {
        path: "src/Sync.tsx",
        code: `
          export function Sync() {
            useEffect(() => {
              flushSync(() => {})
            }, [])
            return <div />
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.findings.some((f) => f.code === "react-flush-sync-reentry")).toBe(true)
    assertLegibleResult(bad)

    const good = await verifyReconcileHydration([
      {
        path: "src/Sync.tsx",
        code: `
          export function Sync() {
            const handleClick = () => {
              flushSync(() => {})
            }
            return <button onClick={handleClick}>Go</button>
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
  })
})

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
