// React contract verification tests: reconciliation and hydration.
import { describe, expect, test } from "bun:test"
import { verifyReconcileHydration } from "../src/verify/deep/react-tree/reconcile-hydration"
import { assertLegibleResult } from "./helpers/react-contract-asserts"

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
