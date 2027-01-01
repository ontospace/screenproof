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

  test("react-unstable-or-duplicate-key: proves unstable identities and collisions with last-write spread semantics", async () => {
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
    const keys = bad.findings.filter((f) => f.code === "react-unstable-or-duplicate-key")
    expect(keys.map((f) => f.line).sort((x, y) => x - y)).toEqual([5, 6, 7, 9])
    expect(keys.every((k) => k.severity === "error")).toBe(true)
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
          import {useState} from "react"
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

  test("react-hydration-nondeterministic-render isolates each observation on an executable SSR and browser path", async () => {
    // An unguarded first window read stops SSR, so put each cause in its own root.
    const readings = [
      "Date.now()",
      "new Date().toISOString()",
      "Math.random()",
      'typeof window==="undefined"?0:window.innerWidth',
      'typeof navigator==="undefined"?"":navigator.userAgent',
      'typeof localStorage==="undefined"?null:localStorage.getItem("k")',
      'typeof document==="undefined"?"":document.title',
    ]
    const bad = await verifyReconcileHydration(
      [
        {
          path: "src/Clock.tsx",
          code: readings
            .map(
              (expr, i) => `
      export function Clock${i}(){const value=${expr};return <div>{value}</div>}`
            )
            .join("\n"),
        },
      ],
      { renderEnvironment: "both" }
    )
    const failures = bad.findings.filter((f) => f.code === "react-hydration-nondeterministic-render" && f.severity === "error")
    expect(failures.map((f) => f.component).sort()).toEqual(readings.map((_, i) => "Clock" + i))
    assertLegibleResult(bad)

    const good = await verifyReconcileHydration(
      [
        {
          path: "src/Clock.tsx",
          code: `
        import {useEffect} from "react"
        export function Clock({stamp}:{stamp:number}){
          useEffect(()=>{void window.innerWidth; void document.title},[])
          const save=()=>localStorage.setItem("k",String(stamp))
          const copy=async()=>{await navigator.clipboard.writeText(String(stamp))}
          return <button onClick={save} onDoubleClick={copy}>{new Date(stamp).toUTCString()}</button>
        }`,
        },
      ],
      { renderEnvironment: "both" }
    )
    expect(good.findings).toEqual([])
    expect(good.proved.some((p) => p.ruleId === "deep/react/react-hydration-nondeterministic-render")).toBe(true)
    const native = await verifyReconcileHydration([
      { path: "NativeClock.tsx", code: 'import {Text} from "react-native";export function NativeClock(){return <Text>{Date.now()}</Text>}' },
    ])
    expect(native.findings).toEqual([])
  }, 60000)

  test("react-activity-hidden-effect-assumption: hiding a visible subtree must release timers, without requiring a mode prop", async () => {
    const bad = await verifyReconcileHydration([
      {
        path: "src/Poller.tsx",
        code: `
          import {Activity,useEffect} from "react"
          function PollingWidget() {
            useEffect(() => {
              setInterval(() => {}, 1000)
            }, [])
            return <div>poll</div>
          }
          export function App({hidden}:{hidden:boolean}) {
            return <Activity mode={hidden?"hidden":"visible"}><PollingWidget /></Activity>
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
          import {Activity,useEffect} from "react"
          function PollingWidget() {
            useEffect(() => {
              const id = setInterval(() => {}, 1000)
              return () => clearInterval(id)
            }, [])
            return <div>poll</div>
          }
          export function App({hidden}:{hidden:boolean}) {
            return <Activity mode={hidden?"hidden":"visible"}><PollingWidget /></Activity>
          }
        `,
      },
    ])
    expect(good.ok).toBe(true)
    expect(good.findings).toEqual([])
    expect(good.proved.some((p) => p.ruleId === "deep/react/react-activity-hidden-effect-assumption")).toBe(true)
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
    const rejected = bad.findings.filter((f) => f.code === "react-flight-non-serializable-prop")
    expect(rejected).toHaveLength(3)
    for (const name of ["onDone", "wm", "tok"]) expect(rejected.some((f) => f.severity === "error" && f.message.includes("as " + name + " "))).toBe(true)
    for (const name of ["map", "set"]) expect(bad.proved.some((p) => p.detail?.includes("as " + name + "."))).toBe(true)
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
          import {flushSync} from 'react-dom'
          import {useEffect} from 'react'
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
          import {flushSync} from 'react-dom'
          import {useEffect} from 'react'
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
