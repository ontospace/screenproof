import { describe, expect, test } from "bun:test"
import { verifyCommitOrder, verifyRefsLifecycle, verifySyncStore } from "../src/verify/deep/react-tree"

const snapshots = (body: string) => [
  {
    path: "Panel.tsx",
    code: `
    import * as UI from "react"
    const connect = (_: () => void) => () => {}
    const cached = { value: 4 }
    const inspect = (flag: boolean) => { ${body} }
    export function Panel({ flag }: { flag: boolean }) {
      return <output>{UI.useSyncExternalStore(connect, () => inspect(flag)).value}</output>
    }
  `,
  },
]

describe("deep React source transition evidence", () => {
  test("compares snapshots after executing aliases and conditional branches", async () => {
    const unsafe = await verifySyncStore(snapshots("if (flag) { const formed = { value: 4 }; return formed } return cached"))
    const hit = unsafe.findings.find((f) => f.code === "react-sync-store-unstable-snapshot")
    expect(hit).toMatchObject({ component: "Panel", file: "Panel.tsx", severity: "error", level: "smt-proved" })
    expect(hit?.counterexample).toMatch(/Object.is\(object#\d+, object#\d+\) = false.*flag=true/)
    expect(unsafe.proved.some((p) => p.ruleId === "deep/react/react-sync-store-unstable-snapshot")).toBe(false)
    const safe = await verifySyncStore(snapshots("if (flag) { const alias = cached; return alias } return cached"))
    expect(safe.findings).toHaveLength(0)
    expect(safe.proved).toContainEqual(
      expect.objectContaining({
        ruleId: "deep/react/react-sync-store-unstable-snapshot",
        level: "smt-proved",
        subject: expect.stringContaining("Panel (Panel.tsx:"),
      })
    )
  })

  test("replays the registered listener identity through Strict Mode cleanup", async () => {
    const source = (clear: string) => [
      {
        path: "Screen.tsx",
        code: `
        import { useSyncExternalStore as useData } from "react"
        const listeners = new Set<() => void>()
        const wrong = () => {}
        const wire = (cb: () => void) => {
          const sameSet = listeners
          sameSet.add(cb)
          return () => { sameSet.delete(${clear}) }
        }
        const data = () => NaN
        export function Screen() { useData(wire, data); return <span /> }
      `,
      },
    ]
    const bad = await verifySyncStore(source("wrong"))
    expect(bad.findings.find((f) => f.code === "react-sync-store-subscribe-leak")).toMatchObject({
      component: "Screen",
      severity: "error",
      counterexample: expect.stringContaining("cleanup leaves 1"),
    })
    const good = await verifySyncStore(source("cb"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-sync-store-subscribe-leak", level: "smt-proved" }))
    expect(good.receipts).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-sync-store-subscribe-leak", engine: "bayleaf" }))
  }, 30_000)

  test("observes writes after an earlier notification, while dead branches and no-op writes pass", async () => {
    const source = (write: string) => [
      {
        path: "Counter.tsx",
        code: `
        import { useSyncExternalStore as watch } from "react"
        const listeners = new Set<() => void>()
        let count = 0
        const subscribe = (cb: () => void) => { listeners.add(cb); return () => { listeners.delete(cb) } }
        const inform = () => { for (const f of listeners) f() }
        export function change(value: number) { ${write} }
        export function Counter() { return <span>{watch(subscribe, () => count)}</span> }
      `,
      },
    ]
    const unsafe = await verifySyncStore(source("inform(); if (value > 2) { count = value }"))
    expect(unsafe.findings).toContainEqual(
      expect.objectContaining({
        code: "react-sync-store-silent-mutation",
        component: "change",
        level: "smt-proved",
        counterexample: expect.stringContaining("no later listener call"),
      })
    )
    const safe = await verifySyncStore(source("if (value > 2) { count = value; inform() } else if (value > 2) count = NaN"))
    expect(safe.findings).toHaveLength(0)
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-sync-store-silent-mutation", level: "smt-proved" }))
  }, 30_000)

  test("traces imported commit effects, reached branches and exact heap aliases", async () => {
    const source = (visible: string) => [
      {
        path: "App.tsx",
        code: `
        import { useLayoutEffect as measure, useRef as makeRef } from "react"
        function Child({ refSlot }: { refSlot: { current: { size: number } | null } }) {
          const local = refSlot
          measure(() => { console.log(local.current?.size) }, [])
          return null
        }
        export function App({ on }: { on: boolean }) {
          const value = makeRef<{ size: number } | null>(null)
          measure(() => { if (on) value.current = { size: 2 } }, [on])
          return ${visible} ? <Child refSlot={value} /> : null
        }
      `,
      },
    ]
    const unsafe = await verifyCommitOrder(source("on"))
    const bad = unsafe.findings.find((f) => f.code === "commit-order-child-reads-parent-layout")
    expect(bad).toMatchObject({ component: "Child", file: "App.tsx", level: "smt-proved" })
    expect(bad?.counterexample).toContain("on=true")
    expect(bad?.witness).toHaveLength(2)
    const unreachable = await verifyCommitOrder(source("!on && on"))
    expect(unreachable.findings).toHaveLength(0)
  }, 30_000)

  test("uses the detach phase to distinguish stale cleanup from a captured node", async () => {
    const source = (read: string) => [
      {
        path: "Slot.tsx",
        code: `
        import { useEffect as after, useRef as box } from "react"
        export function Slot() {
          const element = box(null)
          const a = element
          after(() => { const captured = a.current; return () => { console.log(${read}) } }, [])
          return <div ref={element} />
        }
      `,
      },
    ]
    const unsafe = await verifyRefsLifecycle(source("a.current"))
    expect(unsafe.findings).toContainEqual(
      expect.objectContaining({
        code: "react-cleanup-stale-ref-read",
        component: "Slot",
        severity: "warning",
        counterexample: expect.stringContaining("cleanup reads null"),
      })
    )
    const safe = await verifyRefsLifecycle(source("captured"))
    expect(safe.findings).toHaveLength(0)
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-cleanup-stale-ref-read", level: "smt-proved" }))
  })

  test("records an opaque selector as incomplete even when a sibling snapshot succeeds", async () => {
    const result = await verifySyncStore([
      {
        path: "App.tsx",
        code: `
      import {useSyncExternalStore as watch} from "react"
      declare function readRemote(): string
      const noop = () => () => {}
      export function App() { watch(noop, () => 1); watch(noop, readRemote); return <main/> }
    `,
      },
    ])
    expect(result.checked).toContainEqual(
      expect.objectContaining({
        ruleId: "deep/react/react-sync-store-unstable-snapshot",
        count: 1,
        incomplete: true,
        level: "unverified",
      })
    )
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        code: "react-sync-store-unstable-snapshot",
        severity: "inconclusive",
        level: "unverified",
      })
    )
  })
})
