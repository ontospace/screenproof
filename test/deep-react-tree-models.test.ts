import { describe, expect, test } from "bun:test"
import { verifyBailoutContracts, verifyConcurrent, verifyIdentityLeak, verifyPingPong, verifyReconcileHydration, verifyTransitionsSuspense } from "../src/verify/deep/react-tree"

describe("deep React composed source models", () => {
  test("checks checks after an awaited helper and ignores dead or shadowed writes", async () => {
    const code = (write: string) => [
      {
        path: "Panel.tsx",
        code: `
      import * as React from "react"
      export function Panel({ go }: { go: boolean }) {
        const [, save] = React.useState(0)
        const [, later] = React.useTransition()
        const alias = save
        const commit = () => alias(1)
        const submit = () => later(async () => {
          if (!go) return
          await Promise.resolve(1)
          ${write}
        })
        return <button onClick={submit} />
      }
    `,
      },
    ]
    const bad = await verifyTransitionsSuspense(code("commit()"))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "react-transition-post-await-scope-loss",
        level: "smt-proved",
        component: "Panel",
        counterexample: expect.stringContaining("go=true"),
      })
    )
    const good = await verifyTransitionsSuspense(code("if (!go) alias(2); later(commit)"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-transition-post-await-scope-loss", level: "smt-proved" }))
  }, 30_000)

  test("replays the mounted reducer through aliases, guards and returns", async () => {
    const program = (code: string) => [
      {
        path: "Counter.tsx",
        code: `
      import { useReducer as fold } from "react"
      function reduce(s: { n: number }, command: { set: boolean }) {
        const a = s
        ${code}
      }
      export function Counter() { const [value] = fold(reduce, {n: 0}); return <span>{value.n}</span> }
    `,
      },
    ]
    const bad = await verifyBailoutContracts(program("if (command.set) { a.n = 1; return a } return { ...a }"))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "react-reducer-inplace-mutation-bailout",
        component: "Counter",
        level: "smt-proved",
        counterexample: expect.stringContaining("Object.is(oldState, nextState) is true"),
      })
    )
    const good = await verifyBailoutContracts(program("if (command.set) return { ...a, n: 1 }; return a"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-reducer-inplace-mutation-bailout", level: "smt-proved" }))
  }, 30_000)

  test("reports a memo comparator that misses an observable signed-zero change", async () => {
    const code = (cmp: string) => [
      {
        path: "Readout.tsx",
        code: `
      import { memo as freeze } from "react"
      export const Readout = freeze(({ reading }: { reading: number }) => <output>{1 / reading}</output>, (prev, next) => ${cmp})
    `,
      },
    ]
    const bad = await verifyBailoutContracts(code("prev.reading === next.reading"))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "react-memo-unsafe-comparator",
        level: "smt-proved",
        counterexample: expect.stringContaining("=-0"),
      })
    )
    const good = await verifyBailoutContracts(code("Object.is(prev.reading, next.reading)"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-memo-unsafe-comparator" }))
  }, 30_000)

  test("reconciles a reused instance against a fresh mount after an entity change", async () => {
    const files = (key: string) => [
      {
        path: "App.tsx",
        code: `
        import { Editor as Child } from "./Editor"
        export function App({ entityId }: { entityId: string }) { return <Child ${key} initial={entityId}/> }
      `,
      },
      {
        path: "Editor.tsx",
        code: `
        import { useState as slot } from "react"
        export function Editor({ initial }: { initial: string }) { const [value] = slot(initial); return <input value={value}/> }
      `,
      },
    ]
    const bad = await verifyIdentityLeak(files(""))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "identity-leak-missing-key",
        level: "smt-proved",
        counterexample: expect.stringMatching(/renders "(.*?)", while a fresh mount renders "(?!\1")[^"]*"/),
      })
    )
    const good = await verifyIdentityLeak(files("key={entityId}"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/identity-leak-missing-key" }))
  })

  test("checks output across actual SSR/client environments and ignores an unused clock read", async () => {
    const source = (payload: string) => [
      {
        path: "App.tsx",
        code: `
      export function App() { const now = Date.now(); return <p>{${payload}}</p> }
    `,
      },
    ]
    const bad = await verifyReconcileHydration(source("now"), { renderEnvironment: "both" })
    expect(bad.findings).toContainEqual(expect.objectContaining({ code: "react-hydration-nondeterministic-render", level: "smt-proved" }))
    const good = await verifyReconcileHydration(source('"stable"'), { renderEnvironment: "both" })
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-hydration-nondeterministic-render" }))
  }, 30_000)

  test("composes a recursively nested Server to Client wire prop", async () => {
    const source = (thing: string) => [
      { path: "App.tsx", code: `import { Form as Widget } from "./Client"; export function App() { return <Widget data={{ arbitrary: [${thing}] }}/>} ` },
      { path: "Client.tsx", code: `"use client"; export function Form({ data }: { data: unknown }) { return <button /> }` },
    ]
    const bad = await verifyReconcileHydration(source("() => 1"))
    expect(bad.findings).toContainEqual(expect.objectContaining({ code: "react-flight-non-serializable-prop", level: "smt-proved", component: "App" }))
    const good = await verifyReconcileHydration(source('["value", 1]'))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-flight-non-serializable-prop", level: "smt-proved" }))
  }, 30_000)

  test("traces actual promise reads only under mounted boundaries", async () => {
    const source = (mounted: string) => [
      {
        path: "App.tsx",
        code: `
        import { Suspense as Loading, use as unwrap } from "react"
        import { ErrorBoundary as Catch } from "react-error-boundary"
        declare function load(): Promise<number>
        function Dead() { const unused = unwrap(load()); return <p>{unused}</p> }
        function Child({data}: {data: Promise<number>}) { const value = unwrap(data); return <span>{value}</span> }
        export function App({ data }: {data: Promise<number>}) { return ${mounted} }
      `,
      },
    ]
    const unsafe = await verifyConcurrent(source("<Child data={data} />"))
    expect(unsafe.findings.map((f) => f.code).sort()).toEqual(["concurrent-use-missing-error-boundary", "concurrent-use-missing-suspense"])
    expect(unsafe.findings.every((f) => f.component === "Child")).toBe(true)
    const safe = await verifyConcurrent(source("<Catch fallback={null}><Loading fallback={null}><Child data={data}/></Loading></Catch>"))
    expect(safe.findings).toHaveLength(0)
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/concurrent-use-promise-livelock", level: "smt-proved" }))
  })

  test("finds a reached effect cycle and passes the same allocation guarded by stable primitive dependencies", async () => {
    const source = (deps: string) => [
      {
        path: "App.tsx",
        code: `
        import { useState as slot, useEffect as run } from "react"
        function Next({ value, deliver }: {value: {count: number}; deliver: (v: {count:number}) => void}) {
          run(() => { deliver({ ...value }); }, [${deps}])
          return <output>{value.count}</output>
        }
        export function App() { const [value, set] = slot({ count: NaN }); return <Next value={value} deliver={set}/> }
      `,
      },
    ]
    const bad = await verifyPingPong(source("value"))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "react-tree-ping-pong-divergence",
        level: "bounded-model-checked",
        component: "App",
        witness: expect.arrayContaining([expect.stringMatching(/repeats the state/)]),
      })
    )
    const good = await verifyPingPong(source("value.count"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-tree-ping-pong-divergence", level: "bounded-model-checked" }))
  })

  test("reports opaque work and no synthetic lasso when a mounted effect can call it", async () => {
    const result = await verifyPingPong([
      {
        path: "Opaque.tsx",
        code: `
      import {useEffect, useState} from "react"
      declare function unknownValue(): number
      export function Opaque() { const [n, write] = useState(0); useEffect(() => { write(unknownValue()) }, [n]); return <span>{n}</span> }
    `,
      },
    ])
    expect(result.findings).toContainEqual(expect.objectContaining({ code: "react-tree-ping-pong-divergence", severity: "inconclusive", level: "unverified" }))
    expect(result.proved).toHaveLength(0)
  })
})

describe("additional React lifecycle contracts", () => {
  test("executes position-derived keys on a real two-item reorder", async () => {
    const input = (key: string) => [
      {
        path: "List.tsx",
        code: `
      const left={id:"left"},right={id:"right"}
      export function List({reverse}: {reverse:boolean}) {
        const rows = reverse ? [right,left] : [left,right]
        return <section>{rows.map((row, position) => <input key={${key}} value={row.id}/>)}</section>
      }
    `,
      },
    ]
    const bad = await verifyReconcileHydration(input("position"))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "react-index-key-stateful-list",
        level: "smt-proved",
        counterexample: expect.stringContaining("Same item at position"),
      })
    )
    const good = await verifyReconcileHydration(input("row.id"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-unstable-or-duplicate-key", level: "smt-proved" }))
  }, 30_000)

  test("checks Activity cleanup after a reachable visibility toggle", async () => {
    const source = (cleanup: string) => [
      {
        path: "Activity.tsx",
        code: `
      import {Activity as Region, useEffect as effect} from "react"
      function Timer() {
        effect(() => { const id = setInterval(() => {}, 100); return () => { ${cleanup} } }, [])
        return <span />
      }
      export function App({ show }: { show: boolean }) {
        return <Region mode={show ? "visible" : "hidden"}><Timer /></Region>
      }
    `,
      },
    ]
    const bad = await verifyReconcileHydration(source(""))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "react-activity-hidden-effect-assumption",
        level: "smt-proved",
        counterexample: expect.stringContaining("resource remains active"),
      })
    )
    const good = await verifyReconcileHydration(source("clearInterval(id)"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-activity-hidden-effect-assumption" }))
  })

  test("distinguishes unhandled Action rejection from local recovery", async () => {
    const source = (body: string) => [
      {
        path: "Feedback.tsx",
        code: `
      import {useActionState as useForm} from "react"
      const work = async () => { ${body} }
      export function Feedback() {
        const [, submit] = useForm(work, null)
        return <form action={submit}><button /></form>
      }
    `,
      },
    ]
    const bad = await verifyTransitionsSuspense(source("await Promise.reject('offline')"))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "react-action-unhandled-failure",
        level: "smt-proved",
        counterexample: expect.stringContaining("offline"),
      })
    )
    const good = await verifyTransitionsSuspense(source("try { await Promise.reject('offline') } catch { return 'offline' }"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-action-unhandled-failure" }))
  })

  test("does not launder a stopped FP solver through a successful sibling", async () => {
    const source = [
      {
        path: "Meter.tsx",
        code: `
      import {memo} from "react"
      export const Meter = memo(({ x }: { x: number }) => <span>{1 / x}</span>, (a,b) => a.x === b.x)
      export const Text = memo(() => <span>steady</span>, (_a,_b) => true)
    `,
      },
    ]
    const result = await verifyBailoutContracts(source, { z3Path: "/missing/screenproof-z3" })
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        code: "react-memo-unsafe-comparator",
        severity: "inconclusive",
        level: "unverified",
      })
    )
    expect(result.proved.some((p) => p.ruleId === "deep/react/react-memo-unsafe-comparator" && p.subject.includes("Meter"))).toBe(false)
  })

  test("replays the actual render-phase retry limit even when the setter preserves state", async () => {
    const fixture = (expression: string) => [
      {
        path: "Retry.tsx",
        code: `
      import {useState as state} from "react"
      export function Retry({ flag }: { flag: boolean }) {
        const [value, update] = state(false)
        if (!value) update(${expression})
        return <span>{String(value)}</span>
      }
    `,
      },
    ]
    const bad = await verifyBailoutContracts(fixture("value"))
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "react-render-phase-state-adjustment",
        level: "bounded-model-checked",
        counterexample: expect.stringContaining("25 rerenders"),
      })
    )
    const good = await verifyBailoutContracts(fixture("true"))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-render-phase-state-adjustment" }))
  })
})
