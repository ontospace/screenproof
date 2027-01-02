import { describe, expect, test } from "bun:test"
import { verifyReactComponent, verifyReactTree } from "../src/verify/react"
import { verifyReactComponent as portableReact } from "../src/verify/react/portable"

const check = async (source: string, opts: Parameters<typeof verifyReactComponent>[1] = {}) => verifyReactComponent(source, { fileName: "Probe.tsx", ...opts })

describe("React proof depth", () => {
  test("only credits rules with an examined obligation", async () => {
    const report = await portableReact("export const Plain = () => <p>Nothing to check</p>")
    expect(report.ok).toBe(true)
    expect(report.checked).toEqual([])
    expect(report.proofLevel).toBe("unverified")

    const partial = await check(`
      export function Good() { const r = useRef(0); return <p>{r.current}</p> }
      export function Opaque() { useUnspecified(); return <p /> }
    `)
    expect(partial.inconclusive).toBe(true)
    expect(partial.checked.find((c) => c.ruleId === "react/hook-order")).toMatchObject({ incomplete: true, level: "unverified" })
    expect(partial.findings.find((f) => f.code === "opaque-hook-unmodeled")).toMatchObject({ component: "Opaque", level: "unverified" })
  })

  test("hook traces resolve import, property, and helper aliases without conflating lexical shadows", async () => {
    const source = (body: string) => `
      import * as R from "react"
      import { useRef as hidden } from "react"
      const { useState: slot } = R
      const bridge = () => { const read = hidden; return read(0) }
      export function Aliases({ ready }: { ready: boolean }) {
        ${body}
        return <div />
      }
    `
    const unsafe = await check(source("if (ready) bridge(); else slot(0)"))
    expect(unsafe.findings.find((f) => f.code === "hook-slot-aliased-conditional")).toMatchObject({
      component: "Aliases",
      level: "static-ir-proved",
      counterexample: expect.stringContaining("useRef"),
    })
    expect(unsafe.findings.find((f) => f.code === "hook-slot-conditional")?.counterexample).toContain("useState")

    const fixed = await check(source("bridge(); slot(0); if (ready && !ready) hidden(0); if (ready) { const hidden = (v: number) => v; hidden(1) }"))
    expect(fixed.findings).toEqual([])
    expect(fixed.checked.find((c) => c.ruleId === "react/hook-order")).toMatchObject({ count: 2, level: "static-ir-proved" })
  })

  test("reduces the reachable setter queue with captured state and excludes mutually exclusive updates", async () => {
    const source = (body: string) => `
      export function Counter({ choice }: { choice: boolean }) {
        const [count, original] = useState(3)
        const replace = original
        const amount = count
        const click = () => { ${body} }
        return <button onClick={click}>{count}</button>
      }
    `
    const damaged = await check(source("if (choice) replace(amount + 1); replace(amount + 2)"))
    expect(damaged.findings.find((f) => f.code === "batched-lost-update")).toMatchObject({
      component: "Counter",
      level: "static-ir-proved",
      counterexample: expect.stringContaining("replacement queue yields 5; functional queue yields 6"),
    })
    const safe = await check(source("if (choice) replace(amount + 1); else replace(amount + 2)"))
    expect(safe.findings.filter((f) => f.code === "batched-lost-update")).toEqual([])
    expect(safe.checked.find((c) => c.ruleId === "react/lost-updates")?.count).toBe(2)
  })

  test("cleanup must cancel the flag and controller captured by the same continuation", async () => {
    const source = (cleanup: string, body: string) => `
      export function Loader() {
        const [result, setResult] = useState<string | null>(null)
        useEffect(() => {
          let shouldAccept = true
          let unrelated = true
          const request = new AbortController()
          const other = new AbortController()
          async function work() {
            ${body}
          }
          void work()
          return () => { ${cleanup} }
        }, [])
        return <p>{result}</p>
      }
    `
    const guard = "await load(); if (shouldAccept && !request.signal.aborted) setResult('done')"
    const safe = await check(source("shouldAccept = false; request.abort()", guard))
    expect(safe.findings.filter((f) => f.code === "async-unmount-race")).toEqual([])
    expect(safe.checked.find((c) => c.ruleId === "react/async-unmount-race")).toMatchObject({ count: 1, level: "static-ir-proved" })

    const disconnected = await check(source("unrelated = false; other.abort()", guard))
    expect(disconnected.findings.find((f) => f.code === "async-unmount-race")).toMatchObject({
      component: "Loader",
      level: "static-ir-proved",
      counterexample: expect.stringContaining("unmount -> await resumes"),
    })
    const stale = await check(source("shouldAccept = false; request.abort()", "if (!shouldAccept || request.signal.aborted) return; await load(); setResult('done')"))
    expect(stale.findings.find((f) => f.code === "async-unmount-race")?.counterexample).toContain("await resumes")
  })

  test("models promise chain order and guards after whichever callback mutates the flag", async () => {
    const report = await check(`
      export function Chained() {
        const [data, assign] = useState("")
        useEffect(() => {
          let expired = false
          load().then(() => { expired = false }).then(() => { if (!expired) assign("late") })
          return () => { expired = true }
        }, [])
        return <p>{data}</p>
      }
    `)
    expect(report.findings.find((f) => f.code === "async-unmount-race")?.counterexample).toMatch(/unmount.*then resumes.*then resumes/)
  })

  test("teardown follows the exact resource identity, callback, receiver, capture, and cleanup path", async () => {
    const source = (body: string) => `
      export function Watcher({ live }: { live: boolean }) {
        useEffect(() => {
          const listener = () => {}
          window.addEventListener("scroll", listener, true)
          const timer = setInterval(listener, 300)
          const alias = timer
          return () => { ${body} }
        }, [live])
        return <div />
      }
    `
    const safe = await check(source('clearInterval(alias); window.removeEventListener("scroll", listener, true)'))
    expect(safe.findings.filter((f) => f.code === "strictmode-resource-leak")).toEqual([])
    expect(safe.checked.find((c) => c.ruleId === "react/strict-mode-idempotency")).toMatchObject({ count: 2, level: "static-ir-proved" })
    const unsafe = await check(source('if (live) clearInterval(alias); window.removeEventListener("scroll", listener, false)'))
    const leaks = unsafe.findings.filter((f) => f.code === "strictmode-resource-leak")
    expect(leaks).toHaveLength(2)
    expect(leaks.some((f) => f.counterexample?.includes("live=false"))).toBe(true)
  })

  test("checks real IEEE-754 transitions and leaves missing or stopped SMT work incomplete", async () => {
    const safe = `
      export function StepDown() {
        const [n, setN] = useState(8.75)
        useEffect(() => {
          const current = n
          if (current >= 0.5) setN(current - 0.25)
        }, [n])
        return <span>{n}</span>
      }
    `
    const result = await check(safe, { maxBmcDepth: 4, timeoutMs: 5000 })
    expect(result.termination).toMatchObject({ status: "proved", reason: "ranking-function", level: "smt-proved" })
    expect(result.receipts.map((r) => [r.ruleId, r.status, r.assertionCount])).toEqual([
      ["react/effect-termination", "unsat", 3],
      ["react/effect-termination", "unsat", 3],
    ])
    const unavailable = await check(safe, { maxBmcDepth: 4, z3Path: "/missing-screenproof-z3" })
    expect(unavailable.termination.status).toBe("inconclusive")
    expect(unavailable.checked.find((c) => c.ruleId === "react/effect-termination")?.incomplete).toBe(true)
    expect(unavailable.receipts).toEqual([])
    const cancelled = await check(safe, { signal: AbortSignal.abort() })
    expect(cancelled.checked).toEqual([])
    expect(cancelled.proofLevel).toBe("unverified")
  })

  test("cannot pass a ranking using a disconnected guard or mistaking negative fractional truncation", async () => {
    const unsafe = await check(
      `
      export function Unbounded() {
        const [n, setN] = useState(0)
        useEffect(() => {
          if (n > 0) console.log(n)
          setN(n - 0.75)
        }, [n])
        return <p>{n}</p>
      }
    `,
      { maxBmcDepth: 4 }
    )
    expect(unsafe.termination).toMatchObject({ status: "fail", level: "bounded-model-checked" })
    expect(unsafe.findings.find((f) => f.code === "effect-infinite-loop")?.counterexample).toBe("0 -> -0.75 -> -1.5 -> -2.25 -> -3")
    const actualTrunc = await check(
      `
      export function Truncated() {
        const [n, setN] = useState(-0.75)
        useEffect(() => { if (Object.is(Math.trunc(n), -0)) setN(-1) }, [n])
        return <p>{n}</p>
      }
    `,
      { skipSmt: true }
    )
    expect(actualTrunc.termination).toMatchObject({ status: "proved", reason: "fixed-point" })
  })

  test("keeps omitted dependencies visible through aliases and supports the same observed projection", async () => {
    const source = (deps: string) => `
      export function Subscription(props: { settings: { token: string } }) {
        const { token: value } = props.settings
        function report() { console.log(value) }
        useEffect(() => { report() }, ${deps})
        return <div />
      }
    `
    const stale = await check(source("[]"))
    expect(stale.findings.find((f) => f.code === "missing-effect-dep")).toMatchObject({
      component: "Subscription",
      level: "static-ir-proved",
      counterexample: expect.stringContaining("value"),
    })
    const current = await check(source("[props.settings.token]"))
    expect(current.findings.filter((f) => f.code === "missing-effect-dep")).toEqual([])
    expect(current.checked.find((c) => c.ruleId === "react/effect-termination")?.incomplete).toBeUndefined()
  })

  test("replays render-phase writes and quiescent store reads by reference", async () => {
    const source = (statement: string, snapshot: string) => `
      const payload = { ready: true }
      const expose = () => ${snapshot}
      function update(arg: { current: number }) { ${statement} }
      export function Status() {
        const ref = useRef(0)
        const alias = ref
        update(alias)
        const status = useSyncExternalStore(listen, expose)
        return <div>{ref.current}{String(status.ready)}</div>
      }
    `
    const unsafe = await check(source("arg.current++", "({ ready: true })"))
    expect(unsafe.findings.find((f) => f.code === "use-ref-render-mutation")).toMatchObject({
      component: "Status",
      level: "static-ir-proved",
      counterexample: expect.stringContaining("ref.current: 1 -> 2"),
    })
    expect(unsafe.findings.find((f) => f.code === "sync-store-unstable-snapshot")?.counterexample).toMatch(/Object.is\(object#\d+, object#\d+\) = false/)
    const fixed = await check(source("arg.current = 7", "payload"))
    expect(fixed.findings).toEqual([])
    expect(fixed.checked.find((c) => c.ruleId === "react/ref-purity")?.count).toBe(1)
    expect(fixed.checked.find((c) => c.ruleId === "react/sync-external-store-stability")?.count).toBe(1)
  })

  test("follows JSX returned by a mapper and keys derived from the true index binding", async () => {
    const source = (expr: string) => `
      export function Rows({ items }: { items: { id: string; name: string }[] }) {
        const createRow = (entry: { id: string; name: string }, position: number) => {
          const unrelated = entry.id
          return <article key={${expr}}><span>{entry.name}</span></article>
        }
        const rows = items.map(createRow)
        return <section>{rows}</section>
      }
    `
    const unsafe = await check(source("position + 100"))
    expect(unsafe.findings.find((f) => f.code === "unstable-list-key")).toMatchObject({
      component: "Rows",
      level: "static-ir-proved",
      counterexample: 'item unchanged; position 0 -> key "100"; position 1 -> key "101"',
    })
    const safe = await check(source("unrelated"))
    expect(safe.findings.filter((f) => f.code === "unstable-list-key")).toEqual([])
    expect(safe.checked.find((c) => c.ruleId === "react/unstable-list-key")).toMatchObject({ count: 1, level: "static-ir-proved" })
  })

  test("checks composed providers by actual context identity and resolves supplied lazy modules", async () => {
    const tree = async (root: string, fallback: string) =>
      verifyReactTree({
        rootComponent: "App",
        compositionOnly: true,
        components: [
          {
            name: "App",
            fileName: "App.tsx",
            source: `
          import React from "react"
          import { Current, Other } from "./contexts"
          const Element = React.lazy(() => import("./Leaf"))
          export function App() { return ${root} }
        `,
          },
          {
            name: "contexts",
            fileName: "contexts.ts",
            source: `
          import { createContext } from "react"
          export const Current = createContext<{ title: string } | null>(${fallback})
          export const Other = createContext({ title: "other" })
        `,
          },
          {
            name: "Leaf",
            fileName: "Leaf.tsx",
            source: `
          import { useContext as consume } from "react"
          import { Current as Selected } from "./contexts"
          export default function Leaf() { const view = consume(Selected); return <p>{view!.title}</p> }
        `,
          },
        ],
      })
    const wrong = await tree('<Other.Provider value={{ title: "ok" }}><Element /></Other.Provider>', "null")
    expect(wrong.findings.find((f) => f.code === "missing-context-provider")).toMatchObject({
      fileName: "/Leaf.tsx",
      component: "Leaf",
      level: "static-ir-proved",
      counterexample: "App -> Leaf",
    })
    const right = await tree('<Current.Provider value={{ title: "ok" }}><Element /></Current.Provider>', "null")
    expect(right.findings).toEqual([])
    expect(right.checked.find((c) => c.ruleId === "react/provider-key-composition")).toMatchObject({ count: 1, level: "static-ir-proved" })
    const fallback = await tree("<Element />", '{ title: "fallback" }')
    expect(fallback.findings).toEqual([])
    expect(fallback.checked.find((c) => c.ruleId === "react/provider-key-composition")?.incomplete).toBeUndefined()
  })
})

describe("React transition witness controls", () => {
  test("replays the reported state queue against the source callback with actual JS numbers", async () => {
    const source = (initial: number) => `
      function Replay() {
        const [value, set] = useState(${initial})
        const action = () => { set(value + 1); set(value + 2) }
        register(action)
        return null
      }
    `
    const executeSource = (initial: number): readonly number[] => {
      const values: number[] = []
      let captured: (() => void) | undefined
      const js = new Bun.Transpiler({ loader: "ts" }).transformSync(source(initial))
      const setup = Function("useState", "register", `${js}; Replay()`)
      setup(
        (state: number) => [state, (v: number) => values.push(v)],
        (action: () => void) => {
          captured = action
        }
      )
      captured?.()
      return values
    }
    const asReact = (initial: number) => source(initial).replace("register(action)", "return <button onClick={action} />").replace("        return null", "")
    const initial = 9007199254740989
    const values = executeSource(initial)
    const expected = initial + 1 + 2
    const unsafe = await check(asReact(initial))
    expect(unsafe.findings.find((f) => f.code === "batched-lost-update")?.counterexample).toContain(
      `replacement queue yields ${values.at(-1)}; functional queue yields ${expected}`
    )

    const rounded = initial + 1
    expect(executeSource(rounded).at(-1)).toBe(rounded + 1 + 2)
    const safe = await check(asReact(rounded))
    expect(safe.findings.filter((f) => f.code === "batched-lost-update")).toEqual([])
  })

  test("checks state-driven hook paths and rules out contradictory numeric predicates", async () => {
    const triggered = await check(`
      export function Conditional() {
        const [ready, set] = useState(false)
        if (ready) useRef(0)
        return <button onClick={() => set(true)} />
      }
    `)
    expect(triggered.findings.find((f) => f.code === "hook-slot-conditional")).toMatchObject({
      component: "Conditional",
      level: "static-ir-proved",
    })
    const unreachable = await check(`
      export function Contradiction({ n }: { n: number }) {
        if (n < 0 && n >= 0) useRef(0)
        useRef(0)
        return <div />
      }
    `)
    expect(unreachable.findings.filter((f) => f.code === "hook-slot-conditional")).toEqual([])
    expect(unreachable.checked.find((c) => c.ruleId === "react/hook-order")).toMatchObject({ count: 1, level: "static-ir-proved" })
  })

  test("keeps independent cleanup closures for loop-scoped resources", async () => {
    const source = (dispose: string) => `
      export function Timers() {
        useEffect(() => {
          const removers: (() => void)[] = []
          for (const timeout of [5, 10]) {
            const handle = setTimeout(() => {}, timeout)
            removers.push(() => clearTimeout(handle))
          }
          return () => { ${dispose} }
        }, [])
        return <div />
      }
    `
    const safe = await check(source("removers.forEach(remove => remove())"))
    expect(safe.findings.filter((f) => f.code === "strictmode-resource-leak")).toEqual([])
    expect(safe.checked.find((c) => c.ruleId === "react/strict-mode-idempotency")).toMatchObject({ count: 1, level: "static-ir-proved" })
    const leak = await check(source("removers[0]()"))
    expect(leak.findings.find((f) => f.code === "strictmode-resource-leak")?.counterexample).toContain('lit:number:"10"')
  })

  test("still explores effect work after a synchronous setter bails out", async () => {
    const source = (op: string) => `
      export function Feed() {
        const [count, set] = useState(0)
        useEffect(() => {
          set(count)
          queueMicrotask(() => set(${op}))
        }, [count])
        return <p>{count}</p>
      }
    `
    const loop = await check(source("count + 1"), { maxBmcDepth: 4 })
    expect(loop.termination.status).toBe("fail")
    expect(loop.findings.find((f) => f.code === "effect-infinite-loop")?.counterexample).toBe("0 -> 1 -> 2 -> 3 -> 4")
    const fixed = await check(source("count"), { maxBmcDepth: 4 })
    expect(fixed.termination.status).toBe("proved")
  })

  test("strict identity distinguishes new mapped arrays with the same contents", async () => {
    const report = await check(`
      export function Snapshot() {
        const value = useSyncExternalStore(subscribe, () => [0, 1].map(n => n))
        return <div>{value.length}</div>
      }
    `)
    expect(report.findings.find((f) => f.code === "sync-store-unstable-snapshot")).toMatchObject({
      level: "static-ir-proved",
      counterexample: expect.stringContaining("Object.is"),
    })
  })
})

test("checks retired effect generations when a dependency changes before a pending callback settles", async () => {
  const source = (cancel: string) => `
    export function Reload() {
      const [current, select] = useState(false)
      const [label, show] = useState("")
      const latest = useRef(current)
      latest.current = current
      useEffect(() => {
        let invalid = false
        load().then(() => { if (!invalid) show("finished") })
        return () => { ${cancel} }
      }, [current])
      return <button onClick={() => select(true)}>{label}</button>
    }
  `
  const unsafe = await check(source("if (latest.current === current) invalid = true"))
  expect(unsafe.findings.find((f) => f.code === "async-unmount-race")?.counterexample).toContain("dependency change -> cleanup -> then resumes")
  const safe = await check(source("invalid = true"))
  expect(safe.findings.filter((f) => f.code === "async-unmount-race")).toEqual([])
})

test("finds position-derived keys whose behavior differs only on a distant branch", async () => {
  const result = await check(`
    export function Rows({ items }: { items: { id: string }[] }) {
      return <main>{items.map((row, position) => position === 100
        ? <div key={"special-" + position} />
        : <div key={row.id} />)}</main>
    }
  `)
  const instability = result.findings.find((f) => f.code === "unstable-list-key" && f.counterexample?.includes("100"))
  expect(instability).toMatchObject({ level: "static-ir-proved", component: "Rows" })
  expect(instability?.counterexample).toContain("same item")
})

test("solves and replays a symbolic replacement queue with actual IEEE-754 terms", async () => {
  const result = await check(
    `
    export function Count({ initial }: { initial: number }) {
      const [count, set] = useState(initial)
      return <button onClick={() => { set(count + 1); set(count + 1) }} />
    }
  `,
    { timeoutMs: 5000 }
  )
  expect(result.findings.find((f) => f.code === "batched-lost-update")).toMatchObject({
    component: "Count",
    level: "smt-proved",
    counterexample: expect.stringContaining("replacement queue yields 1; functional queue yields 2 with initial=0"),
  })
  expect(result.receipts.some((r) => r.ruleId === "react/lost-updates" && r.status === "sat")).toBe(true)
})

test("keeps hook-order paths through unknown hook returns inconclusive", async () => {
  const result = await check("export function Panel({on}: {on: boolean}) {const active=useUnknown() && on; return active ? useOther() : null}")
  expect(result.findings.filter((f) => f.code === "hook-slot-conditional")).toEqual([
    expect.objectContaining({
      level: "unverified",
      severity: "inconclusive",
      message: expect.stringContaining("useOther"),
    }),
  ])
  expect(result.checked.find((c) => c.ruleId === "react/hook-order")).toMatchObject({ level: "unverified", incomplete: true })
})
