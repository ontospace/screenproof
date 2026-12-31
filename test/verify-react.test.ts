// lemmascript-exempt(test-harness): Unit and integration tests for Wave 4 W4-A React, Hydration, Signals, Lens, and RenderCost provers.
import { describe, expect, test } from "bun:test"
import { runFormalVerifiers } from "../src/verify/formal-verifiers"
import { verifyHydration } from "../src/verify/hydration/index"
import { verifyStorageLensMigration } from "../src/verify/lens/index"
import { verifyReactComponent, verifyReactTree } from "../src/verify/react/index"
import { verifyRenderCostBudget, verifyRenderCostSource } from "../src/verify/render-cost/index"
import { verifySignalSource } from "../src/verify/signals/index"

describe("P11 Deep Idiomatic React verification", () => {
  test("catches batched value-vs-functional lost updates and passes functional updaters", async () => {
    const buggy = `
      export function Counter() {
        const [count, setCount] = useState(0)
        const bump = () => {
          setCount(count + 1)
          setCount(count + 1)
        }
        return <button onClick={bump}>{count}</button>
      }
    `
    const buggyRes = await verifyReactComponent(buggy)
    expect(buggyRes.ok).toBe(false)
    expect(buggyRes.findings.some((f) => f.code === "batched-lost-update")).toBe(true)

    const clean = `
      export function Counter() {
        const [count, setCount] = useState(0)
        const bump = () => {
          setCount((c) => c + 1)
          setCount((c) => c + 1)
        }
        return <button onClick={bump}>{count}</button>
      }
    `
    const cleanRes = await verifyReactComponent(clean)
    expect(cleanRes.ok).toBe(true)
    expect(cleanRes.findings.some((f) => f.code === "batched-lost-update")).toBe(false)
  })

  test("detects async unmount race without cleanup and passes cancelled cleanup", async () => {
    const buggy = `
      export function UserCard({ id }: { id: string }) {
        const [user, setUser] = useState(null)
        useEffect(() => {
          fetch("/api/users/" + id).then((r) => {
            setUser(r)
          })
        }, [id])
        return <div>{user}</div>
      }
    `
    const buggyRes = await verifyReactComponent(buggy)
    expect(buggyRes.ok).toBe(false)
    expect(buggyRes.findings.some((f) => f.code === "async-unmount-race")).toBe(true)
    expect(buggyRes.findings.some((f) => f.code === "strictmode-resource-leak")).toBe(true)

    const clean = `
      export function UserCard({ id }: { id: string }) {
        const [user, setUser] = useState(null)
        useEffect(() => {
          let cancelled = false
          const ctrl = new AbortController()
          fetch("/api/users/" + id, { signal: ctrl.signal }).then((r) => {
            if (!cancelled) {
              setUser(r)
            }
          })
          return () => {
            cancelled = true
            ctrl.abort()
          }
        }, [id])
        return <div>{user}</div>
      }
    `
    const cleanRes = await verifyReactComponent(clean)
    expect(cleanRes.ok).toBe(true)
    expect(cleanRes.findings.some((f) => f.code === "async-unmount-race")).toBe(false)
    expect(cleanRes.findings.some((f) => f.code === "strictmode-resource-leak")).toBe(false)
  })

  test("detects StrictMode double-mount resource leaks and passes paired teardown", async () => {
    const leaky = `
      export function Poller() {
        useEffect(() => {
          window.addEventListener("resize", () => {})
          setInterval(() => {}, 1000)
        }, [])
        return <div />
      }
    `
    const leakyRes = await verifyReactComponent(leaky)
    expect(leakyRes.ok).toBe(false)
    expect(leakyRes.findings.filter((f) => f.code === "strictmode-resource-leak").length).toBe(2)

    const clean = `
      export function Poller() {
        useEffect(() => {
          const onResize = () => {}
          window.addEventListener("resize", onResize)
          const timer = setInterval(() => {}, 1000)
          return () => {
            window.removeEventListener("resize", onResize)
            clearInterval(timer)
          }
        }, [])
        return <div />
      }
    `
    const cleanRes = await verifyReactComponent(clean)
    expect(cleanRes.ok).toBe(true)
  })

  test("classifies 4-way effect termination lattice (acyclic, ranked, infinite loop)", async () => {
    const infinite = `
      export function Spinner() {
        const [count, setCount] = useState(0)
        useEffect(() => {
          setCount(count + 1)
        }, [count])
        return <div>{count}</div>
      }
    `
    const infRes = await verifyReactComponent(infinite)
    expect(infRes.ok).toBe(false)
    expect(infRes.termination.status).toBe("fail")
    expect(infRes.findings.some((f) => f.code === "effect-infinite-loop")).toBe(true)

    const ranked = `
      export function Countdown() {
        const [n, setN] = useState(5)
        //@ screenproof decreases(n)
        useEffect(() => {
          if (n > 0) {
            setN(n - 1)
          }
        }, [n])
        return <div>{n}</div>
      }
    `
    const rankedRes = await verifyReactComponent(ranked)
    expect(rankedRes.ok).toBe(true)
    expect(rankedRes.termination.status).toBe("proved")
  })

  test("detects direct and cross-helper useRef render mutations and sync store instability", async () => {
    const refBug = `
      const bumpRef = (r: { current: number }) => {
        r.current = r.current + 1
      }
      export function ImpureRef() {
        const renderCount = useRef(0)
        bumpRef(renderCount)
        const snap = useSyncExternalStore(sub, () => ({ ok: true }))
        return <div>{renderCount.current}</div>
      }
    `
    const res = await verifyReactComponent(refBug)
    expect(res.ok).toBe(false)
    expect(res.findings.some((f) => f.code === "use-ref-render-mutation")).toBe(true)
    expect(res.findings.some((f) => f.code === "sync-store-unstable-snapshot")).toBe(true)
  })

  test("enforces fail-closed opaque hooks, deps-intent, and conditional/aliased hook invariance", async () => {
    const opaque = `
      export function DataView() {
        const data = useQuery("users")
        return <div>{data}</div>
      }
    `
    const failClosed = await verifyReactComponent(opaque)
    expect(failClosed.inconclusive).toBe(true)
    expect(failClosed.findings.some((f) => f.code === "opaque-hook-unmodeled")).toBe(true)

    const modeled = await verifyReactComponent(opaque, {
      hookSummaries: { useQuery: { pureRender: true, effects: ["inFlightFetches"], stableSnapshot: true } },
    })
    expect(modeled.inconclusive).toBe(false)

    const condHook = `
      export function BadHooks({ show }: { show: boolean }) {
        if (show) {
          const [x, setX] = useState(0)
          return <div>{x}</div>
        }
        return <div />
      }
    `
    const condRes = await verifyReactComponent(condHook)
    expect(condRes.ok).toBe(false)
    expect(condRes.findings.some((f) => f.code === "hook-slot-conditional")).toBe(true)

    const depsIntent = `
      export function Intentional({ initial }: { initial: number }) {
        //@ screenproof deps-intent(ignore: initial)
        useEffect(() => {
          console.warn(initial)
        }, [])
        return <div />
      }
    `
    const intentRes = await verifyReactComponent(depsIntent)
    expect(intentRes.findings.some((f) => f.code === "missing-effect-dep")).toBe(false)
  })

  test("verifies whole-tree Provider dominance and dynamic boundary downgrade", async () => {
    const consumer = `
      export function ThemeLabel() {
        const theme = useContext(ThemeContext)
        return <span>{theme}</span>
      }
    `
    const missingProviderRoot = `
      export function App() {
        return <div><ThemeLabel /></div>
      }
    `
    const badTree = await verifyReactTree({
      rootComponent: "App",
      components: [
        { name: "App", source: missingProviderRoot },
        { name: "ThemeLabel", source: consumer },
      ],
    })
    expect(badTree.ok).toBe(false)
    expect(badTree.findings.some((f) => f.code === "missing-context-provider")).toBe(true)

    const goodRoot = `
      export function App() {
        return <ThemeContext.Provider value="dark"><ThemeLabel /></ThemeContext.Provider>
      }
    `
    const goodTree = await verifyReactTree({
      rootComponent: "App",
      components: [
        { name: "App", source: goodRoot },
        { name: "ThemeLabel", source: consumer },
      ],
    })
    expect(goodTree.ok).toBe(true)

    const lazyRoot = `
      const LazyPage = React.lazy(() => import("./Page"))
      export function App({ children }: { children: any }) {
        return <div>{children}<LazyPage /></div>
      }
    `
    const lazyTree = await verifyReactTree({
      rootComponent: "App",
      components: [{ name: "App", source: lazyRoot }],
    })
    expect(lazyTree.proofLevel).toBe("oracle-checked")
    expect(lazyTree.inconclusive).toBe(true)
  })
})

describe("P28 HydrationProof verification", () => {
  test("catches clock, timezone, random, env branch, env-indexed external calls, and P3 nesting", async () => {
    const buggy = `
      export function Banner() {
        const now = Date.now()
        const label = new Date().toLocaleString()
        const id = Math.random()
        const width = typeof window !== "undefined" ? window.innerWidth : 0
        const ext = fetchThemeToken(id)
        return (
          <div>
            <p><div>{now}{label}{width}{ext}</div></p>
            <table><tr><td>row</td></tr></table>
          </div>
        )
      }
    `
    const res = await verifyHydration(buggy)
    expect(res.ok).toBe(false)
    expect(res.smtQuery).toContain("(declare-sort Env 0)")
    expect(res.smtQuery).toContain("env_ssr")
    expect(res.smtQuery).toContain("env_csr")
    expect(res.findings.some((f) => f.code === "hydration-clock-mismatch")).toBe(true)
    expect(res.findings.some((f) => f.code === "hydration-locale-timezone-mismatch")).toBe(true)
    expect(res.findings.some((f) => f.code === "hydration-random-mismatch")).toBe(true)
    expect(res.findings.some((f) => f.code === "hydration-env-branch")).toBe(true)
    expect(res.findings.some((f) => f.code === "hydration-external-env-call")).toBe(true)
    expect(res.findings.some((f) => f.code === "hydration-invalid-html-nesting")).toBe(true)
  })

  test("honors suppressHydrationWarning and passes pure SSR components", async () => {
    const suppressed = `
      export function Clock() {
        return <time suppressHydrationWarning>{Date.now()}</time>
      }
    `
    const supRes = await verifyHydration(suppressed)
    expect(supRes.ok).toBe(true)
    expect(supRes.suppressedFindings.length).toBeGreaterThan(0)

    const clean = `
      export function Greeting({ name }: { name: string }) {
        return <section><p>{String(name)}</p></section>
      }
    `
    const cleanRes = await verifyHydration(clean)
    expect(cleanRes.ok).toBe(true)
    expect(cleanRes.findings.length).toBe(0)

    const withExternal = `
      import { formatLabel } from "./helpers"
      export function Badge({ id }: { id: string }) {
        return <span>{formatLabel(id)}</span>
      }
    `
    const strictRes = await verifyHydration(withExternal)
    expect(strictRes.findings.some((f) => f.code === "hydration-external-env-call")).toBe(true)
    const repoRes = await verifyHydration(withExternal, { flagUnknownExternalCalls: false })
    expect(repoRes.findings.some((f) => f.code === "hydration-external-env-call")).toBe(false)
  })

  test("runFormalVerifiers skips core/hydration-proof on client-only SPA and Expo RN apps while checking explicit SSR files", async () => {
    const spaFiles = new Map<string, string>([
      ["src/Clock.tsx", `export function Clock() { return <div>{Date.now()}{window.innerWidth}</div> }`],
      ["test/snap.test.tsx", `import { renderToStaticMarkup } from "react-dom/server"\nexport const s = renderToStaticMarkup(<div />)`],
    ])
    const spaRes = await runFormalVerifiers({
      project: {
        rootDir: "/tmp/spa",
        files: [...spaFiles.keys()],
        capabilities: { ssr: false },
        readFile: (r) => spaFiles.get(r),
      },
      enabledRuleIds: new Set(["core/hydration-proof"]),
      skipSmt: true,
      skipProve: true,
    })
    expect(spaRes.coveredRuleIds.has("core/hydration-proof")).toBe(true)
    expect(spaRes.findings).toHaveLength(0)

    const expoFiles = new Map<string, string>([
      ["mobile/App.tsx", `import { Text } from "react-native"\nexport function App() { return <Text>{Date.now()}</Text> }`],
      ["server/Page.tsx", `"use client"\nexport function Page() { return <div>{Date.now()}</div> }`],
    ])
    const monoRes = await runFormalVerifiers({
      project: {
        rootDir: "/tmp/mono",
        files: [...expoFiles.keys()],
        capabilities: { ssr: true },
        readFile: (r) => expoFiles.get(r),
      },
      enabledRuleIds: new Set(["core/hydration-proof"]),
      skipSmt: true,
      skipProve: true,
    })
    expect(monoRes.findings.some((f) => f.location.startsWith("mobile/App.tsx"))).toBe(false)
    expect(monoRes.findings.some((f) => f.location.startsWith("server/Page.tsx"))).toBe(true)
  })

  test("ignores browser globals inside custom hook useEffect when scanning local helpers", async () => {
    const code = `
      const useShortcuts = () => {
        useEffect(() => {
          window.addEventListener("keydown", () => {})
        }, [])
      }
      export function Frame() {
        useShortcuts()
        return <main>ok</main>
      }
    `
    const res = await verifyHydration(code, { flagUnknownExternalCalls: false })
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
  })
})

describe("P29 SignalProof TS extractor", () => {
  test("detects diamond glitch under push-naive and passes under epoch scheduler", async () => {
    const solidDiamond = `
      const [a, setA] = createSignal(1)
      const b = createMemo(() => a() * 2)
      const c = createMemo(() => a() + 1)
      const sum = createMemo(() => b() + c())
      function bump() {
        setA(2)
      }
    `
    const naiveRes = await verifySignalSource(solidDiamond, { scheduler: "push-naive" })
    expect(naiveRes.report.ok).toBe(false)
    expect(naiveRes.report.diamonds.length).toBeGreaterThan(0)
    expect(naiveRes.report.findings.some((f) => f.code === "diamond-glitch-risk")).toBe(true)
    expect(naiveRes.report.findings.some((f) => f.code === "diamond-glitch-witness")).toBe(true)

    const epochRes = await verifySignalSource(solidDiamond, { scheduler: "push-pull-epoch" })
    expect(epochRes.report.ok).toBe(true)
  })

  test("catches unbatched multi-signal invariant violations", async () => {
    const unbatched = `
      const [minVal, setMin] = createSignal(0)
      const [maxVal, setMax] = createSignal(10)
      function widenBad() {
        setMin(20)
        setMax(30)
      }
    `
    const res = await verifySignalSource(unbatched, {
      scheduler: "push-pull-epoch",
      invariants: [
        {
          id: "min-le-max",
          signals: ["minVal", "maxVal"],
          predicate: (v) => Number(v.minVal) <= Number(v.maxVal),
        },
      ],
    })
    expect(res.report.ok).toBe(false)
    expect(res.report.findings.some((f) => f.code === "unbatched-invariant-violation")).toBe(true)
  })
})

describe("P31 LensMigrateProof verification", () => {
  test("proves valid bidirectional storage migration and refutes broken one", async () => {
    const validSrc = `
      export type V1 = { count: number; flag: boolean }
      export type V2 = { total: number; enabled: boolean }
      export const up = (s: V1): V2 => ({ total: s.count + 1, enabled: s.flag })
      export const down = (v: V2): V1 => ({ count: v.total - 1, flag: v.enabled })
    `
    const validRes = await verifyStorageLensMigration({
      name: "counter_v1_v2",
      storageKind: "localStorage",
      source: validSrc,
    })
    expect(validRes.ok).toBe(true)
    expect(validRes.backendUsed).toBe("bayleaf")
    expect(validRes.receipts.length).toBeGreaterThan(0)

    const brokenSrc = `
      export type V1 = { count: number }
      export type V2 = { total: number }
      export const up = (s: V1): V2 => ({ total: s.count + 1 })
      export const down = (v: V2): V1 => ({ count: v.total })
    `
    const brokenRes = await verifyStorageLensMigration({
      name: "broken_counter_v1_v2",
      storageKind: "IndexedDB",
      source: brokenSrc,
    })
    expect(brokenRes.ok).toBe(false)
    expect(brokenRes.findings.length).toBeGreaterThan(0)
  }, 30_000)

  test("falls back to EditLens property checks when migration uses unsupported syntax", async () => {
    const unsupportedSrc = `
      export type V1 = { items: string }
      export type V2 = { items: string }
      export const up = (s: V1): V2 => { try { return { items: s.items } } catch { return { items: "" } } }
      export const down = (v: V2): V1 => ({ items: v.items })
    `
    const res = await verifyStorageLensMigration({
      name: "fallback_lens",
      storageKind: "localStorage",
      source: unsupportedSrc,
      runtimeUp: (s: { items: string }) => ({ items: s.items }),
      runtimeDown: (v: { items: string }) => ({ items: v.items }),
      sampleV1: [{ items: "a" }],
      sampleV2: [{ items: "b" }],
    })
    expect(res.ok).toBe(true)
    expect(res.backendUsed).toBe("property-fallback")
    expect(res.proofLevel).toBe("property-checked")
  })
})

describe("P32 RenderCostProof verification", () => {
  test("proves virtualized QF_LRA DOM budget and refutes unvirtualized blowup", async () => {
    const virt = await verifyRenderCostBudget({
      name: "virtual_feed",
      virtualized: true,
      minItemHeight: 40,
      maxViewportHeight: 800,
      overscan: 2,
      maxListLength: 100_000,
      perItemNodes: 4,
      headerNodes: 6,
      maxDomNodes: 200,
    })
    expect(virt.ok).toBe(true)
    expect(virt.proofLevel).toBe("smt-proved")
    expect(virt.linearQuery).toContain("QF_LRA")
    expect(virt.receipts.length).toBeGreaterThan(0)

    const unvirt = await verifyRenderCostBudget({
      name: "raw_feed",
      virtualized: false,
      minItemHeight: 40,
      maxViewportHeight: 800,
      maxListLength: 10_000,
      perItemNodes: 4,
      headerNodes: 6,
      maxDomNodes: 500,
    })
    expect(unvirt.ok).toBe(false)
    expect(unvirt.findings.some((f) => f.code === "dom-cardinality-exceeds-budget")).toBe(true)
  })

  test("statically detects broken memo props, inline Context Provider value, and nested maps", async () => {
    const badSrc = `
      const Row = React.memo(({ style, onClick }: { style: object; onClick: () => void }) => <div />)
      export function Grid({ rows }: { rows: { cells: string[] }[] }) {
        return (
          <ThemeContext.Provider value={{ mode: "dark" }}>
            {rows.map((r) => (
              <div key="row">
                <Row style={{ color: "red" }} onClick={() => {}} />
                {r.cells.map((c) => <span key={c}>{c}</span>)}
              </div>
            ))}
          </ThemeContext.Provider>
        )
      }
    `
    const res = await verifyRenderCostSource(badSrc)
    expect(res.ok).toBe(false)
    expect(res.findings.some((f) => f.code === "context-provider-inline-value")).toBe(true)
    expect(res.findings.some((f) => f.code === "broken-memo-inline-prop")).toBe(true)
    expect(res.findings.some((f) => f.code === "nested-unvirtualized-map")).toBe(true)
  })

  test("only checks key prop on the root element returned by .map(), not its nested children", async () => {
    const keyed = `
      export function List({ items }: { items: { id: string; name: string; sub: string }[] }) {
        return (
          <div>
            {items.map((x) => (
              <button key={x.id}>
                <b>{x.name}</b>
                <small>{x.sub}</small>
              </button>
            ))}
          </div>
        )
      }
    `
    const okRes = await verifyReactComponent(keyed)
    expect(okRes.findings.some((f) => f.code === "unstable-list-key")).toBe(false)

    const unkeyed = `
      export function List({ items }: { items: { id: string; name: string }[] }) {
        return (
          <div>
            {items.map((x) => (
              <button><b>{x.name}</b></button>
            ))}
          </div>
        )
      }
    `
    const badRes = await verifyReactComponent(unkeyed)
    expect(badRes.findings.some((f) => f.code === "unstable-list-key")).toBe(true)
  })
})
