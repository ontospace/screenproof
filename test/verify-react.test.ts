// React verification tests: idiomatic React (P11) and HydrationProof (P28).
import { describe, expect, test } from "bun:test"
import { verifyCommitOrder } from "../src/verify/deep/react-tree/commit-order"
import { verifyConcurrent } from "../src/verify/deep/react-tree/concurrent"
import { verifyReconcileHydration } from "../src/verify/deep/react-tree/reconcile-hydration"
import { runFormalVerifiers } from "../src/verify/formal-verifiers"
import { verifyHydration } from "../src/verify/hydration/index"
import { verifyReactComponent, verifyReactTree } from "../src/verify/react/index"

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
    expect(lazyTree.proofLevel).toBe("unverified")
    expect(lazyTree.checked.find((rule) => rule.ruleId === "react/provider-key-composition")?.incomplete).toBe(true)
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
            <p><div>{now}{label}{id}{width}{ext}</div></p>
            <table><tr><td>row</td></tr></table>
          </div>
        )
      }
    `
    const res = await verifyHydration(buggy)
    expect(res.ok).toBe(false)
    expect(res.smtQuery).toContain("(set-logic ALL)")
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

  test("does not leak component SSR-drift scope into handlers, helpers, or useCallback, and allows <li> inside custom wrappers", async () => {
    const code = `
      const SetCard = ({ children }: { children: unknown }) => <ul>{children}</ul>
      export function Panel() {
        const useWidth = () => {
          const [width, setWidth] = useState(0)
          const handleResize = () => setWidth(window.innerWidth)
          useEffect(() => {
            window.addEventListener("resize", handleResize)
            return () => window.removeEventListener("resize", handleResize)
          }, [handleResize])
          return width
        }
        const width = useWidth()
        function chooseLines() {
          return window.getSelection()?.toString() ?? ""
        }
        function clearAttempt(id: string) {
          sessionStorage.removeItem(id)
        }
        const retainedRequest = () => ({ id: crypto.randomUUID() })
        const notify = useCallback((msg: string) => ({ id: Date.now(), msg }), [])
        return (
          <SetCard>
            <li data-w={width} onClick={() => { chooseLines(); clearAttempt("x"); retainedRequest(); notify("ok") }}>Item</li>
          </SetCard>
        )
      }
    `
    const res = await verifyHydration(code, { flagUnknownExternalCalls: false })
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)

    const badNesting = await verifyHydration(`export function Bad() { return <div><li>orphan</li></div> }`, { flagUnknownExternalCalls: false })
    expect(badNesting.findings.some((f) => f.code === "hydration-invalid-html-nesting")).toBe(true)
  })

  test("Round 3 regressions: AST guards, implicit cleanup, proto deps, const setter, abort/close, static keys, concurrent, commit-order, CSR hydration", async () => {
    const negGuard = await verifyReactComponent(
      `export function Bad({ initial }: { initial: number }) { const [count, setCount] = useState(initial); useEffect(() => { if (!(count > 0)) setCount(count - 1) }, [count]); return <div /> }`
    )
    expect(negGuard.termination.status).not.toBe("proved")
    expect(negGuard.findings.some((f) => f.code === "effect-infinite-loop" || f.code === "effect-cycle-unresolved")).toBe(true)

    const disjGuard = await verifyReactComponent(
      `export function Bad2() { const [count, setCount] = useState(0); useEffect(() => { if (count > 0 || true) setCount(count - 1) }, [count]); return <div /> }`
    )
    expect(disjGuard.termination.status).not.toBe("proved")

    const subAndTimer = await verifyReactComponent(
      `export function Sub({ bus }: any) { const timerRef = useRef<any>(null); useEffect(() => bus.subscribe(() => {}), [bus]); useEffect(() => { timerRef.current = setTimeout(() => {}, 10) }, []); useEffect(() => () => { if (timerRef.current) clearTimeout(timerRef.current) }, []); return <div /> }`
    )
    expect(subAndTimer.findings.filter((f) => f.code === "strictmode-resource-leak")).toHaveLength(0)

    const protoAndConst = await verifyReactComponent(
      `export function List({ layout }: any) { const [delayed, setDelayed] = useState(false); const items = useMemo(() => layout.props.filter(Boolean), [layout.props]); useEffect(() => { setDelayed(true) }); return <div>{String(delayed)}{items.length}</div> }`
    )
    expect(protoAndConst.findings.filter((f) => f.code === "missing-effect-dep")).toHaveLength(0)
    expect(protoAndConst.findings.filter((f) => f.code === "effect-infinite-loop")).toHaveLength(0)

    const abortClose = await verifyReactComponent(
      `export function Live({ start }: any) { const [val, setVal] = useState(null); useEffect(() => { const current = start(); current.done.then((v: any) => { if (current.signal.aborted) return; setVal(v) }); return current.close }, [start]); return <div>{val}</div> }`
    )
    expect(abortClose.findings.filter((f) => f.code === "async-unmount-race")).toHaveLength(0)

    const staticKeys = await verifyReactComponent(
      `const PARTICLES = [1, 2, 3] as const; export function Fx() { return <div>{PARTICLES.map((p, i) => <span key={i}>{p}</span>)}{slots(4).map((i: number) => <span key={i}>{i}</span>)}</div> }`
    )
    expect(staticKeys.findings.filter((f) => f.code === "unstable-list-key")).toHaveLength(0)

    const conc = await verifyConcurrent([
      { path: "lib.ts", code: `let loading: Promise<string> | null = null; export function loadLibrary() { return (loading ??= Promise.resolve("ok")) }` },
      {
        path: "Game.tsx",
        code: `import React, { use } from "react"; import { loadLibrary } from "./lib"; function Scene() { const d = use(loadLibrary()); return <div>{d}</div> } export function Game() { return <CanvasErrorBoundary><React.Suspense fallback={null}><Scene /></React.Suspense></CanvasErrorBoundary> }`,
      },
    ])
    expect(conc.findings.filter((f) => f.code.startsWith("concurrent-use-"))).toHaveLength(0)

    const commit = await verifyCommitOrder([
      {
        path: "Player.tsx",
        code: `export function Player({ balance }: { balance: number }) { const telRef = useRef<any>(null); const prevRef = useRef<number | null>(null); if (!telRef.current) telRef.current = { ok: true }; const grew = prevRef.current !== null && balance > prevRef.current; useEffect(() => { prevRef.current = balance }, [balance]); return <div>{String(grew)}</div> }`,
      },
    ])
    expect(commit.findings.filter((f) => f.code === "commit-order-render-reads-uncommitted-ref")).toHaveLength(0)

    const csrHyd = await verifyReconcileHydration([
      { path: "main.tsx", code: `import { createRoot } from "react-dom/client"; createRoot(document.getElementById("root")!).render(<App />)` },
      { path: "App.tsx", code: `export function App() { const q = window.location.search; return <div>{q}</div> }` },
    ])
    expect(csrHyd.findings.filter((f) => f.code === "react-hydration-nondeterministic-render")).toHaveLength(0)
  })
})
