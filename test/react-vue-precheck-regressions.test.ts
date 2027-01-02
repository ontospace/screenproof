import { describe, expect, test } from "bun:test"
import { verifyPromiseGraph } from "../src/verify/deep/concurrency/promise-graph"
import { verifyBailoutContracts } from "../src/verify/deep/react-tree/bailout-contracts"
import { verifyPingPong } from "../src/verify/deep/react-tree/ping-pong"
import { verifyReactComponent } from "../src/verify/react/index"

describe("react/vue precheck regressions", () => {
  describe("Task 1: react/effect-termination infinite loop witnesses", () => {
    test("catches self-dep counter increment loop and clears bounded one-shot variant", async () => {
      const buggy = `
        import { useEffect, useState } from "react"
        export function Poller({ active }: { active: boolean }) {
          const [pollCount, setPollCount] = useState(0)
          useEffect(() => {
            if (!active) return
            setPollCount((prev) => prev + 1)
          }, [active, pollCount])
          return <div>{pollCount}</div>
        }
      `
      const safe = `
        import { useEffect, useState } from "react"
        export function Poller({ active }: { active: boolean }) {
          const [pollCount, setPollCount] = useState(0)
          useEffect(() => {
            if (!active || pollCount >= 1) return
            setPollCount((prev) => prev + 1)
          }, [active, pollCount])
          return <div>{pollCount}</div>
        }
      `
      const bad = await verifyReactComponent(buggy, { fileName: "poller.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(bad.findings.some((f) => f.code === "effect-infinite-loop" && f.severity === "error" && f.level === "bounded-model-checked")).toBe(true)
      const good = await verifyReactComponent(safe, { fileName: "poller-safe.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(good.findings.some((f) => f.code === "effect-infinite-loop")).toBe(false)
    })

    test("catches two-state oscillation loop and clears one-way transition", async () => {
      const buggy = `
        import { useEffect, useState } from "react"
        export function Wizard({ creating, hasError }: { creating: boolean; hasError: boolean }) {
          const [uiState, setUiState] = useState<"configure" | "building">("configure")
          useEffect(() => {
            if (uiState === "configure" && creating) {
              setUiState("building")
              return
            }
            if (uiState === "building" && hasError) {
              setUiState("configure")
            }
          }, [uiState, creating, hasError])
          return <div>{uiState}</div>
        }
      `
      const safe = `
        import { useEffect, useState } from "react"
        export function Wizard({ creating, hasError }: { creating: boolean; hasError: boolean }) {
          const [uiState, setUiState] = useState<"configure" | "building" | "failed">("configure")
          useEffect(() => {
            if (uiState === "configure" && creating) {
              setUiState("building")
              return
            }
            if (uiState === "building" && hasError) {
              setUiState("failed")
            }
          }, [uiState, creating, hasError])
          return <div>{uiState}</div>
        }
      `
      const bad = await verifyReactComponent(buggy, { fileName: "wizard.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(bad.findings.some((f) => f.code === "effect-infinite-loop" && f.severity === "error")).toBe(true)
      const good = await verifyReactComponent(safe, { fileName: "wizard-safe.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(good.findings.some((f) => f.code === "effect-infinite-loop")).toBe(false)
    })

    test("catches fresh object literal setter in same-effect deps and clears primitive bailout", async () => {
      const buggy = `
        import { useEffect, useState } from "react"
        export function Preview({ tooLarge }: { tooLarge: boolean }) {
          const [codeInfo, setCodeInfo] = useState({ code: "", lang: "" })
          useEffect(() => {
            if (tooLarge) {
              setCodeInfo({ code: "", lang: "" })
            }
          }, [tooLarge, codeInfo])
          return <div>{codeInfo.code}</div>
        }
      `
      const safe = `
        import { useEffect, useState } from "react"
        export function Preview({ tooLarge }: { tooLarge: boolean }) {
          const [code, setCode] = useState("")
          useEffect(() => {
            if (tooLarge) {
              setCode("")
            }
          }, [tooLarge, code])
          return <div>{code}</div>
        }
      `
      const bad = await verifyReactComponent(buggy, { fileName: "preview.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(bad.findings.some((f) => f.code === "effect-infinite-loop" && f.severity === "error")).toBe(true)
      const good = await verifyReactComponent(safe, { fileName: "preview-safe.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(good.findings.some((f) => f.code === "effect-infinite-loop")).toBe(false)
    })
  })

  describe("Task 2b & 3: react/async-unmount-race", () => {
    test("ignores unmount-only detached setter while catching live dep-change overwrite", async () => {
      const unmountOnly = `
        import { useEffect, useState } from "react"
        import { loadPrefs } from "./prefs"
        export function Prefs() {
          const [prefs, setPrefs] = useState<string>("default")
          useEffect(() => {
            ;(async () => {
              const next = await loadPrefs()
              setPrefs(next)
            })()
          }, [])
          return <div>{prefs}</div>
        }
      `
      const mountRes = await verifyReactComponent(unmountOnly, { fileName: "prefs.tsx", enabledRuleIds: new Set(["react/async-unmount-race"]) })
      expect(mountRes.findings.filter((f) => f.code === "async-unmount-race" && (f.severity === "error" || f.severity === "warning"))).toHaveLength(0)

      const race = `
        import { useEffect, useState } from "react"
        import { fetchHistory } from "./api"
        export function History({ postId }: { postId: string }) {
          const [rows, setRows] = useState<string>("init")
          useEffect(() => {
            const load = async () => {
              const res = await fetchHistory(postId)
              setRows(res)
            }
            void load()
          }, [postId])
          return <div>{rows}</div>
        }
      `
      const safeRace = `
        import { useEffect, useState } from "react"
        import { fetchHistory } from "./api"
        export function History({ postId }: { postId: string }) {
          const [rows, setRows] = useState<string>("init")
          useEffect(() => {
            let active = true
            const load = async () => {
              const res = await fetchHistory(postId)
              if (active) setRows(res)
            }
            void load()
            return () => { active = false }
          }, [postId])
          return <div>{rows}</div>
        }
      `
      const bad = await verifyReactComponent(race, { fileName: "history.tsx", enabledRuleIds: new Set(["react/async-unmount-race"]) })
      expect(bad.findings.some((f) => f.code === "async-unmount-race" && (f.severity === "error" || f.severity === "warning"))).toBe(true)
      const good = await verifyReactComponent(safeRace, { fileName: "history-safe.tsx", enabledRuleIds: new Set(["react/async-unmount-race"]) })
      expect(good.findings.filter((f) => f.code === "async-unmount-race" && (f.severity === "error" || f.severity === "warning"))).toHaveLength(0)
    })
  })

  describe("Task 2c: deep/react/react-reducer-inplace-mutation-bailout (Signal pattern)", () => {
    test("proves in-place unshift/push returning same state ref bails out via UpdateQueue kernel and stays clean on immutable or zero-arg updates", async () => {
      const buggy = `
        import { createContext, useCallback, useState } from "react"
        const Ctx = createContext<unknown>(null)
        export function BurstProvider({ children }: { children: React.ReactNode }) {
          const [items, updateQueue] = useState<Array<{ key: string }>>([])
          const addItem = useCallback((key: string) => {
            updateQueue((prevItems) => {
              prevItems.unshift({ key })
              return prevItems
            })
          }, [])
          return <Ctx.Provider value={addItem}>{children}</Ctx.Provider>
        }
      `
      const safe = `
        import { createContext, useCallback, useState } from "react"
        const Ctx = createContext<unknown>(null)
        export function BurstProvider({ children }: { children: React.ReactNode }) {
          const [items, updateQueue] = useState<Array<{ key: string }>>([])
          const hideItem = useCallback((key: string) => {
            updateQueue((prevItems) => {
              const idx = prevItems.findIndex((item) => item.key === key)
              if (idx === -1) return prevItems
              return [...prevItems.slice(0, idx), ...prevItems.slice(idx + 1)]
            })
          }, [])
          const noopPush = useCallback(() => {
            updateQueue((prevItems) => {
              prevItems.push()
              return prevItems
            })
          }, [])
          return <Ctx.Provider value={hideItem}>{noopPush && children}</Ctx.Provider>
        }
      `
      const bad = await verifyBailoutContracts([{ path: "burst.tsx", code: buggy }], { enabledRuleIds: new Set(["deep/react/react-reducer-inplace-mutation-bailout"]) })
      const hits = bad.findings.filter((f) => f.code === "react-reducer-inplace-mutation-bailout" && f.severity === "error")
      expect(hits).toHaveLength(1)
      expect(hits[0]?.level).toBe("smt-proved")
      expect(hits[0]?.message).toContain("prevItems")

      const good = await verifyBailoutContracts([{ path: "burst-safe.tsx", code: safe }], { enabledRuleIds: new Set(["deep/react/react-reducer-inplace-mutation-bailout"]) })
      expect(good.findings.filter((f) => f.code === "react-reducer-inplace-mutation-bailout" && f.severity === "error")).toHaveLength(0)
    }, 30000)
  })

  describe("Task 2d: deep/react/react-tree-ping-pong-divergence (Gemini async retry loop)", () => {
    test("catches unguarded catch deleting in-flight id and clears variant recording failedIds", async () => {
      const buggy = `
        import { useEffect, useState } from "react"
        type State = { items: Array<{ id: number }>; cache: Map<number, string>; inFlight: Set<number> }
        export function Triage({ work }: { work: (id: number) => Promise<string> }) {
          const [state, setState] = useState<State>({ items: [{ id: 1 }], cache: new Map(), inFlight: new Set() })
          useEffect(() => {
            const run = async () => {
              const todo = state.items.filter((i) => !state.cache.has(i.id) && !state.inFlight.has(i.id))
              if (todo.length === 0) return
              setState((prev) => {
                const next = new Set(prev.inFlight)
                todo.forEach((i) => next.add(i.id))
                return { ...prev, inFlight: next }
              })
              for (const item of todo) {
                try {
                  const res = await work(item.id)
                  setState((prev) => {
                    const nextCache = new Map(prev.cache)
                    nextCache.set(item.id, res)
                    const nextFlight = new Set(prev.inFlight)
                    nextFlight.delete(item.id)
                    return { ...prev, cache: nextCache, inFlight: nextFlight }
                  })
                } catch {
                  setState((prev) => {
                    const nextFlight = new Set(prev.inFlight)
                    nextFlight.delete(item.id)
                    return { ...prev, inFlight: nextFlight }
                  })
                }
              }
            }
            void run()
          }, [state.items, state.cache, state.inFlight, work])
          return null
        }
      `
      const safe = buggy
        .replace("inFlight: Set<number>", "inFlight: Set<number>; failed: Set<number>")
        .replace("inFlight: new Set()", "inFlight: new Set(), failed: new Set()")
        .replace("!state.inFlight.has(i.id)", "!state.inFlight.has(i.id) && !state.failed.has(i.id)")
        .replace(
          "nextFlight.delete(item.id)\n                    return { ...prev, inFlight: nextFlight }",
          "nextFlight.delete(item.id)\n                    const nextFailed = new Set(prev.failed)\n                    nextFailed.add(item.id)\n                    return { ...prev, inFlight: nextFlight, failed: nextFailed }"
        )

      const bad = await verifyPingPong([{ path: "triage.tsx", code: buggy }], { enabledRuleIds: new Set(["deep/react/react-tree-ping-pong-divergence"]) })
      const hits = bad.findings.filter((f) => f.code === "react-tree-ping-pong-divergence" && f.severity === "error")
      expect(hits.length).toBeGreaterThanOrEqual(1)
      expect(hits[0]?.level).toBe("smt-proved")

      const good = await verifyPingPong([{ path: "triage-safe.tsx", code: safe }], { enabledRuleIds: new Set(["deep/react/react-tree-ping-pong-divergence"]) })
      expect(good.findings.filter((f) => f.code === "react-tree-ping-pong-divergence" && f.severity === "error")).toHaveLength(0)
    })
  })

  describe("Task 4: deep/react/react-context-unstable-value", () => {
    test("uses static-ir-proved for inline objects with default props and honors disable comments and useMemo", async () => {
      const unstable = `
        import { createContext } from "react"
        const Ctx = createContext({ variant: "a", loading: false })
        export function List({ variant = "a", loading = false, children }: { variant?: string; loading?: boolean; children?: React.ReactNode }) {
          return <Ctx.Provider value={{ variant, loading }}>{children}</Ctx.Provider>
        }
      `
      const suppressedOxlint = unstable.replace("<Ctx.Provider", "// oxlint-disable-next-line react/jsx-no-constructed-context-values\n          <Ctx.Provider")
      const suppressedScreenproof = unstable.replace("<Ctx.Provider", "// screenproof-disable-next-line deep/react/react-context-unstable-value\n          <Ctx.Provider")
      const memoized = `
        import { createContext, useMemo } from "react"
        const Ctx = createContext({ variant: "a", loading: false })
        export function List({ variant = "a", loading = false, children }: { variant?: string; loading?: boolean; children?: React.ReactNode }) {
          const val = useMemo(() => ({ variant, loading }), [variant, loading])
          return <Ctx.Provider value={val}>{children}</Ctx.Provider>
        }
      `
      const opts = { enabledRuleIds: new Set(["deep/react/react-context-unstable-value"]) }
      const bad = await verifyBailoutContracts([{ path: "list.tsx", code: unstable }], opts)
      const hits = bad.findings.filter((f) => f.code === "react-context-unstable-value" && f.severity === "warning")
      expect(hits.length).toBeGreaterThanOrEqual(1)
      expect(hits.every((h) => h.level === "static-ir-proved")).toBe(true)

      expect((await verifyBailoutContracts([{ path: "sup1.tsx", code: suppressedOxlint }], opts)).findings.filter((f) => f.code === "react-context-unstable-value")).toHaveLength(0)
      expect(
        (await verifyBailoutContracts([{ path: "sup2.tsx", code: suppressedScreenproof }], opts)).findings.filter((f) => f.code === "react-context-unstable-value")
      ).toHaveLength(0)
      expect(
        (await verifyBailoutContracts([{ path: "memo.tsx", code: memoized }], opts)).findings.filter((f) => f.code === "react-context-unstable-value" && f.severity === "warning")
      ).toHaveLength(0)
    })
  })

  describe("Task 4: deep/concurrency/stale-response-overwrite", () => {
    test("catches async prop callback race while proving identity-token guard and ID-scoped merge safe", async () => {
      const buggy = `
        import { useState } from "react"
        interface Props { onSearch?: (q: string) => Promise<string[]>; groupBy?: string }
        export function Multi({ onSearch, groupBy }: Props) {
          const [options, setOptions] = useState<Record<string, string[]>>({})
          const run = async (q: string) => {
            const res = await onSearch?.(q)
            setOptions(groupBy ? { g: res } : { "": res })
          }
          return null
        }
      `
      const bad = await verifyPromiseGraph(buggy, { fileName: "multi.tsx" })
      expect(bad.findings.some((f) => f.code === "stale-response-overwrite" && f.severity === "error")).toBe(true)

      const identityGuard = `
        import { useState } from "react"
        export function List({ onReorder }: { onReorder: (ids: string[]) => Promise<void> }) {
          const [pendingIds, setPendingIds] = useState<string[] | undefined>(undefined)
          const handleDrop = async (a: string) => {
            const nextIds = [a]
            setPendingIds(nextIds)
            try {
              await onReorder(nextIds)
            } finally {
              setPendingIds((current) => (current === nextIds ? undefined : current))
            }
          }
          return null
        }
      `
      const guardRes = await verifyPromiseGraph(identityGuard, { fileName: "list.tsx" })
      expect(guardRes.findings.filter((f) => f.code === "stale-response-overwrite")).toHaveLength(0)

      const idMerge = `
        import { useState } from "react"
        export function Items({ api }: { api: { update: (id: string) => Promise<string> } }) {
          const [items, setItems] = useState<Array<{ id: string; status: string }>>([])
          const save = async (id: string) => {
            const status = await api.update(id)
            setItems((prev) => prev.map((item) => (item.id === id ? { ...item, status } : item)))
          }
          return null
        }
      `
      const mergeRes = await verifyPromiseGraph(idMerge, { fileName: "items.tsx" })
      expect(mergeRes.findings.filter((f) => f.code === "stale-response-overwrite")).toHaveLength(0)
    })
  })

  describe("Task 5: frame separation for monotone boolean latches", () => {
    test("proves monotone latch despite unrelated opaque callback, stays inconclusive when setter escapes", async () => {
      const safe = `
        import { useEffect, useState } from "react"
        import { useExternal, trackEvent } from "./ext"
        export function Notice({ store }: { store: { pct: number } }) {
          const [shown, setShown] = useState(false)
          const pct = useExternal("pct", () => store.pct, [store])
          useEffect(() => {
            if (!shown && pct > 90) {
              trackEvent("shown")
              setShown(true)
            }
          }, [shown, pct])
          return null
        }
      `
      const escaped = `
        import { useEffect, useState } from "react"
        import { registerReset } from "./ext"
        export function Notice({ pct }: { pct: number }) {
          const [shown, setShown] = useState(false)
          registerReset(() => setShown(false))
          useEffect(() => {
            if (!shown && pct > 90) {
              setShown(true)
            }
          }, [shown, pct])
          return null
        }
      `
      const good = await verifyReactComponent(safe, { fileName: "notice-safe.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(good.termination.status).toBe("proved")
      expect(good.findings.filter((f) => f.code === "effect-cycle-unresolved")).toHaveLength(0)

      const bad = await verifyReactComponent(escaped, { fileName: "notice-escaped.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(bad.termination.status).toBe("inconclusive")
    })

    test("stays inconclusive when an opaque callback mutates an outer let binding", async () => {
      const mutatesOuter = `
        import { useEffect, useState } from "react"
        import { externalLib } from "./ext"
        export function OuterMut() {
          const [x, setX] = useState(0)
          let dirty = false
          externalLib(() => { dirty = true })
          useEffect(() => {
            if (dirty) setX(x + 1)
          }, [x])
          return null
        }
      `
      const res = await verifyReactComponent(mutatesOuter, { fileName: "outer-mut.tsx", enabledRuleIds: new Set(["react/effect-termination"]) })
      expect(res.termination.status).toBe("inconclusive")
    })
  })

  describe("Adversarial review soundness regressions (Defects 1, 2, 3, 5)", () => {
    test("Defect 1: catch control flow and clone assignment tracking in async retry cycles", async () => {
      const base = `
        import { useEffect, useState } from "react"
        type State = { items: Array<{ id: number }>; cache: Map<number, string>; inFlight: Set<number>; count: number }
        export function Retry({ work, debug }: { work: (id: number) => Promise<string>; debug: boolean }) {
          const [state, setState] = useState<State>({ items: [{ id: 1 }], cache: new Map(), inFlight: new Set(), count: 0 })
          useEffect(() => {
            const run = async () => {
              const todo = state.items.filter((i) => !state.cache.has(i.id) && !state.inFlight.has(i.id))
              if (todo.length === 0) return
              setState((prev) => {
                const next = new Set(prev.inFlight)
                todo.forEach((i) => next.add(i.id))
                return { ...prev, inFlight: next }
              })
              for (const item of todo) {
                try {
                  const res = await work(item.id)
                  setState((prev) => {
                    const nextCache = new Map(prev.cache)
                    nextCache.set(item.id, res)
                    const nextFlight = new Set(prev.inFlight)
                    nextFlight.delete(item.id)
                    return { ...prev, cache: nextCache, inFlight: nextFlight }
                  })
                } catch (err) {
                  CATCH_BODY
                }
              }
            }
            void run()
          }, [state.items, state.cache, state.inFlight, work])
          return null
        }
      `
      const opts = { enabledRuleIds: new Set(["deep/react/react-tree-ping-pong-divergence"]) }

      // (a) Non-exiting `if (debug) console.log(err)` before setState MUST still flag error.
      const nonGuardingIf = base.replace(
        "CATCH_BODY",
        `if (debug) console.log(err)
                  setState((prev) => {
                    const nextFlight = new Set(prev.inFlight)
                    nextFlight.delete(item.id)
                    return { ...prev, inFlight: nextFlight }
                  })`
      )
      const rA = await verifyPingPong([{ path: "retry-a.tsx", code: nonGuardingIf }], opts)
      expect(rA.findings.some((f) => f.code === "react-tree-ping-pong-divergence" && f.severity === "error" && f.level === "smt-proved")).toBe(true)

      // (b) Clone mutated without assigning it back to `inFlight` MUST NOT flag error.
      const unassignedClone = base.replace(
        "CATCH_BODY",
        `setState((prev) => {
                    const nextFlight = new Set(prev.inFlight)
                    nextFlight.delete(item.id)
                    return { ...prev, count: 1 }
                  })`
      )
      const rB = await verifyPingPong([{ path: "retry-b.tsx", code: unassignedClone }], opts)
      expect(rB.findings.filter((f) => f.code === "react-tree-ping-pong-divergence" && f.severity === "error")).toHaveLength(0)

      // (c) Partial `if (err.status === 404) return` guarding setState MUST NOT emit smt-proved safe.
      const partialGuard = base.replace(
        "CATCH_BODY",
        `if ((err as { status?: number }).status === 404) return
                  setState((prev) => {
                    const nextFlight = new Set(prev.inFlight)
                    nextFlight.delete(item.id)
                    return { ...prev, inFlight: nextFlight }
                  })`
      )
      const rC = await verifyPingPong([{ path: "retry-c.tsx", code: partialGuard }], opts)
      expect(rC.proved.filter((p) => p.ruleId === "deep/react/react-tree-ping-pong-divergence")).toHaveLength(0)
      expect(rC.findings.some((f) => f.code === "react-tree-ping-pong-divergence" && f.severity === "inconclusive")).toBe(true)
    })

    test("Defect 2: catches conditional in-place mutation returning same ref and allows copy-then-push", async () => {
      const buggy = `
        import { createContext, useCallback, useState } from "react"
        const Ctx = createContext<unknown>(null)
        export function ListProvider({ children }: { children: React.ReactNode }) {
          const [items, setItems] = useState<number[]>([])
          const add = useCallback((cond: boolean) => {
            setItems((prev) => {
              if (cond) {
                prev.push(1)
              }
              return prev
            })
          }, [])
          return <Ctx.Provider value={add}>{children}</Ctx.Provider>
        }
      `
      const safe = `
        import { createContext, useCallback, useState } from "react"
        const Ctx = createContext<unknown>(null)
        export function ListProvider({ children }: { children: React.ReactNode }) {
          const [items, setItems] = useState<number[]>([])
          const add = useCallback((cond: boolean) => {
            setItems((prev) => {
              if (cond) {
                const copy = [...prev]
                copy.push(1)
                return copy
              }
              return prev
            })
          }, [])
          return <Ctx.Provider value={add}>{children}</Ctx.Provider>
        }
      `
      const opts = { enabledRuleIds: new Set(["deep/react/react-reducer-inplace-mutation-bailout"]) }
      const bad = await verifyBailoutContracts([{ path: "cond-mut.tsx", code: buggy }], opts)
      const hits = bad.findings.filter((f) => f.code === "react-reducer-inplace-mutation-bailout" && f.severity === "error")
      expect(hits).toHaveLength(1)
      expect(hits[0]?.level).toBe("smt-proved")

      const good = await verifyBailoutContracts([{ path: "cond-copy.tsx", code: safe }], opts)
      expect(good.findings.filter((f) => f.code === "react-reducer-inplace-mutation-bailout" && f.severity === "error")).toHaveLength(0)
    }, 30000)

    test("Defect 3: shared computed keys, optional boolean guards, void setter-passing calls, and sync on* props", async () => {
      // Shared computed key MUST still flag stale-response-overwrite.
      const sharedKey = `
        import { useState } from "react"
        export function Tabs({ api, sharedTab }: { api: { load: (q: string) => Promise<string> }; sharedTab: string }) {
          const [map, setMap] = useState<Record<string, string>>({})
          const run = async (q: string) => {
            const res = await api.load(q)
            setMap((prev) => ({ ...prev, [sharedTab]: res }))
          }
          return null
        }
      `
      expect((await verifyPromiseGraph(sharedKey, { fileName: "shared-key.tsx" })).findings.some((f) => f.code === "stale-response-overwrite")).toBe(true)

      // Mixed local computed key plus a shared static key MUST still flag stale-response-overwrite.
      const mixedKey = `
        import { useState } from "react"
        export function TabsMixed({ api }: { api: { load: (id: string) => Promise<string> } }) {
          const [map, setMap] = useState<Record<string, string>>({})
          const run = async (id: string) => {
            const res = await api.load(id)
            setMap((prev) => ({ ...prev, [id]: res, lastUpdated: res }))
          }
          return null
        }
      `
      expect((await verifyPromiseGraph(mixedKey, { fileName: "mixed-key.tsx" })).findings.some((f) => f.code === "stale-response-overwrite")).toBe(true)

      // Optional boolean prop guard MUST NOT be killed by forcing props to undefined.
      const optBool = `
        import { useState } from "react"
        export function Search({ enabled }: { enabled?: boolean }) {
          const [data, setData] = useState<string>("")
          const run = async (q: string) => {
            if (!enabled) return
            const res = await fetch("/api?q=" + q)
            setData(await res.text())
          }
          return null
        }
      `
      expect((await verifyPromiseGraph(optBool, { fileName: "opt-bool.tsx" })).findings.some((f) => f.code === "stale-response-overwrite")).toBe(true)

      // Void external call passing a React setter MUST NOT be silently dropped.
      const passesSetter = `
        import { useState } from "react"
        import { applyResult } from "./ext"
        export function HelperCall({ api }: { api: { load: (q: string) => Promise<string> } }) {
          const [data, setData] = useState<string>("")
          const run = async (q: string) => {
            const res = await api.load(q)
            applyResult(setData, res)
          }
          return null
        }
      `
      const setterRes = await verifyPromiseGraph(passesSetter, { fileName: "passes-setter.tsx" })
      expect(setterRes.ok).toBe(false)
      expect(setterRes.incomplete.some((f) => f.code === "deep/concurrency/stale-response-overwrite")).toBe(true)

      // Synchronous `onChange` prop (not returning Promise, not awaited) MUST NOT be treated as async transport.
      const syncOnProp = `
        import { useState } from "react"
        export function SyncCb({ onChange }: { onChange: (v: string) => void }) {
          const [data, setData] = useState<string>("")
          const run = async (q: string) => {
            onChange(q)
            const res = await fetch("/api?q=" + q)
            setData(await res.text())
          }
          return null
        }
      `
      const syncRes = await verifyPromiseGraph(syncOnProp, { fileName: "sync-on.tsx" })
      expect(syncRes.findings.filter((f) => f.code === "stale-response-overwrite" && f.witness.includes("onChange"))).toHaveLength(0)
      expect(syncRes.findings.some((f) => f.code === "stale-response-overwrite")).toBe(true)
    })

    test("Defect 5: disable directive inside a string literal does NOT suppress context warning", async () => {
      const fakeComment = `
        import { createContext } from "react"
        const Ctx = createContext({ a: 1 })
        export function Fake({ a = 1, children }: { a?: number; children?: React.ReactNode }) {
          const s = "// eslint-disable react-context-unstable-value"
          return <Ctx.Provider value={{ a }}>{s}{children}</Ctx.Provider>
        }
      `
      const res = await verifyBailoutContracts([{ path: "fake-comment.tsx", code: fakeComment }], {
        enabledRuleIds: new Set(["deep/react/react-context-unstable-value"]),
      })
      const hits = res.findings.filter((f) => f.code === "react-context-unstable-value" && f.severity === "warning")
      expect(hits.length).toBeGreaterThanOrEqual(1)
      expect(hits.every((h) => h.level === "static-ir-proved")).toBe(true)
    })
  })

  describe("Issue 3: mount-only self-induced state vs external writers and repeating callbacks", () => {
    const opts = { enabledRuleIds: new Set(["react/effect-termination"]) }

    test("clears non-repeating self-only mount-effect state read while keeping external writers and repeating callbacks flagged", async () => {
      const selfOnly = `
        import { useEffect, useState } from "react"
        import { fetchStatus } from "./api"
        export function InitialLoad() {
          const [status, setStatus] = useState("")
          const [locked, setLocked] = useState(false)
          useEffect(() => {
            async function load() {
              const data = await fetchStatus()
              setStatus(data.state)
              if (status === "" && data.state !== "stable") {
                setLocked(true)
              }
            }
            void load()
          }, [])
          return <div>{status}:{locked}</div>
        }
      `
      const externalWrite = `
        import { useEffect, useState } from "react"
        import { fetchStatus } from "./api"
        export function ExternalWrite() {
          const [status, setStatus] = useState("")
          useEffect(() => {
            async function load() {
              const data = await fetchStatus()
              setStatus(data.state)
              if (status === "" && data.state !== "stable") {
                console.log("first")
              }
            }
            void load()
          }, [])
          return <button onClick={() => setStatus("manual")}>{status}</button>
        }
      `
      const escapedSetter = `
        import { useEffect, useState } from "react"
        import { fetchStatus, registerReset } from "./api"
        export function EscapedSetter() {
          const [status, setStatus] = useState("")
          registerReset(setStatus)
          useEffect(() => {
            async function load() {
              const data = await fetchStatus()
              setStatus(data.state)
              if (status === "" && data.state !== "stable") {
                console.log("first")
              }
            }
            void load()
          }, [])
          return <div>{status}</div>
        }
      `
      const intervalRead = `
        import { useEffect, useState } from "react"
        export function IntervalCounter() {
          const [count, setCount] = useState(0)
          useEffect(() => {
            const id = setInterval(() => {
              setCount(count + 1)
              console.log(count)
            }, 1000)
            return () => clearInterval(id)
          }, [])
          return <div>{count}</div>
        }
      `
      const intervalHelper = `
        import { useEffect, useState } from "react"
        export function IntervalHelper() {
          const [count, setCount] = useState(0)
          useEffect(() => {
            const tick = () => {
              setCount(count + 1)
              console.log(count)
            }
            const id = setInterval(tick, 1000)
            return () => clearInterval(id)
          }, [])
          return <div>{count}</div>
        }
      `

      const selfRes = await verifyReactComponent(selfOnly, { fileName: "self-only.tsx", ...opts })
      expect(selfRes.findings.filter((f) => f.code === "missing-effect-dep")).toHaveLength(0)

      const extRes = await verifyReactComponent(externalWrite, { fileName: "ext-write.tsx", ...opts })
      expect(extRes.findings.some((f) => f.code === "missing-effect-dep" && f.severity === "error" && f.message.includes('"status"'))).toBe(true)

      const escRes = await verifyReactComponent(escapedSetter, { fileName: "esc-setter.tsx", ...opts })
      expect(escRes.findings.some((f) => f.code === "missing-effect-dep" && f.severity === "error" && f.message.includes('"status"'))).toBe(true)

      const intRes = await verifyReactComponent(intervalRead, { fileName: "interval-read.tsx", ...opts })
      expect(intRes.findings.some((f) => f.code === "missing-effect-dep" && f.severity === "error" && f.message.includes('"count"'))).toBe(true)

      const helperRes = await verifyReactComponent(intervalHelper, { fileName: "interval-helper.tsx", ...opts })
      expect(helperRes.findings.some((f) => f.code === "missing-effect-dep" && f.severity === "error" && f.message.includes('"count"'))).toBe(true)
    }, 30000)
  })
})
