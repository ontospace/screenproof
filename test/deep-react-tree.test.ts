// Inter-component React tree deep verification: ping-pong and commit-order checks.
import { describe, expect, test } from "bun:test"
import { verifyEngineReceipt } from "../src/receipt"
import { verifyCommitOrder, verifyPingPong } from "../src/verify/deep/react-tree/index"

describe("deep react-tree: ping-pong & non-termination", () => {
  test("catches SearchPage -> FilterBar fresh-alloc ping-pong loop with tick-by-tick witness", async () => {
    const files = [
      {
        path: "SearchPage.tsx",
        code: `
import React, { useState } from "react"
import { FilterBar } from "./FilterBar"
export const SearchPage = () => {
  const [filters, setFilters] = useState({ page: 1, q: "" })
  const totalPages = 0
  return <FilterBar filters={filters} totalPages={totalPages} onFiltersChange={(f) => setFilters({ ...f })} />
}
`,
      },
      {
        path: "FilterBar.tsx",
        code: `
import React, { useEffect } from "react"
export const FilterBar = ({ filters, totalPages, onFiltersChange }) => {
  useEffect(() => {
    if (totalPages === 0 && filters.page === 1) {
      onFiltersChange({ ...filters, page: 1 })
    }
  }, [filters, totalPages, onFiltersChange])
  return <div>{filters.page}</div>
}
`,
      },
    ]
    const res = await verifyPingPong(files)
    expect(res.ok).toBe(false)
    expect(res.findings.length).toBeGreaterThanOrEqual(1)
    const f = res.findings[0]!
    expect(f.code).toBe("react-tree-ping-pong-divergence")
    expect(f.check).toBe("ping-pong")
    expect(f.level).toBe("bounded-model-checked")
    expect(f).toMatchObject({ file: "FilterBar.tsx", line: 6, component: "SearchPage", message: expect.stringContaining("SearchPage -> FilterBar") })
    expect(f.counterexample).toContain("FilterBar.tsx:6 -> SearchPage.tsx:7")
    expect(f.witness?.length).toBeGreaterThanOrEqual(3)
    expect(f.counterexample).toContain("SearchPage.tsx")
    expect(f.counterexample).toContain("FilterBar.tsx")
  })

  test("catches Zustand-style store ping-pong across two components", async () => {
    const files = [
      {
        path: "store.ts",
        code: `import { create } from "zustand"; export const useFilterStore = create((set) => ({ a: {}, b: {}, setA: (a) => set({ a }), setB: (b) => set({ b }) }))`,
      },
      {
        path: "PaneA.tsx",
        code: `
import { useFilterStore } from "./store"
export const PaneA = () => {
  const a = useFilterStore((s) => s.a)
  const setB = useFilterStore((s) => s.setB)
  useEffect(() => {
    setB({ ...a })
  }, [a])
  return <div>{String(a)}</div>
}
`,
      },
      {
        path: "PaneB.tsx",
        code: `
import { useFilterStore } from "./store"
export const PaneB = () => {
  const b = useFilterStore((s) => s.b)
  const setA = useFilterStore((s) => s.setA)
  useEffect(() => {
    setA({ ...b })
  }, [b])
  return <div>{String(b)}</div>
}
`,
      },
      { path: "App.tsx", code: `import { PaneA } from "./PaneA"; import { PaneB } from "./PaneB"; export const App = () => <><PaneA/><PaneB/></>` },
    ]
    const res = await verifyPingPong(files)
    expect(res.ok).toBe(false)
    expect(res.findings.some((f) => f.code === "react-tree-ping-pong-divergence")).toBe(true)
  })

  test("passes acyclic tree with zero false positives", async () => {
    const files = [
      {
        path: "App.tsx",
        code: `
import { Results } from "./Results"
export const App = () => {
  const [query, setQuery] = useState("")
  const memoFilters = useMemo(() => ({ query }), [query])
  return <Results filters={memoFilters} onReset={() => setQuery("")} />
}
`,
      },
      {
        path: "Results.tsx",
        code: `
export const Results = ({ filters, onReset }) => {
  return <button onClick={onReset}>{filters.query}</button>
}
`,
      },
    ]
    const res = await verifyPingPong(files)
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
  })

  test("executes the numeric decrement feedback to its terminal state", async () => {
    const files = [
      {
        path: "Page.tsx",
        code: `
import { Stepper } from "./Stepper"
export const Page = () => {
  const [page, setPage] = useState(5)
  return <Stepper page={page} onPageChange={setPage} />
}
`,
      },
      {
        path: "Stepper.tsx",
        code: `
export const Stepper = ({ page, onPageChange }) => {
  useEffect(() => {
    if (page > 0) {
      onPageChange(page - 1)
    }
  }, [page])
  return <div>{page}</div>
}
`,
      },
    ]
    const res = await verifyPingPong(files)
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
    expect(res.proved.some((p) => p.ruleId === "deep/react/react-tree-ping-pong-divergence")).toBe(true)
  })

  test("passes primitive-dependency fixed FilterBar with zero false positives", async () => {
    const files = [
      {
        path: "SearchPage.tsx",
        code: `
import { FilterBar } from "./FilterBar"
export const SearchPage = () => {
  const [filters, setFilters] = useState({ page: 1 })
  return <FilterBar filters={filters} totalPages={0} onFiltersChange={setFilters} />
}
`,
      },
      {
        path: "FilterBar.tsx",
        code: `
export const FilterBar = ({ filters, totalPages, onFiltersChange }) => {
  useEffect(() => {
    if (totalPages === 0 && filters.page === 1) {
      onFiltersChange({ ...filters, page: 1 })
    }
  }, [filters.page, totalPages])
  return <div>{filters.page}</div>
}
`,
      },
    ]
    const res = await verifyPingPong(files)
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
  })

  test("replays a concrete lasso when Z3 is missing", async () => {
    const files = [
      {
        path: "Loop.tsx",
        code: `
export const Loop = () => {
  const [obj, setObj] = useState({})
  useEffect(() => { setObj({ ...obj }) }, [obj])
  return <div />
}
`,
      },
    ]
    const res = await verifyPingPong(files, { z3Path: "/nonexistent/z3" })
    expect(res.ok).toBe(false)
    expect(res.proofLevel).toBe("bounded-model-checked")
    expect(res.findings[0]?.level).toBe("bounded-model-checked")
  })

  test("observes termination of guarded fresh object spread updates", async () => {
    const guardedConst = [
      {
        path: "SearchPage.tsx",
        code: `
import { FilterBar } from "./FilterBar"
export const SearchPage = () => {
  const [filters, setFilters] = useState({ page: 1, q: "" })
  return <FilterBar filters={filters} onChange={(f) => setFilters({ ...f })} />
}
`,
      },
      {
        path: "FilterBar.tsx",
        code: `
export const FilterBar = ({ filters, onChange }) => {
  useEffect(() => {
    if (filters.page !== 1) {
      onChange({ ...filters, page: 1 })
    }
  }, [filters, onChange])
  return <div>{filters.page}</div>
}
`,
      },
    ]
    const r1 = await verifyPingPong(guardedConst)
    expect(r1.ok).toBe(true)
    expect(r1.proofLevel).toBe("smt-proved")
    expect(r1.findings).toHaveLength(0)
    expect(r1.checked?.[0]?.count).toBeGreaterThanOrEqual(1)
    expect(r1.proved.some((p) => p.property === "ping-pong-termination" && p.level === "smt-proved")).toBe(true)
    expect(verifyEngineReceipt(r1.receipts[0], "deep/react/react-tree-ping-pong-divergence", ["smt"])).toMatchObject({ ok: true, meta: { status: "unsat" } })

    const guardedDelta = [
      {
        path: "Counter.tsx",
        code: `
export const Counter = () => {
  const [state, setState] = useState({ count: 0 })
  useEffect(() => {
    if (state.count < 10) {
      setState({ ...state, count: state.count + 1 })
    }
  }, [state])
  return <div>{state.count}</div>
}
`,
      },
    ]
    const r2 = await verifyPingPong(guardedDelta)
    expect(r2.ok).toBe(true)
    expect(r2.proofLevel).toBe("bounded-model-checked")
    expect(r2.findings).toHaveLength(0)
    expect(r2.checked?.[0]?.count).toBeGreaterThanOrEqual(1)
  })

  test("catches unguarded fresh allocation hidden behind 1-2 hop local and peer helper functions", async () => {
    const files = [
      {
        path: "helpers.ts",
        code: `
export function cloneFilters(f) {
  return { ...f }
}
export function wrapFilters(f) {
  return cloneFilters(f)
}
`,
      },
      {
        path: "SearchPage.tsx",
        code: `
import { wrapFilters } from "./helpers"
import { FilterBar } from "./FilterBar"
export const SearchPage = () => {
  const [filters, setFilters] = useState({ page: 1 })
  useEffect(() => {
    const next = wrapFilters(filters)
    setFilters(next)
  }, [filters])
  return <div>{filters.page}</div>
}
`,
      },
    ]
    const res = await verifyPingPong(files)
    expect(res.ok).toBe(false)
    expect(res.findings.some((f) => f.code === "react-tree-ping-pong-divergence")).toBe(true)
  })

  test("does not emit ping-pong-termination proved claim on non-SMT fallback SCC", async () => {
    const files = [
      {
        path: "FlagLoop.tsx",
        code: `
export const FlagLoop = () => {
  const [flag, setFlag] = useState(false)
  useEffect(() => {
    if (shouldReset(flag)) {
      setFlag(!flag)
    }
  }, [flag])
  return <div />
}
`,
      },
    ]
    const res = await verifyPingPong(files)
    expect(res.ok).toBe(true)
    expect(res.proved.some((p) => p.property === "ping-pong-termination")).toBe(false)
    expect(res.proved.some((p) => p.property === "ping-pong-acyclic")).toBe(false)
  })

  test("proves one-shot fixed points (setSeen(true), setOpen(false)) terminate without lasso cycle", async () => {
    const files = [
      {
        path: "OneShot.tsx",
        code: `
const shouldMark = (seen: boolean) => !seen
const shouldClose = (open: boolean) => open
export const OneShot = () => {
  const [seen, setSeen] = useState(false)
  const [open, setOpen] = useState(true)
  useEffect(() => {
    if (shouldMark(seen)) setSeen(true)
  }, [seen])
  useEffect(() => {
    if (shouldClose(open)) setOpen(false)
  }, [open])
  return <div />
}
`,
      },
    ]
    const res = await verifyPingPong(files)
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
    expect(res.proved.some((p) => p.property === "ping-pong-termination" && p.level === "smt-proved")).toBe(true)
    expect(res.receipts.some((r) => r.ruleId === "deep/react/react-tree-ping-pong-divergence" && r.status === "unsat")).toBe(true)
  })

  test("executes string guards and distinguishes a lasso from bounded growth", async () => {
    const mk = (guard: string, nextVal: string) => [
      { path: "P.tsx", code: `import { B } from "./B"; export const P = () => { const [f, setF] = useState({ q: "x" }); return <B f={f} onC={(n) => setF({ ...n })} /> }` },
      { path: "B.tsx", code: `export const B = ({ f, onC }) => { useEffect(() => { if (${guard}) onC({ ...f, q: ${nextVal} }) }, [f, onC]); return <div /> }` },
    ]
    const safeEq = await verifyPingPong(mk('f.q !== ""', '""'))
    expect([safeEq.ok, safeEq.proofLevel, safeEq.findings.length]).toEqual([true, "bounded-model-checked", 0])
    const safeLen = await verifyPingPong(mk("f.q.length > 0", '""'))
    expect([safeLen.ok, safeLen.proofLevel, safeLen.findings.length]).toEqual([true, "bounded-model-checked", 0])
    const safeTrim = await verifyPingPong(mk('f.q.trim() !== ""', '""'))
    expect([safeTrim.ok, safeTrim.proofLevel, safeTrim.findings.length]).toEqual([true, "bounded-model-checked", 0])
    const bugAppend = await verifyPingPong(mk('f.q !== "done"', 'f.q + "a"'))
    expect(bugAppend.findings).toContainEqual(
      expect.objectContaining({ severity: "inconclusive", level: "unverified", message: expect.stringContaining("54 modeled transitions") })
    )
    const bugConst = await verifyPingPong(mk('f.q !== ""', '"x"'))
    expect([bugConst.ok, bugConst.findings[0]?.level]).toEqual([false, "bounded-model-checked"])
  })

  test("executes both terminating and repeating Boolean updates", async () => {
    const mk = (guard: string, upd: string) => [
      {
        path: "P.tsx",
        code: `import { B } from "./B"; export const P = () => { const [f, setF] = useState({ open: true, ready: false }); return <B f={f} onC={(n) => setF({ ...n })} /> }`,
      },
      { path: "B.tsx", code: `export const B = ({ f, onC }) => { useEffect(() => { if (${guard}) onC({ ...f, ${upd} }) }, [f, onC]); return <div /> }` },
    ]
    const safeClose = await verifyPingPong(mk("f.open", "open: false"))
    expect([safeClose.ok, safeClose.proofLevel, safeClose.findings.length]).toEqual([true, "bounded-model-checked", 0])
    const safeReady = await verifyPingPong(mk("!f.ready", "ready: true"))
    expect([safeReady.ok, safeReady.proofLevel, safeReady.findings.length]).toEqual([true, "bounded-model-checked", 0])
    const bugStayOpen = await verifyPingPong(mk("f.open", "open: true"))
    expect([bugStayOpen.ok, bugStayOpen.findings[0]?.level]).toEqual([false, "bounded-model-checked"])
  })

  test("catches structuredClone and JSON.parse(JSON.stringify(...)) clone helpers", async () => {
    const mk = (helper: string, call: string) => [
      {
        path: "Page.tsx",
        code: `${helper}\nexport const Page = () => { const [f, setF] = useState({ page: 1 }); return <Bar f={f} onC={(n) => setF(${call})} /> }\nexport const Bar = ({ f, onC }) => { useEffect(() => { if (f.page === 1) onC(f) }, [f, onC]); return <div /> }`,
      },
    ]
    const rStruct = await verifyPingPong(mk("", "structuredClone(n)"))
    expect(rStruct.ok).toBe(false)
    expect(rStruct.findings[0]?.counterexample).toContain("fresh")
    const rJson = await verifyPingPong(mk("const clone = (x) => JSON.parse(JSON.stringify(x)) as typeof x", "clone(n)"))
    expect(rJson.ok).toBe(false)
    const rAssign = await verifyPingPong(mk("const copy = (x) => Object.assign({}, x)", "copy(n)"))
    expect(rAssign.ok).toBe(false)
    const rMap = await verifyPingPong(mk("const wrap = (x) => new Map(Array.from(x))", "wrap(n)"))
    expect(rMap.findings).toHaveLength(0)
    expect(rMap.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/react-tree-ping-pong-divergence", level: "bounded-model-checked" }))
  })

  test("catches two-effect oscillation and completes finite multi-transition chains", async () => {
    const osc = await verifyPingPong([
      {
        path: "P.tsx",
        code: `
export const Page = () => {
  const [filters, setFilters] = useState({ page: 1 })
  return <Bar filters={filters} onChange={(next) => setFilters({ ...next })} />
}
export const Bar = ({ filters, onChange }) => {
  useEffect(() => { if (filters.page === 1) onChange({ ...filters, page: 2 }) }, [filters, onChange])
  useEffect(() => { if (filters.page === 2) onChange({ ...filters, page: 1 }) }, [filters, onChange])
  return <div>{filters.page}</div>
}`,
      },
    ])
    expect([osc.ok, osc.findings[0]?.level]).toEqual([false, "smt-proved"])
    expect(osc.findings[0]?.message).toContain("repeating React render/effect cycle")
    expect(osc.receipts.some((r) => r.ruleId === "deep/react/react-tree-ping-pong-divergence" && r.status === "sat")).toBe(true)
    const chain = await verifyPingPong([
      {
        path: "P.tsx",
        code: `
export const Page = () => {
  const [filters, setFilters] = useState({ page: 1 })
  return <Bar filters={filters} onChange={(next) => setFilters({ ...next })} />
}
export const Bar = ({ filters, onChange }) => {
  useEffect(() => { if (filters.page === 1) onChange({ ...filters, page: 2 }) }, [filters, onChange])
  useEffect(() => { if (filters.page === 2) onChange({ ...filters, page: 3 }) }, [filters, onChange])
  return <div>{filters.page}</div>
}`,
      },
    ])
    expect([chain.ok, chain.proofLevel, chain.findings.length]).toEqual([true, "smt-proved", 0])
    expect(chain.receipts.some((r) => r.ruleId === "deep/react/react-tree-ping-pong-divergence" && r.status === "unsat")).toBe(true)
  })

  test("catches Object.fromEntries and unknown helpers inside useCallback while sparing primitive calls", async () => {
    const fromEntries = await verifyPingPong([
      {
        path: "P.tsx",
        code: `
const rebuild = (f) => Object.fromEntries(Object.entries(f))
export const Page = () => {
  const [filters, setFilters] = useState({ page: 1, q: "" })
  const apply = useCallback((next) => { setFilters(rebuild(next)) }, [])
  return <Bar filters={filters} onChange={apply} />
}
export const Bar = ({ filters, onChange }) => {
  useEffect(() => { if (filters.page >= 1) onChange(filters) }, [filters, onChange])
  return <div>{filters.page}</div>
}`,
      },
    ])
    expect(fromEntries.ok).toBe(false)
    expect(fromEntries.findings[0]?.code).toBe("react-tree-ping-pong-divergence")

    const unknownHelper = await verifyPingPong([
      {
        path: "P.tsx",
        code: `
export const Page = () => {
  const [filters, setFilters] = useState({ page: 1 })
  const apply = useCallback((next) => { setFilters(normalizeExternally(next)) }, [])
  return <Bar filters={filters} onChange={apply} />
}
export const Bar = ({ filters, onChange }) => {
  useEffect(() => { if (filters.page >= 1) onChange(filters) }, [filters, onChange])
  return <div>{filters.page}</div>
}`,
      },
    ])
    expect(unknownHelper.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified" }))

    const primitiveSafe = await verifyPingPong([
      {
        path: "P.tsx",
        code: `
export const Page = () => {
  const [count, setCount] = useState(1)
  const label = String(Math.max(count, Date.now())).trim()
  const apply = useCallback((n) => { setCount(Number(n)) }, [])
  return <Bar count={count} label={label} onChange={apply} />
}
export const Bar = ({ count, label, onChange }) => {
  useEffect(() => { if (count !== 0) onChange(count) }, [count, label, onChange])
  return <div>{label}</div>
}`,
      },
    ])
    expect(primitiveSafe.ok).toBe(true)
  })

  test("proves symbolic prop clamp safe and catches local-var counter increment", async () => {
    const safeClamp = await verifyPingPong([
      {
        path: "P.tsx",
        code: `
export const Page = ({ totalPages }: {totalPages: number}) => {
  const [filters, setFilters] = useState({ page: 9 })
  return <Bar filters={filters} totalPages={totalPages} onChange={(next) => setFilters({ ...next })} />
}
export const Bar = ({ filters, totalPages, onChange }) => {
  useEffect(() => { if (filters.page > totalPages) onChange({ ...filters, page: totalPages }) }, [filters, totalPages, onChange])
  return <div>{filters.page}</div>
}`,
      },
    ])
    expect([safeClamp.ok, safeClamp.proofLevel, safeClamp.findings.length]).toEqual([true, "smt-proved", 0])
    expect(safeClamp.proved.some((p) => p.property === "ping-pong-termination" && p.level === "smt-proved")).toBe(true)

    const bugUp = await verifyPingPong([
      {
        path: "P.tsx",
        code: `
export const Page = () => {
  const [filters, setFilters] = useState({ page: 1 })
  return <Bar filters={filters} onChange={(next) => setFilters({ ...next })} />
}
export const Bar = ({ filters, onChange }) => {
  useEffect(() => { const nextPage = filters.page + 1; if (filters.page >= 1) onChange({ ...filters, page: nextPage }) }, [filters, onChange])
  return <div>{filters.page}</div>
}`,
      },
    ])
    expect([bugUp.ok, bugUp.findings[0]?.level]).toEqual([false, "smt-proved"])
    expect(safeClamp.receipts.some((r) => r.ruleId === "deep/react/react-tree-ping-pong-divergence" && r.status === "unsat")).toBe(true)
  })
})

describe("deep react-tree: commit-order & ref-attachment", () => {
  test("catches child useLayoutEffect reading parent useLayoutEffect-populated ref", async () => {
    const files = [
      {
        path: "Parent.tsx",
        code: `
import { Child } from "./Child"
export const Parent = () => {
  const panelRef = useRef(null)
  useLayoutEffect(() => {
    panelRef.current = { width: 320 }
  }, [])
  return <Child panelRef={panelRef} />
}
`,
      },
      {
        path: "Child.tsx",
        code: `
export const Child = ({ panelRef }) => {
  useLayoutEffect(() => {
    console.log(panelRef.current.width)
  }, [panelRef])
  return <div />
}
`,
      },
    ]
    const res = await verifyCommitOrder(files)
    expect(res.ok).toBe(false)
    expect(res.findings.some((f) => f.code === "commit-order-child-reads-parent-layout")).toBe(true)
    expect(res.findings[0]?.witness?.length).toBeGreaterThanOrEqual(2)
  })

  test("catches parent useLayoutEffect reading child useEffect-populated Context registry", async () => {
    const files = [
      {
        path: "ctx.tsx",
        code: `export const RegistryContext = createContext(null)`,
      },
      {
        path: "Parent.tsx",
        code: `
import { Child } from "./Child"
import { RegistryContext } from "./ctx"
export const Parent = () => {
  const regRef = useRef(new Map())
  useLayoutEffect(() => {
    regRef.current.get("a")
  }, [])
  return <RegistryContext.Provider value={regRef}><Child /></RegistryContext.Provider>
}
`,
      },
      {
        path: "Child.tsx",
        code: `
import { RegistryContext } from "./ctx"
export const Child = () => {
  const reg = useContext(RegistryContext)
  useEffect(() => {
    reg.current.set("a", true)
  }, [reg])
  return <div />
}
`,
      },
    ]
    const res = await verifyCommitOrder(files)
    expect(res.ok).toBe(false)
    expect(res.findings.some((f) => f.code === "commit-order-layout-reads-passive")).toBe(true)
  })

  test("catches flushSync called inside render and useLayoutEffect", async () => {
    const files = [
      {
        path: "BadFlush.tsx",
        code: `
import { flushSync } from "react-dom"
export const BadFlush = () => {
  flushSync(() => {})
  useLayoutEffect(() => {
    flushSync(() => {})
  }, [])
  return <button onClick={() => flushSync(() => {})}>Ok</button>
}
`,
      },
    ]
    const res = await verifyCommitOrder(files)
    expect(res.ok).toBe(false)
    expect(res.findings.filter((f) => f.code === "commit-order-flush-sync-in-lifecycle")).toHaveLength(2)
  })

  test("passes valid JSX DOM ref and child useImperativeHandle read from parent useLayoutEffect", async () => {
    const files = [
      {
        path: "Parent.tsx",
        code: `
import { Child } from "./Child"
export const Parent = () => {
  const domRef = useRef(null)
  const apiRef = useRef(null)
  useLayoutEffect(() => {
    console.log(domRef.current)
    console.log(apiRef.current)
  }, [])
  return <div ref={domRef}><Child ref={apiRef} /></div>
}
`,
      },
      {
        path: "Child.tsx",
        code: `
export const Child = ({ ref }) => {
  useImperativeHandle(ref, () => ({ focus: () => {} }), [])
  return <input />
}
`,
      },
    ]
    const res = await verifyCommitOrder(files)
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
  })

  test("does not flag render read of initialized useRef(initialValue) updated in useEffect, while still flagging useRef(null)", async () => {
    const files = [
      {
        path: "HeroArt.tsx",
        code: `
export const HeroArt = ({ gameId }: { gameId: string }) => {
  const prevRef = useRef(gameId)
  const prev = prevRef.current
  useEffect(() => {
    prevRef.current = gameId
  }, [gameId])
  return <div>{prev}</div>
}
`,
      },
      {
        path: "NullRef.tsx",
        code: `
export const NullRef = ({ gameId }: { gameId: string }) => {
  const prevRef = useRef<string | null>(null)
  const prev = prevRef.current
  useEffect(() => {
    prevRef.current = gameId
  }, [gameId])
  return <div>{prev}</div>
}
`,
      },
    ]
    const res = await verifyCommitOrder(files)
    const uncommitted = res.findings.filter((f) => f.code === "commit-order-render-reads-uncommitted-ref")
    expect(uncommitted.some((f) => f.file === "HeroArt.tsx")).toBe(false)
    expect(uncommitted.some((f) => f.file === "NullRef.tsx")).toBe(true)
  })
})
