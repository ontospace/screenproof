// Inter-component React tree deep verification: ping-pong and commit-order checks.
import { describe, expect, test } from "bun:test"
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
    expect(f.level).toBe("smt-proved")
    expect(f.witness?.length).toBeGreaterThanOrEqual(3)
    expect(f.counterexample).toContain("SearchPage.tsx")
    expect(f.counterexample).toContain("FilterBar.tsx")
  })

  test("catches Zustand-style store ping-pong across two components", async () => {
    const files = [
      {
        path: "store.ts",
        code: `export const useFilterStore = create((set) => ({ a: {}, b: {}, setA: (a) => set({ a }), setB: (b) => set({ b }) }))`,
      },
      {
        path: "PaneA.tsx",
        code: `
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

  test("passes strictly ranked numeric decrement loop (Z3 QF_LIA unsat)", async () => {
    const files = [
      {
        path: "Page.tsx",
        code: `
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
    expect(res.receipts.length).toBeGreaterThanOrEqual(1)
  })

  test("passes primitive-dependency fixed FilterBar with zero false positives", async () => {
    const files = [
      {
        path: "SearchPage.tsx",
        code: `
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

  test("uses explicit fallback to static-ir-proved when z3 binary is missing", async () => {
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
    expect(res.proofLevel).toBe("static-ir-proved")
    expect(res.findings[0]?.level).toBe("static-ir-proved")
  })

  test("proves terminating fresh object spread updates via Z3 QF_LIA before rejecting allocation", async () => {
    const guardedConst = [
      {
        path: "SearchPage.tsx",
        code: `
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
    expect(r1.receipts.length).toBeGreaterThanOrEqual(1)
    expect(r1.proved.some((p) => p.property === "ping-pong-termination" && p.level === "smt-proved")).toBe(true)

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
    expect(r2.proofLevel).toBe("smt-proved")
    expect(r2.findings).toHaveLength(0)
    expect(r2.receipts.length).toBeGreaterThanOrEqual(1)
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
      setFlag(false)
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

  test("proves string guards terminating and diverging via Z3 QF_S/QF_SLIA", async () => {
    const mk = (guard: string, nextVal: string) => [
      { path: "P.tsx", code: `export const P = () => { const [f, setF] = useState({ q: "x" }); return <B f={f} onC={(n) => setF({ ...n })} /> }` },
      { path: "B.tsx", code: `export const B = ({ f, onC }) => { useEffect(() => { if (${guard}) onC({ ...f, q: ${nextVal} }) }, [f, onC]); return <div /> }` },
    ]
    const safeEq = await verifyPingPong(mk('f.q !== ""', '""'))
    expect([safeEq.ok, safeEq.proofLevel, safeEq.findings.length]).toEqual([true, "smt-proved", 0])
    const safeLen = await verifyPingPong(mk("f.q.length > 0", '""'))
    expect([safeLen.ok, safeLen.proofLevel, safeLen.findings.length]).toEqual([true, "smt-proved", 0])
    const safeTrim = await verifyPingPong(mk('f.q.trim() !== ""', '""'))
    expect([safeTrim.ok, safeTrim.proofLevel, safeTrim.findings.length]).toEqual([true, "smt-proved", 0])
    const bugAppend = await verifyPingPong(mk('f.q !== "done"', 'f.q + "a"'))
    expect([bugAppend.ok, bugAppend.findings[0]?.level]).toEqual([false, "smt-proved"])
    const bugConst = await verifyPingPong(mk('f.q !== ""', '"x"'))
    expect([bugConst.ok, bugConst.findings[0]?.level]).toEqual([false, "smt-proved"])
  })

  test("proves boolean guards terminating and diverging via Z3 QF_UF", async () => {
    const mk = (guard: string, upd: string) => [
      { path: "P.tsx", code: `export const P = () => { const [f, setF] = useState({ open: true, ready: false }); return <B f={f} onC={(n) => setF({ ...n })} /> }` },
      { path: "B.tsx", code: `export const B = ({ f, onC }) => { useEffect(() => { if (${guard}) onC({ ...f, ${upd} }) }, [f, onC]); return <div /> }` },
    ]
    const safeClose = await verifyPingPong(mk("f.open", "open: false"))
    expect([safeClose.ok, safeClose.proofLevel, safeClose.findings.length]).toEqual([true, "smt-proved", 0])
    const safeReady = await verifyPingPong(mk("!f.ready", "ready: true"))
    expect([safeReady.ok, safeReady.proofLevel, safeReady.findings.length]).toEqual([true, "smt-proved", 0])
    const bugStayOpen = await verifyPingPong(mk("f.open", "open: true"))
    expect([bugStayOpen.ok, bugStayOpen.findings[0]?.level]).toEqual([false, "smt-proved"])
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
    expect(rMap.ok).toBe(false)
  })
})

describe("deep react-tree: commit-order & ref-attachment", () => {
  test("catches child useLayoutEffect reading parent useLayoutEffect-populated ref", async () => {
    const files = [
      {
        path: "Parent.tsx",
        code: `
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
})
