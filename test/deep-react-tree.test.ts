// lemmascript-exempt(test-harness): Unit tests for inter-component React tree & concurrent rendering deep formal verification.
import { describe, expect, test } from "bun:test"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { loadTypeScript } from "../src/verify/hir"
import { verifyCommitOrder, verifyConcurrent, verifyIdentityLeak, verifyPingPong, verifyReactTreeDeep } from "../src/verify/deep/react-tree/index"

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
    expect(f.level).toBe("static-ir-proved")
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

  test("honestly falls back to static-ir-proved when z3 binary is missing", async () => {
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

describe("deep react-tree: identity-leak 2-safety & input totality", () => {
  test("catches missing key across App -> UserProfile -> ProfileTabs -> NotesEditor", async () => {
    const files = [
      {
        path: "App.tsx",
        code: `
export const App = ({ selectedUserId }) => {
  return <UserProfile userId={selectedUserId} />
}
`,
      },
      {
        path: "UserProfile.tsx",
        code: `
export const UserProfile = ({ userId }) => {
  return <ProfileTabs userId={userId} />
}
`,
      },
      {
        path: "ProfileTabs.tsx",
        code: `
export const ProfileTabs = ({ userId }) => {
  return <NotesEditor initialNote={userId} />
}
`,
      },
      {
        path: "NotesEditor.tsx",
        code: `
export const NotesEditor = ({ initialNote }) => {
  const [note, setNote] = useState(initialNote)
  return <textarea value={note} onChange={(e) => setNote(e.target.value)} />
}
`,
      },
    ]
    const res = await verifyIdentityLeak(files)
    expect(res.ok).toBe(false)
    const leak = res.findings.find((f) => f.code === "identity-leak-missing-key")
    expect(leak).toBeDefined()
    expect(leak?.level).toBe(findBayleafBinary() !== undefined ? "smt-proved" : "static-ir-proved")
    expect(leak?.file).toBe("ProfileTabs.tsx")
    expect(leak?.counterexample).toContain("alice")
    expect(leak?.counterexample).toContain("bob")
  })

  test("passes same tree when intervening key={userId} is present", async () => {
    const files = [
      {
        path: "App.tsx",
        code: `export const App = ({ selectedUserId }) => <UserProfile key={selectedUserId} userId={selectedUserId} />`,
      },
      {
        path: "UserProfile.tsx",
        code: `export const UserProfile = ({ userId }) => <ProfileTabs userId={userId} />`,
      },
      {
        path: "ProfileTabs.tsx",
        code: `export const ProfileTabs = ({ userId }) => <NotesEditor initialNote={userId} />`,
      },
      {
        path: "NotesEditor.tsx",
        code: `
export const NotesEditor = ({ initialNote }) => {
  const [note, setNote] = useState(initialNote)
  return <textarea value={note} onChange={(e) => setNote(e.target.value)} />
}
`,
      },
    ]
    const res = await verifyIdentityLeak(files)
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
  })

  test("catches controlled <-> uncontrolled transition and passes ?? '' fallback", async () => {
    const bad = [
      {
        path: "Form.tsx",
        code: `
export const Form = ({ user }) => {
  return <input value={user?.name} />
}
`,
      },
    ]
    const badRes = await verifyIdentityLeak(bad)
    expect(badRes.ok).toBe(false)
    expect(badRes.findings.some((f) => f.code === "controlled-uncontrolled-transition")).toBe(true)

    const good = [
      {
        path: "Form.tsx",
        code: `
export const Form = ({ user }) => {
  return <input value={user?.name ?? ""} />
}
`,
      },
    ]
    const goodRes = await verifyIdentityLeak(good)
    expect(goodRes.ok).toBe(true)
    expect(goodRes.findings).toHaveLength(0)
  })

  test("does not leak unrelated ancestor identity props or render-synced UI props into child components", async () => {
    const files = [
      {
        path: "AccountScreen.tsx",
        code: `
          export const AccountScreen = ({ volume }: { volume: number }) => {
            const [selectedBadge] = useState<string | null>(null)
            const [visible] = useState(false)
            return (
              <div>
                <span>{selectedBadge}</span>
                <SettingsSliderRow value={volume} />
                <AppModal visible={visible} />
              </div>
            )
          }
        `,
      },
      {
        path: "SettingsSliderRow.tsx",
        code: `
          export const SettingsSliderRow = ({ value }: { value: number }) => {
            const [labelValue] = useState(value)
            return <span>{labelValue}</span>
          }
        `,
      },
      {
        path: "AppModal.tsx",
        code: `
          export const AppModal = ({ visible }: { visible: boolean }) => {
            const [held, setHeld] = useState(visible)
            if (visible && !held) setHeld(true)
            return <div>{String(held)}</div>
          }
        `,
      },
      {
        path: "Workspace.tsx",
        code: `
          export const Workspace = ({ panelKey }: { panelKey: string | null }) => <SidePanel panelKey={panelKey} />
          export const SidePanel = ({ panelKey }: { panelKey: string | null }) => {
            const [shown, setShown] = useState(panelKey)
            if (panelKey !== shown) setShown(panelKey)
            return <aside>{shown}</aside>
          }
        `,
      },
    ]
    const res = await verifyIdentityLeak(files)
    expect(res.findings.filter((f) => f.code === "identity-leak-missing-key")).toHaveLength(0)
  })
})

describe("deep react-tree: concurrent rendering", () => {
  test("catches external store tearing across transition yield points and passes useSyncExternalStore", async () => {
    const bad = [
      {
        path: "store.ts",
        code: `export let externalStore = { count: 0 }`,
      },
      {
        path: "Header.tsx",
        code: `
export const Header = () => {
  const [isPending, startTransition] = useTransition()
  return <div>{externalStore.count}</div>
}
`,
      },
      {
        path: "Sidebar.tsx",
        code: `
export const Sidebar = () => {
  return <span>{externalStore.count}</span>
}
`,
      },
    ]
    const badRes = await verifyConcurrent(bad)
    expect(badRes.ok).toBe(false)
    expect(badRes.findings.some((f) => f.code === "concurrent-store-tearing")).toBe(true)

    const good = [
      {
        path: "store.ts",
        code: `export let externalStore = { count: 0 }`,
      },
      {
        path: "Header.tsx",
        code: `
export const Header = () => {
  const [isPending, startTransition] = useTransition()
  const count = useSyncExternalStore(sub, () => externalStore.count)
  return <div>{count}</div>
}
`,
      },
      {
        path: "Sidebar.tsx",
        code: `
export const Sidebar = () => {
  const count = useSyncExternalStore(sub, () => externalStore.count)
  return <span>{count}</span>
}
`,
      },
    ]
    const goodRes = await verifyConcurrent(good)
    expect(goodRes.ok).toBe(true)
    expect(goodRes.findings).toHaveLength(0)
  })

  test("catches non-commuting index-based useOptimistic reducer and passes id-keyed reducer", async () => {
    const bad = [
      {
        path: "TodoList.tsx",
        code: `
export const TodoList = ({ items }) => {
  const [opt, addOpt] = useOptimistic(items, (state, action) =>
    state.map((item, i) => (i === action.index ? action.next : item))
  )
  return <div>{opt.length}</div>
}
`,
      },
    ]
    const badRes = await verifyConcurrent(bad)
    expect(badRes.ok).toBe(false)
    const f = badRes.findings.find((x) => x.code === "concurrent-optimistic-rollback-clobber")
    expect(f).toBeDefined()
    expect(f?.level).toBe(findBayleafBinary() !== undefined ? "smt-proved" : "static-ir-proved")

    const good = [
      {
        path: "TodoList.tsx",
        code: `
export const TodoList = ({ items }) => {
  const [opt, addOpt] = useOptimistic(items, (state, action) =>
    state.map((item) => (item.id === action.id ? action.next : item))
  )
  return <div>{opt.length}</div>
}
`,
      },
    ]
    const goodRes = await verifyConcurrent(good)
    expect(goodRes.ok).toBe(true)
    expect(goodRes.findings).toHaveLength(0)
  })

  test("catches use(fetchUser(id)) livelock and missing Suspense/ErrorBoundary, passes bounded prop promise", async () => {
    const bad = [
      {
        path: "App.tsx",
        code: `export const App = ({ id }) => <Profile id={id} />`,
      },
      {
        path: "Profile.tsx",
        code: `
export const Profile = ({ id }) => {
  const data = use(fetchUser(id))
  return <div>{data.name}</div>
}
`,
      },
    ]
    const badRes = await verifyConcurrent(bad)
    expect(badRes.ok).toBe(false)
    expect(badRes.findings.some((f) => f.code === "concurrent-use-promise-livelock")).toBe(true)
    expect(badRes.findings.some((f) => f.code === "concurrent-use-missing-suspense")).toBe(true)
    expect(badRes.findings.some((f) => f.code === "concurrent-use-missing-error-boundary")).toBe(true)

    const good = [
      {
        path: "App.tsx",
        code: `
export const App = ({ userPromise }) => (
  <ErrorBoundary fallback={null}>
    <Suspense fallback={null}>
      <Profile userPromise={userPromise} />
    </Suspense>
  </ErrorBoundary>
)
`,
      },
      {
        path: "Profile.tsx",
        code: `
export const Profile = ({ userPromise }) => {
  const data = use(userPromise)
  return <div>{data.name}</div>
}
`,
      },
    ]
    const goodRes = await verifyConcurrent(good)
    expect(goodRes.ok).toBe(true)
    expect(goodRes.findings).toHaveLength(0)
  })
})

describe("deep react-tree: umbrella verifyReactTreeDeep + cached AST", () => {
  test("runs all 4 checks and accepts pre-parsed sourceFile", async () => {
    const ts = await loadTypeScript()
    expect(ts).toBeDefined()
    const code = `
export const App = ({ userPromise }) => (
  <ErrorBoundary fallback={null}>
    <Suspense fallback={null}>
      <Profile userPromise={userPromise} />
    </Suspense>
  </ErrorBoundary>
)
export const Profile = ({ userPromise }) => {
  const data = use(userPromise)
  return <div>{data.name}</div>
}
`
    const sf = ts!.createSourceFile("App.tsx", code, ts!.ScriptTarget.ES2024, true, ts!.ScriptKind.TSX)
    const report = await verifyReactTreeDeep([{ path: "App.tsx", code, sourceFile: sf }])
    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proved.length).toBeGreaterThanOrEqual(4)
    expect(report.trustBoundary.length).toBeGreaterThanOrEqual(2)
  })
})
