// Inter-component React tree deep verification: identity-leak, concurrent rendering, and umbrella API.
import { describe, expect, test } from "bun:test"
import { loadTypeScript } from "../src/verify/hir"
import { verifyConcurrent, verifyIdentityLeak, verifyReactTreeDeep } from "../src/verify/deep/react-tree/index"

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
    expect(leak?.level).toBe("smt-proved")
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
    expect(f?.level).toBe("smt-proved")
    expect(f?.message).not.toContain("\n")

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
