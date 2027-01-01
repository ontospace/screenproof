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
import { UserProfile } from "./UserProfile"
export const App = ({ selectedUserId }: {selectedUserId: string}) => {
  return <UserProfile userId={selectedUserId} />
}
`,
      },
      {
        path: "UserProfile.tsx",
        code: `
import { ProfileTabs } from "./ProfileTabs"
export const UserProfile = ({ userId }: {userId: string}) => {
  return <ProfileTabs userId={userId} />
}
`,
      },
      {
        path: "ProfileTabs.tsx",
        code: `
import { NotesEditor } from "./NotesEditor"
export const ProfileTabs = ({ userId }: {userId: string}) => {
  return <NotesEditor initialNote={userId} />
}
`,
      },
      {
        path: "NotesEditor.tsx",
        code: `
import { useState } from "react"
export const NotesEditor = ({ initialNote }: {initialNote: string}) => {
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
    expect(leak?.counterexample).toContain("fresh mount")
    expect(leak?.witness).toHaveLength(3)
    expect(res.receipts).toContainEqual(expect.objectContaining({ engine: "smt", ruleId: "deep/react/identity-leak-missing-key" }))
  })

  test("passes same tree when intervening key={userId} is present", async () => {
    const files = [
      {
        path: "App.tsx",
        code: `import { UserProfile } from "./UserProfile"
export const App = ({ selectedUserId }: {selectedUserId: string}) => <UserProfile key={selectedUserId} userId={selectedUserId} />`,
      },
      {
        path: "UserProfile.tsx",
        code: `import { ProfileTabs } from "./ProfileTabs"
export const UserProfile = ({ userId }: {userId: string}) => <ProfileTabs userId={userId} />`,
      },
      {
        path: "ProfileTabs.tsx",
        code: `import { NotesEditor } from "./NotesEditor"
export const ProfileTabs = ({ userId }: {userId: string}) => <NotesEditor initialNote={userId} />`,
      },
      {
        path: "NotesEditor.tsx",
        code: `
import { useState } from "react"
export const NotesEditor = ({ initialNote }: {initialNote: string}) => {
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
export const Form = ({ user }: {user?: {name?: string}}) => {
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
export const Form = ({ user }: {user?: {name?: string}}) => {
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
  test("catches store tearing in a mounted transition and passes a subscribed snapshot", async () => {
    const source = (tracked: boolean) => [
      { path: "store.ts", code: `export const externalStore = { count: 0 }; export const bump = () => { externalStore.count += 1 }` },
      {
        path: "App.tsx",
        code: `
        import { useTransition, useState, useSyncExternalStore } from "react"
        import { externalStore, bump } from "./store"
        const sub = () => () => {}
        function Header() { const count = ${tracked ? "useSyncExternalStore(sub, () => externalStore.count)" : "externalStore.count"}; return <div>{count}</div> }
        function Sidebar() { const count = ${tracked ? "useSyncExternalStore(sub, () => externalStore.count)" : "externalStore.count"}; return <span>{count}</span> }
        export function App() {
          const [, start] = useTransition()
          const [, update] = useState(0)
          return <main><button onClick={() => start(() => update(1))}>Render</button><button onClick={bump}>Write</button><Header/><Sidebar/></main>
        }
      `,
      },
    ]
    const bad = await verifyConcurrent(source(false))
    expect(bad.findings).toContainEqual(expect.objectContaining({ code: "concurrent-store-tearing", level: "smt-proved" }))
    const good = await verifyConcurrent(source(true))
    expect(good.findings).toHaveLength(0)
    expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/concurrent-store-tearing", level: "smt-proved" }))
  }, 30_000)

  test("catches non-commuting index-based useOptimistic reducer and passes id-keyed reducer", async () => {
    const bad = [
      {
        path: "TodoList.tsx",
        code: `
import {useOptimistic} from "react"
type Item = {id:string,n:number}
export const TodoList = ({ items }:{items:Item[]}) => {
  const [opt, addOpt] = useOptimistic(items, (state:Item[], action:{index:number; next:Item}) =>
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
    expect(f?.counterexample).toContain("position")
    expect(f?.message).not.toContain("\n")

    const good = [
      {
        path: "TodoList.tsx",
        code: `
import {useOptimistic} from "react"
type Item = {id:string,n:number}
export const TodoList = ({ items }:{items:Item[]}) => {
  const [opt, addOpt] = useOptimistic(items, (state:Item[], action:{id:string; next:Item}) =>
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
        code: `import { Profile } from "./Profile"; export const App = ({ id }: {id: string}) => <Profile id={id} />`,
      },
      {
        path: "Profile.tsx",
        code: `
import { use } from "react"
declare function fetchUser(id: string): Promise<{name: string}>
export const Profile = ({ id }: {id: string}) => {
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
import { Suspense } from "react"
import { ErrorBoundary } from "react-error-boundary"
import { Profile } from "./Profile"
export const App = ({ userPromise }: {userPromise: Promise<{name: string}>}) => (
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
import { use } from "react"
export const Profile = ({ userPromise }: {userPromise: Promise<{name: string}>}) => {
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

  test("does not flag local useSharedValue hooks colliding by name across unrelated screens", async () => {
    const files = [
      {
        path: "src/account/CreditsScreen.tsx",
        code: `
export const CreditsScreen = () => {
  const [, startTransition] = useTransition()
  const opacity = useSharedValue(1)
  const translateY = useSharedValue(0)
  const handleFinish = () => { opacity.value = 0; translateY.value = 10; startTransition(() => {}) }
  return <div onClick={handleFinish}>{opacity.value}{translateY.value}</div>
}
`,
      },
      {
        path: "src/account/AppModal.tsx",
        code: `
export const AppModal = () => {
  const opacity = useSharedValue(1)
  const translateY = useSharedValue(0)
  return <div>{opacity.value}{translateY.value}</div>
}
`,
      },
      {
        path: "src/account/DisplayNameSheet.tsx",
        code: `
export const DisplayNameSheet = () => {
  const hint = { text: "" }
  hint.text = "ok"
  return <div>{hint.text}</div>
}
`,
      },
      {
        path: "src/account/OtherSheet.tsx",
        code: `
export const OtherSheet = () => {
  const hint = "ready"
  return <div>{hint}</div>
}
`,
      },
    ]
    const res = await verifyConcurrent(files)
    expect(res.findings.filter((f) => f.code === "concurrent-store-tearing")).toHaveLength(0)
  })

  test("does not form a tearing trace across unrelated mounted roots", async () => {
    const files = [
      {
        path: "src/store.ts",
        code: `export const appState = { count: 0 }; export const bump = () => { appState.count = appState.count + 1 }`,
      },
      {
        path: "src/A.tsx",
        code: `import { appState } from "./store"; export const A = () => { const [, start] = useTransition(); return <div onClick={() => start(() => {})}>{appState.count}</div> }`,
      },
      {
        path: "src/B.tsx",
        code: `import { appState } from "./store"; export const B = () => <span>{appState.count}</span>`,
      },
    ]
    const res = await verifyConcurrent(files)
    expect(res.findings).toHaveLength(0)
    expect(res.proved.filter((claim) => claim.ruleId === "deep/react/concurrent-store-tearing")).toHaveLength(0)
  })

  test("keys components canonically by file:name and resolves cross-file cache helpers across colliding Game components", async () => {
    const files = [
      {
        path: "src/experiments/spectral-sort/scene/library.ts",
        code: `
let loading: Promise<string> | null = null
export function loadLibrary(): Promise<string> {
  loading ??= Promise.resolve("ok")
  return loading
}
`,
      },
      {
        path: "src/experiments/spectral-sort/Game.tsx",
        code: `
import React, { memo } from "react"
import { ErrorBoundary as CanvasErrorBoundary } from "react-error-boundary"
import { loadLibrary } from "./scene/library.ts"
function Scene() {
  const lib = React.use(loadLibrary())
  return <div>{lib}</div>
}
export const Game = memo(() => (
  <CanvasErrorBoundary>
    <React.Suspense fallback={null}>
      <Scene />
    </React.Suspense>
  </CanvasErrorBoundary>
))
`,
      },
      {
        path: "src/experiments/spirit-siege/Game.tsx",
        code: `export const Game = () => <div>siege</div>`,
      },
      {
        path: "src/experiments/moonbell-manor/Game.tsx",
        code: `export const Game = () => <div>moonbell</div>`,
      },
    ]
    const res = await verifyConcurrent(files)
    expect(res.findings.filter((f) => f.code.startsWith("concurrent-use-"))).toHaveLength(0)
  })
})

describe("deep react-tree: umbrella verifyReactTreeDeep + cached AST", () => {
  test("runs all 4 checks and accepts pre-parsed sourceFile", async () => {
    const ts = await loadTypeScript()
    expect(ts).toBeDefined()
    const code = `
import { Suspense } from "react"
import { ErrorBoundary } from "react-error-boundary"
export const App = ({ userPromise }: {userPromise: Promise<{name: string}>}) => (
  <ErrorBoundary fallback={null}>
    <Suspense fallback={null}>
      <Profile userPromise={userPromise} />
    </Suspense>
  </ErrorBoundary>
)
import { use } from "react"
export const Profile = ({ userPromise }: {userPromise: Promise<{name: string}>}) => {
  const data = use(userPromise)
  return <div>{data.name}</div>
}
`
    const sf = ts!.createSourceFile("App.tsx", code, ts!.ScriptTarget.ES2024, true, ts!.ScriptKind.TSX)
    const report = await verifyReactTreeDeep([{ path: "App.tsx", code, sourceFile: sf }])
    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proved.map((claim) => claim.ruleId).sort()).toEqual([
      "deep/react/concurrent-use-missing-error-boundary",
      "deep/react/concurrent-use-missing-suspense",
      "deep/react/concurrent-use-promise-livelock",
    ])
    expect(report.trustBoundary.length).toBeGreaterThanOrEqual(2)
  })
})
