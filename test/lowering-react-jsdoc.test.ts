// End-to-end verification tests for genuine symbolic Dafny/Z3 lowering across
// commit-order, identity-leak, concurrent useOptimistic, and JSDoc contracts.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { verifyCommitOrder, verifyConcurrent, verifyIdentityLeak } from "../src/verify/deep/react-tree"
import { verifyJsdocContracts } from "../src/verify/jsdoc-contracts"

const GIBBERISH_RE = /DafnyDt!|poly!|\bv_\d+__|_module\.|\(define-fun|\(declare-const|\(assert\b|\$Is_|\$Heap|!val!|PhaseRank\(|BuildCommitLog\(/

const assertCleanEnglish = (items: readonly { readonly message: string; readonly counterexample?: string }[]): void => {
  for (const item of items) {
    expect(item.message.trim().length).toBeGreaterThan(10)
    expect(item.message).not.toMatch(GIBBERISH_RE)
    if (item.counterexample !== undefined) {
      expect(item.counterexample.trim().length).toBeGreaterThan(10)
      expect(item.counterexample).not.toMatch(GIBBERISH_RE)
    }
  }
}

describe("L5 lowering: commit-order (RenderCommit via Bayleaf)", () => {
  test("refutes child useLayoutEffect reading parent useLayoutEffect-populated ref with smt-proved", async () => {
    const res = await verifyCommitOrder([
      {
        path: "Tree.tsx",
        code: `
import { useLayoutEffect, useRef } from "react"
export function Parent() {
  const boxRef = useRef<{ width: number } | null>(null)
  useLayoutEffect(() => {
    boxRef.current = { width: 320 }
  }, [])
  return <Child boxRef={boxRef} />
}
export function Child({ boxRef }: { boxRef: { current: { width: number } | null } }) {
  useLayoutEffect(() => {
    void boxRef.current?.width
  }, [boxRef])
  return <div />
}
`,
      },
    ])
    expect(res.ok).toBe(false)
    expect(res.proofLevel).toBe("smt-proved")
    const hit = res.findings.find((f) => f.code === "commit-order-child-reads-parent-layout")
    expect(hit).toBeDefined()
    expect(hit?.level).toBe("smt-proved")
    expect(hit?.counterexample).toContain("Child.useLayoutEffect")
    expect(hit?.counterexample).toContain("Parent.useLayoutEffect")
    assertCleanEnglish(res.findings)
  }, 30_000)

  test("proves DOM ref mutation and child useImperativeHandle read from parent useLayoutEffect", async () => {
    const res = await verifyCommitOrder([
      {
        path: "SafeTree.tsx",
        code: `
import { useImperativeHandle, useLayoutEffect, useRef } from "react"
export function Parent() {
  const domRef = useRef<HTMLDivElement | null>(null)
  const apiRef = useRef<{ focus(): void } | null>(null)
  useLayoutEffect(() => {
    void domRef.current
    void apiRef.current
  }, [])
  return <div ref={domRef}><Child ref={apiRef} /></div>
}
export function Child({ ref }: { ref: unknown }) {
  useImperativeHandle(ref, () => ({ focus: () => {} }), [])
  return <input />
}
`,
      },
    ])
    expect(res.ok).toBe(true)
    expect(res.proofLevel).toBe("smt-proved")
    expect(res.findings).toHaveLength(0)
    expect(res.proved.some((p) => p.level === "smt-proved")).toBe(true)
    expect(res.receipts.length).toBeGreaterThan(0)
  }, 30_000)

  test("refutes layout reading passive effect and flushSync in lifecycle via Bayleaf", async () => {
    const res = await verifyCommitOrder([
      {
        path: "BadLifecycle.tsx",
        code: `
import { createContext, useContext, useEffect, useLayoutEffect, useRef } from "react"
import { flushSync } from "react-dom"
export const RegCtx = createContext<any>(null)
export function Parent() {
  const regRef = useRef(new Map())
  useLayoutEffect(() => {
    regRef.current.get("a")
    flushSync(() => {})
  }, [])
  return <RegCtx.Provider value={regRef}><Child /></RegCtx.Provider>
}
export function Child() {
  const reg = useContext(RegCtx)
  useEffect(() => { reg.current.set("a", 1) }, [reg])
  return <div />
}
`,
      },
    ])
    expect(res.ok).toBe(false)
    expect(res.proofLevel).toBe("smt-proved")
    expect(res.findings.some((f) => f.code === "commit-order-layout-reads-passive" && f.level === "smt-proved")).toBe(true)
    expect(res.findings.some((f) => f.code === "commit-order-flush-sync-in-lifecycle" && f.level === "smt-proved")).toBe(true)
    assertCleanEnglish(res.findings)
  }, 30_000)

  test("never certifies an aborted commit-order check", async () => {
    const ac = new AbortController()
    ac.abort()
    const res = await verifyCommitOrder(
      [
        {
          path: "Fallback.tsx",
          code: `
import { useLayoutEffect, useRef } from "react"
export const Parent = () => {
  const boxRef = useRef(null)
  useLayoutEffect(() => { boxRef.current = 1 }, [])
  return <Child boxRef={boxRef} />
}
export const Child = ({ boxRef }) => {
  useLayoutEffect(() => { void boxRef.current }, [boxRef])
  return <div />
}
`,
        },
      ],
      { z3Path: "/nonexistent/z3", signal: ac.signal }
    )
    expect(res.proofLevel).toBe("unverified")
    expect(res.receipts).toEqual([])
    expect(res.proved).toEqual([])
    expect(res.findings.every((f) => f.severity === "inconclusive")).toBe(true)
  })
})

describe("L5 lowering: identity-leak (Z3 2-safety)", () => {
  test("synthesizes colliding userA/userB witness on unkeyed tree and lossy modulo key", async () => {
    const unkeyed = await verifyIdentityLeak([
      { path: "App.tsx", code: `import {Editor} from "./Editor";export const App = ({ userId }: { userId: number }) => <Editor userId={userId} />` },
      {
        path: "Editor.tsx",
        code: `import {useState} from "react";export const Editor = ({ userId }: { userId: number }) => { const [draft] = useState(userId); return <input value={String(draft)} /> }`,
      },
    ])
    expect(unkeyed.ok).toBe(false)
    expect(unkeyed.proofLevel).toBe("smt-proved")
    const leak = unkeyed.findings.find((f) => f.code === "identity-leak-missing-key")
    expect(leak?.level).toBe("smt-proved")
    expect(leak?.counterexample).toMatch(/userId: -?\d+ -> -?\d+/)
    expect(leak?.counterexample).toContain("fresh mount")
    expect(unkeyed.receipts.some((r) => r.engine === "smt" && r.ruleId === "deep/react/identity-leak-missing-key")).toBe(true)
    assertCleanEnglish(unkeyed.findings)

    const lossy = await verifyIdentityLeak([
      { path: "App.tsx", code: `import {Editor} from "./Editor";export const App = ({ userId }: { userId: number }) => <Editor key={userId % 2} userId={userId} />` },
      {
        path: "Editor.tsx",
        code: `import {useState} from "react";export const Editor = ({ userId }: { userId: number }) => { const [draft] = useState(userId); return <input value={String(draft)} /> }`,
      },
    ])
    expect(lossy.ok).toBe(false)
    expect(lossy.proofLevel).toBe("smt-proved")
    expect(lossy.findings.some((f) => f.code === "identity-leak-missing-key" && f.level === "smt-proved")).toBe(true)
    assertCleanEnglish(lossy.findings)
  })

  test("proves identity isolation for injective key={userId} and template key with Z3 receipt", async () => {
    const keyed = await verifyIdentityLeak([
      { path: "App.tsx", code: `import {Editor} from "./Editor";export const App = ({ userId }: { userId: string }) => <Editor key={\`user-\${userId}\`} userId={userId} />` },
      {
        path: "Editor.tsx",
        code: `import {useState} from "react";export const Editor = ({ userId }: { userId: string }) => { const [draft] = useState(userId); return <input value={draft} /> }`,
      },
    ])
    expect(keyed.ok).toBe(true)
    expect(keyed.proofLevel).toBe("smt-proved")
    expect(keyed.findings).toHaveLength(0)
    expect(keyed.proved.some((p) => p.level === "smt-proved")).toBe(true)
    expect(keyed.receipts.length).toBeGreaterThan(0)
  })

  test("uses explicit fallback to static-ir-proved when z3 is unavailable", async () => {
    const res = await verifyIdentityLeak(
      [
        { path: "App.tsx", code: `import {Editor} from "./Editor";export const App = ({ userId }: { userId: string }) => <Editor userId={userId} />` },
        {
          path: "Editor.tsx",
          code: `import {useState} from "react";export const Editor = ({ userId }: { userId: string }) => { const [draft] = useState(userId); return <input value={draft} /> }`,
        },
      ],
      { z3Path: "/nonexistent/z3" }
    )
    expect(res.ok).toBe(false)
    expect(res.proofLevel).toBe("static-ir-proved")
  })
})

describe("L5 lowering: concurrent useOptimistic (Z3 2-action commutativity)", () => {
  test("refutes non-commutative add/mul scalar reducer with concrete Z3 counterexample", async () => {
    const res = await verifyConcurrent([
      {
        path: "Calc.tsx",
        code: `
import { useOptimistic } from "react"
export function Calc() {
  const [val] = useOptimistic(1, (state: number, action: { type: "add" | "mul"; n: number }) =>
    action.type === "mul" ? state * action.n : state + action.n
  )
  return <div>{val}</div>
}
`,
      },
    ])
    expect(res.ok).toBe(false)
    expect(res.proofLevel).toBe("smt-proved")
    const hit = res.findings.find((f) => f.code === "concurrent-optimistic-rollback-clobber")
    expect(hit?.level).toBe("smt-proved")
    expect(hit?.counterexample).toMatch(/produces -?\d+, whereas reversing the order produces -?\d+/)
    assertCleanEnglish(res.findings)
  })

  test("proves commutative scalar addition and id-keyed array reducers with Z3 receipts", async () => {
    const scalarOk = await verifyConcurrent([
      {
        path: "Counter.tsx",
        code: `
import { useOptimistic } from "react"
export function Counter() {
  const [val] = useOptimistic(0, (state: number, delta: number) => state + delta)
  return <div>{val}</div>
}
`,
      },
    ])
    expect(scalarOk.ok).toBe(true)
    expect(scalarOk.proofLevel).toBe("smt-proved")
    expect(scalarOk.receipts.length).toBeGreaterThan(0)

    const idOk = await verifyConcurrent([
      {
        path: "List.tsx",
        code: `
import { useOptimistic } from "react"
type Item = { id: string; liked: boolean }
export function List({ items }: { items: Item[] }) {
  const [opt] = useOptimistic(items, (list: Item[], action: { id: string; liked: boolean }) =>
    list.map((it) => (it.id === action.id ? { ...it, liked: action.liked } : it))
  )
  return <div>{opt.length}</div>
}
`,
      },
    ])
    expect(idOk.ok).toBe(true)
    expect(idOk.proofLevel).toBe("smt-proved")
    expect(idOk.receipts.length).toBeGreaterThan(0)
  })

  test("catches examples/react/ConcurrentFeed.tsx index-based clobber as smt-proved", async () => {
    const feedPath = join(import.meta.dir, "..", "examples", "react", "ConcurrentFeed.tsx")
    const res = await verifyConcurrent([{ path: "ConcurrentFeed.tsx", code: readFileSync(feedPath, "utf8") }])
    expect(res.ok).toBe(false)
    expect(res.proofLevel).toBe("smt-proved")
    expect(res.findings.some((f) => f.code === "concurrent-optimistic-rollback-clobber" && f.level === "smt-proved")).toBe(true)
    assertCleanEnglish(res.findings)
  })

  test("refutes switch-statement set vs add overwrite reducer", async () => {
    const res = await verifyConcurrent([
      {
        path: "SwitchOpt.tsx",
        code: `
import { useOptimistic } from "react"
function reduce(state: number, action: { type: "add" | "set"; n: number }) {
  switch (action.type) {
    case "set": return action.n
    case "add": return state + action.n
    default: return state
  }
}
export function SwitchOpt() {
  const [v] = useOptimistic(0, reduce)
  return <div>{v}</div>
}
`,
      },
    ])
    expect(res.ok).toBe(false)
    expect(res.proofLevel).toBe("smt-proved")
    assertCleanEnglish(res.findings)
  })
})

describe("L5 lowering: jsdoc-contracts (Bayleaf CFG cleanup + Z3 invariants)", () => {
  test("catches disposer leak on early return and partial branch while proving try/finally and all-branch disposal", async () => {
    const report = await verifyJsdocContracts([
      {
        path: "lib.ts",
        code: `
/** @screenproof-cleanup */
export function subscribe(): () => void { return () => {} }
`,
      },
      {
        path: "cases.ts",
        code: `
import { subscribe } from "./lib"
export function leakEarly(cond: boolean) {
  const stop = subscribe()
  if (cond) return 0
  stop()
  return 1
}
export function leakBranch(cond: boolean) {
  const stop = subscribe()
  if (cond) {
    stop()
  }
}
export function safeTryFinally(cond: boolean) {
  const stop = subscribe()
  try {
    if (cond) return 0
    return 1
  } finally {
    stop()
  }
}
export function safeBothBranches(cond: boolean) {
  const stop = subscribe()
  if (cond) {
    stop()
    return 0
  }
  stop()
  return 1
}
`,
      },
    ])
    const leaks = report.findings.filter((f) => f.code === "core/jsdoc-cleanup-leak")
    expect(leaks).toHaveLength(2)
    expect(leaks.every((f) => f.level === "smt-proved")).toBe(true)
    expect(leaks.every((f) => f.counterexample?.includes("cond"))).toBe(true)
    assertCleanEnglish(leaks)
    const provedCleanups = report.proved.filter((p) => p.property.includes("cleanup") && p.level === "smt-proved")
    expect(provedCleanups).toHaveLength(2)
  }, 30_000)

  test("proves and refutes @screenproof-invariant with clean English counterexamples (Int & Bool)", async () => {
    const report = await verifyJsdocContracts([
      {
        path: "invs.ts",
        code: `
/** @screenproof-invariant x >= 0 => result >= x */
export const inc = (x: number) => x + 1

/** @screenproof-invariant flag => result === flag */
export const idBool = (flag: boolean) => flag

/** @screenproof-invariant result > x */
export const badId = (x: number) => x

/** @screenproof-invariant x >= 0 => result > 0 */
export const badZero = (x: number) => (x > 0 ? x : 0)
`,
      },
    ])
    expect(report.proved.some((p) => p.subject === "invs.ts:inc" && p.level === "smt-proved")).toBe(true)
    expect(report.proved.some((p) => p.subject === "invs.ts:idBool" && p.level === "smt-proved")).toBe(true)
    const badFindings = report.findings.filter((f) => f.code === "core/jsdoc-invariant-violation")
    expect(badFindings).toHaveLength(2)
    expect(badFindings.every((f) => f.level === "smt-proved")).toBe(true)
    expect(badFindings.every((f) => f.counterexample?.includes("does not hold"))).toBe(true)
    assertCleanEnglish(badFindings)
  })
})
