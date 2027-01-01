// Tests for Z3-lowered permission dominance, RSC Flight taint reachability, and loop-carried layout thrashing.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import { analyzeLayoutThrash, verifyJankDeep } from "../src/verify/deep/jank"
import { verifyPermissionXsLeak, verifyRscBoundary } from "../src/verify/deep/security"
import { findZ3Binary } from "../src/verify/smt"

const ROOT = resolve(import.meta.dir, "..")
const RAW_SOLVER_RE = /\(define-fun|\(assert\b|\(declare-const|!val!|DafnyDt!|poly!/
const hasZ3 = findZ3Binary() !== undefined
const expectedSmt = hasZ3 ? "smt-proved" : "static-ir-proved"

describe("L3 lowering: permission-xsleak Z3 dominance", () => {
  test("proves safe RBAC dominance for exact role, stricter role, and matching permission guards", async () => {
    const report = await verifyPermissionXsLeak([
      {
        path: "app/admin/page.tsx",
        code: `
          export async function AdminPage() {
            const session = await auth()
            if (!session || session.user.role !== "admin") redirect("/login")
            const auditLogs = await prisma.auditLog.findMany()
            return <AuditTable rows={auditLogs} />
          }
        `,
      },
      {
        path: "app/admin/Users.tsx",
        code: `
          export function Users({ role, id }: { role: string; id: string }) {
            const runDelete = () => {
              if (!hasPermission("users:write")) return
              fetch("/api/users/" + id, { method: "DELETE" })
            }
            return (
              <div>
                {role === "owner" && <button onClick={() => fetch("/api/users/" + id, { method: "DELETE" })}>OwnerDel</button>}
                <button onClick={runDelete}>PermDel</button>
              </div>
            )
          }
        `,
      },
    ])

    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proofLevel).toBe(expectedSmt)
    expect(report.proved.length).toBeGreaterThanOrEqual(2)
    for (const p of report.proved) expect(p.level).toBe(expectedSmt)
  })

  test("synthesizes concrete { role, missingPerm } English witnesses for weak, wrong-perm, and unguarded actions", async () => {
    const report = await verifyPermissionXsLeak([
      {
        path: "app/admin/Actions.tsx",
        code: `
          export function Actions({ role, id }: { role: string; id: string }) {
            const weakDelete = () => {
              if (role === "member" || role === "admin") {
                fetch("/api/users/" + id, { method: "DELETE" })
              }
            }
            const wrongPermDelete = () => {
              if (hasPermission("posts:read")) {
                fetch("/api/users/" + id, { method: "DELETE" })
              }
            }
            return (
              <div>
                {role === "admin" && hasPermission("users:write") && <button onClick={() => fetch("/api/users/" + id, { method: "DELETE" })}>AdminDel</button>}
                <button onClick={weakDelete}>WeakDel</button>
                <button onClick={wrongPermDelete}>WrongPermDel</button>
                <button onClick={() => fetch("/api/users/" + id, { method: "DELETE" })}>OpenDel</button>
              </div>
            )
          }
        `,
      },
    ])

    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe(expectedSmt)
    const drift = report.findings.filter((f) => f.code === "perm/rbac-ui-action-drift")
    expect(drift.length).toBe(3)
    expect(drift.some((f) => f.witness.includes("member") && f.witness.includes("users:write"))).toBe(true)
    expect(drift.some((f) => f.witness.includes("viewer") && f.witness.includes("users:write"))).toBe(true)
    for (const f of report.findings) {
      expect(f.level).toBe(expectedSmt)
      expect(f.message).not.toMatch(RAW_SOLVER_RE)
      expect(f.witness).not.toMatch(RAW_SOLVER_RE)
    }
  })

  test("uses explicit fallback to static-ir-proved when z3 is unavailable", async () => {
    const report = await verifyPermissionXsLeak(
      [{ path: "app/admin/page.tsx", code: `export async function AdminPage() { const rows = await prisma.auditLog.findMany(); return <AdminGuard>{rows}</AdminGuard> }` }],
      { z3Path: "/nonexistent/z3" }
    )
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("static-ir-proved")
    expect(report.findings.some((f) => f.code === "perm/client-only-guard")).toBe(true)
  })
})

describe("L3 lowering: rsc-boundary Z3 Flight taint reachability", () => {
  test("proves non-interference when server explicitly projects safe DTO fields", async () => {
    const report = await verifyRscBoundary([
      { path: "app/ProfileCard.tsx", code: `"use client"\nexport function ProfileCard(props: { name: string }) { return <div>{props.name}</div> }` },
      {
        path: "app/profile/page.tsx",
        code: `
          import { ProfileCard } from "../ProfileCard"
          export async function ProfilePage(id: string) {
            const user = await prisma.user.findUnique({ where: { id }, select: { id: true, name: true } })
            return <ProfileCard name={user.name} />
          }
        `,
      },
    ])

    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proofLevel).toBe(expectedSmt)
    const claim = report.proved.find((p) => p.property === "flight-secret-non-interference")
    expect(claim).toBeDefined()
    expect(claim?.level).toBe(expectedSmt)
  })

  test("detects transitive local aliases, cross-module helper passthrough, and process.env secret leaks with English taint paths", async () => {
    const report = await verifyRscBoundary([
      { path: "app/ClientPanel.tsx", code: `"use client"\nexport function ClientPanel(props: { data?: unknown; cfg?: string }) { return <div>{String(props.cfg)}</div> }` },
      {
        path: "app/helpers/users.ts",
        code: `
          export async function loadRawAccount(id: string) {
            return prisma.user.findUnique({ where: { id } })
          }
          export function wrapPayload(u: unknown) {
            return { profile: u }
          }
        `,
      },
      {
        path: "app/account/page.tsx",
        code: `
          import { ClientPanel } from "../ClientPanel"
          import { loadRawAccount, wrapPayload } from "../helpers/users"
          export async function AccountPage(id: string) {
            const raw = await loadRawAccount(id)
            const copy = raw
            const payload = wrapPayload(copy)
            const key = process.env.STRIPE_SECRET_KEY
            return <ClientPanel data={payload} cfg={key} />
          }
        `,
      },
    ])

    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe(expectedSmt)
    const leaks = report.findings.filter((f) => f.code === "rsc/flight-secret-leak")
    expect(leaks.length).toBe(2)
    expect(leaks.some((f) => f.witness?.includes("raw DB query") && f.witness?.includes("copy") && f.witness?.includes("payload"))).toBe(true)
    expect(leaks.some((f) => f.witness?.includes("process.env.STRIPE_SECRET_KEY"))).toBe(true)
    for (const f of leaks) {
      expect(f.level).toBe(expectedSmt)
      expect(f.message).not.toMatch(RAW_SOLVER_RE)
      expect(f.witness ?? "").not.toMatch(RAW_SOLVER_RE)
    }
  })

  test("uses explicit fallback to static-ir-proved when z3 is unavailable", async () => {
    const report = await verifyRscBoundary(
      [
        { path: "app/C.tsx", code: `"use client"\nexport function C(props: { secret: string }) { return <div>{props.secret}</div> }` },
        { path: "app/p.tsx", code: `import { C } from "./C"\nexport const P = (s: string) => <C secret={s} />` },
      ],
      { z3Path: "/nonexistent/z3" }
    )
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("static-ir-proved")
    expect(report.findings.some((f) => f.code === "rsc/flight-secret-leak")).toBe(true)
  })
})

describe("L3 lowering: bounded layout pipeline execution", () => {
  test("checks mutually exclusive loop-invariant branches at each modeled array size", async () => {
    const src = `
      function applyPhase(items: HTMLElement[], mode: string) {
        for (const el of items) {
          if (mode === "read") {
            void el.offsetHeight
          } else {
            el.style.width = "10px"
          }
        }
      }
      function splitPhases(items: HTMLElement[], phase: string) {
        for (const el of items) {
          if (phase === "measure") void el.getBoundingClientRect()
          if (phase === "apply") el.style.height = "20px"
        }
      }
    `
    const report = await analyzeLayoutThrash(src, "guarded.ts")
    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proofLevel).toBe("bounded-model-checked")
  })

  test("catches loop-carried dependency when branch guard variable is mutated across iterations", async () => {
    const src = `
      function alternating(items: HTMLElement[], dirty: boolean) {
        for (const el of items) {
          if (dirty) {
            el.style.width = "10px"
            dirty = false
          } else {
            void el.offsetHeight
            dirty = true
          }
        }
      }
    `
    const report = await analyzeLayoutThrash(src, "alternating.ts")
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("bounded-model-checked")
    const finding = report.findings.find((f) => f.code === "forced-reflow-loop-cycle")
    expect(finding).toBeDefined()
    expect(finding?.level).toBe("bounded-model-checked")
    expect(finding?.loopCarried).toBe(true)
    expect(finding?.cycleWitness).toContain("back-edge")
    expect(finding?.cycleWitness).toContain("dirty")
    expect(finding?.message).not.toMatch(RAW_SOLVER_RE)
    expect(finding?.cycleWitness ?? "").not.toMatch(RAW_SOLVER_RE)
  })

  test("VirtualListScroller.tsx exposes the loop-carried reflow and frame cost without a passing claim", async () => {
    const vlsPath = resolve(ROOT, "examples/jank/VirtualListScroller.tsx")
    const vlsCode = readFileSync(vlsPath, "utf8")
    const thrash = await analyzeLayoutThrash(vlsCode, "examples/jank/VirtualListScroller.tsx")
    expect(thrash.ok).toBe(false)
    expect(thrash.proofLevel).toBe("bounded-model-checked")
    const cycle = thrash.findings.find((f) => f.code === "forced-reflow-loop-cycle")
    expect(cycle).toBeDefined()
    expect(cycle?.level).toBe("bounded-model-checked")
    expect(cycle?.loopCarried).toBe(true)
    expect(cycle?.cycleWitness).toContain("back-edge")
    expect(cycle?.cycleWitness ?? "").not.toMatch(RAW_SOLVER_RE)

    const deep = await verifyJankDeep(vlsCode, "examples/jank/VirtualListScroller.tsx", { maxItems: 500 })
    expect(deep.ok).toBe(false)
    expect(deep.findings.some((f) => f.code === "forced-reflow-loop-cycle")).toBe(true)
    expect(deep.findings.some((f) => f.code === "frame-budget-exceeded")).toBe(true)
    expect(deep.verificationReceipt.proved).toEqual([])
  })

  test("the layout state model runs independently of Z3", async () => {
    const src = `function f(items: HTMLElement[]) { for (const el of items) { const h = el.offsetHeight; el.style.width = h + "px" } }`
    const report = await analyzeLayoutThrash(src, "fallback.ts", { z3Path: "/nonexistent/z3" })
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("bounded-model-checked")
    expect(report.findings.some((f) => f.code === "forced-reflow-loop-cycle")).toBe(true)
  })
})
