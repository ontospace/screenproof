// Formal Z3 security verifier and deep catalog completeness regression tests.
import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { readdirSync, readFileSync, statSync } from "node:fs"
import { join, relative, resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { RULE_CATALOG } from "../src/bin/catalog"
import { verifyAuthProtocol, verifyPermissionXsLeak, verifyTenantPurge } from "../src/verify/deep/security/index"
import { findZ3Binary } from "../src/verify/smt"

const ROOT = resolve(import.meta.dir, "..")
const DEEP_DIR = join(ROOT, "src/verify/deep")
const DOCS_RULES = join(ROOT, "docs/cli.md")
const RAW_SMT_RE = /\(define-fun|\(assert\b|!val!|DafnyDt!|poly!/
const hasZ3 = findZ3Binary() !== undefined

const walkTsFiles = (dir: string, out: string[] = []): string[] => {
  for (const entry of readdirSync(dir)) {
    const abs = join(dir, entry)
    if (statSync(abs).isDirectory()) walkTsFiles(abs, out)
    else if (abs.endsWith(".ts") || abs.endsWith(".tsx")) out.push(abs)
  }
  return out
}

const collectLiteralStrings = (node: ts.TypeNode, out: Set<string>): void => {
  if (ts.isLiteralTypeNode(node) && ts.isStringLiteral(node.literal)) out.add(node.literal.text)
  else if (ts.isUnionTypeNode(node)) for (const t of node.types) collectLiteralStrings(t, out)
}

const collectEmittedDeepCodes = async (): Promise<Map<string, string>> => {
  const emitted = new Map<string, string>()
  const knownPrefixes = ["react-", "commit-order-", "concurrent-", "controlled-", "identity-leak-", "resource-leak-"]
  for (const abs of walkTsFiles(DEEP_DIR)) {
    const rel = relative(DEEP_DIR, abs).replaceAll("\\", "/")
    const suite = rel.split("/")[0] ?? ""
    if (!["react-tree", "security", "concurrency", "systems", "jank"].includes(suite)) continue
    const prefix = suite === "react-tree" ? "deep/react/" : `deep/${suite}/`
    const text = readFileSync(abs, "utf8")
    const sf = await parseSource(rel, text)
    const add = (raw: string): void => {
      if (
        raw.length > 0 &&
        raw !== "concurrent-rendering-safety" &&
        raw !== "commit-order-never" &&
        raw !== "react-tree/identity-leak-2safety" &&
        raw !== "react-tree/optimistic-commutativity" &&
        !(
          (rel === "react-tree/dispatch-ownership.ts" && (raw === "react-state" || raw === "react-router" || raw === "react-router-dom")) ||
          (rel === "react-tree/updater-proof.ts" && raw === "react-state")
        )
      )
        emitted.set(prefix + raw, rel)
    }
    const visit = (n: ts.Node): void => {
      if (ts.isTypeAliasDeclaration(n) && /(?:FindingCode|Code)$/.test(n.name.text)) {
        const s = new Set<string>()
        collectLiteralStrings(n.type, s)
        for (const c of s) add(c)
      }
      if (ts.isInterfaceDeclaration(n) && /Finding$/.test(n.name.text)) {
        for (const m of n.members) {
          if (ts.isPropertySignature(m) && m.name.getText(sf) === "code" && m.type !== undefined) {
            const s = new Set<string>()
            collectLiteralStrings(m.type, s)
            for (const c of s) add(c)
          }
        }
      }
      if (ts.isPropertyAssignment(n) && n.name.getText(sf) === "code") {
        if (ts.isStringLiteral(n.initializer)) add(n.initializer.text)
        else if (ts.isConditionalExpression(n.initializer)) {
          if (ts.isStringLiteral(n.initializer.whenTrue)) add(n.initializer.whenTrue.text)
          if (ts.isStringLiteral(n.initializer.whenFalse)) add(n.initializer.whenFalse.text)
        }
      }
      if (ts.isStringLiteral(n) && suite === "react-tree" && knownPrefixes.some((p) => n.text.startsWith(p))) {
        // Import resolver comparisons refer to module specifiers, not diagnostic codes.
        const p = n.parent
        const resolver = ts.isBinaryExpression(p) && p.left.getText(sf) === "module"
        const imports =
          ts.isArrayLiteralExpression(p) &&
          ts.isPropertyAccessExpression(p.parent) &&
          p.parent.name.text === "includes" &&
          ts.isCallExpression(p.parent.parent) &&
          p.parent.parent.arguments.some((arg) => ts.isPropertyAccessExpression(arg) && arg.expression.getText(sf).endsWith(".moduleSpecifier"))
        if (!resolver && !imports) add(n.text)
      }
      if (ts.isStringLiteral(n) && suite === "systems" && n.text.startsWith("resource-leak-")) add(n.text)
      ts.forEachChild(n, visit)
    }
    visit(sf)
  }
  return emitted
}

describe("formal Z3 deep security verifiers", () => {
  test("auth-protocol runs Dolev-Yao Z3 QF_UF checks with clean attack traces", async () => {
    const bad = await verifyAuthProtocol([
      { path: "src/providers.ts", code: `export const OIDC_PROVIDERS = { google: "https://accounts.google.com", github: "https://github.com" }` },
      {
        path: "src/login.ts",
        code: `
          export function start(url: URL, verifier: string) {
            url.searchParams.set("response_type", "code")
            url.searchParams.set("code_challenge_method", "plain")
            url.searchParams.set("code_verifier", verifier)
          }
        `,
      },
      {
        path: "src/callback.ts",
        code: `
          export function cb(params: URLSearchParams) {
            const code = params.get("code")
            if (params.get("state")) window.opener.postMessage({ code }, "*")
          }
          export function listen() {
            window.addEventListener("message", (e) => { exchangeCode(e.data.code) })
          }
        `,
      },
      {
        path: "src/webauthn.ts",
        code: `export async function stepUp(response: unknown, challenge: string) { return verifyAuthenticationResponse({ response, expectedChallenge: challenge }) }`,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe(hasZ3 ? "smt-proved" : "static-ir-proved")
    expect(bad.findings.length).toBeGreaterThanOrEqual(10)
    for (const f of bad.findings) {
      expect(f.message).not.toMatch(RAW_SMT_RE)
      for (const step of f.trace) expect(step).not.toMatch(RAW_SMT_RE)
    }
    const fallback = await verifyAuthProtocol([{ path: "src/cb.ts", code: `export function cb(p: URLSearchParams) { return p.get("code") && p.get("state") }` }], {
      z3Path: "/nonexistent/z3",
    })
    expect(fallback.proofLevel).toBe("static-ir-proved")
  })

  test("tenant-purge verifies 2-tenant non-interference in Z3 QF_LIA", async () => {
    const bad = await verifyTenantPurge([
      {
        path: "src/state.ts",
        code: `
          import { create } from "zustand"
          export const useDocs = create((set) => ({ rows: [], reset: () => set({ rows: [] }) }))
          let cachedRows: string[] = []
          export function load(url: string) {
            cachedRows = ["secret"]
            fetch(url).then((r) => r.json()).then((d) => { cachedRows = d })
          }
          export function switchTenant(skip: boolean) {
            if (skip) return
            useDocs.getState().reset()
          }
        `,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe(hasZ3 ? "smt-proved" : "static-ir-proved")
    const codes = new Set(bad.findings.map((f) => f.code))
    expect(codes.has("tenant-purge/uncleared-state")).toBe(true)
    expect(codes.has("tenant-purge/partial-path-clear")).toBe(true)
    expect(codes.has("tenant-purge/stale-async-write")).toBe(true)
    for (const f of bad.findings) {
      expect(f.witnessSteps).toHaveLength(4)
      for (const step of f.witnessSteps) expect(step).not.toMatch(RAW_SMT_RE)
    }
  })

  test("permission-xsleak verifies cross-file RBAC implication and XS-Leak information flow in Z3", async () => {
    const bad = await verifyPermissionXsLeak([
      {
        path: "app/admin/page.tsx",
        code: `export async function AdminPage() { const auditLogs = await prisma.auditLog.findMany(); return <AdminGuard><Table rows={auditLogs} /></AdminGuard> }`,
      },
      {
        path: "app/admin/DeleteBar.tsx",
        code: `
          export function DeleteBar({ role, id }: { role: string; id: string }) {
            return <div onKeyDown={() => fetch("/api/users/" + id, { method: "DELETE" })}>{role === "admin" && <button onClick={() => fetch("/api/users/" + id, { method: "DELETE" })}>Del</button>}</div>
          }
        `,
      },
      {
        path: "app/search/Results.tsx",
        code: `export function Results({ results }: { results: { id: string; url: string }[] }) { return <div>{results.map((r) => <iframe key={r.id} src={r.url} />)}</div> }`,
      },
      {
        path: "app/lookup/route.ts",
        code: `export async function GET(exists: boolean) { if (exists) return redirect("/status#found"); else return redirect("/status#missing") }`,
      },
    ])
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe(hasZ3 ? "smt-proved" : "static-ir-proved")
    const codes = new Set(bad.findings.map((f) => f.code))
    expect(codes.has("perm/client-only-guard")).toBe(true)
    expect(codes.has("perm/rbac-ui-action-drift")).toBe(true)
    expect(codes.has("xsleak/frame-count-oracle")).toBe(true)
    expect(codes.has("xsleak/redirect-fragment-oracle")).toBe(true)
    const drift = bad.findings.find((f) => f.code === "perm/rbac-ui-action-drift")
    expect(drift?.witness).toContain("viewer")
    for (const f of bad.findings) {
      expect(f.message).not.toMatch(RAW_SMT_RE)
      expect(f.witness).not.toMatch(RAW_SMT_RE)
    }
  })
})

describe("deep rule catalog completeness", () => {
  test("every emitted code under src/verify/deep/ is registered in RULE_CATALOG with zero duplicates", async () => {
    const ids = RULE_CATALOG.map((r) => r.id)
    const unique = new Set(ids)
    expect(unique.size).toBe(ids.length)

    const emitted = await collectEmittedDeepCodes()
    expect(emitted.size).toBeGreaterThanOrEqual(105)
    const missing: string[] = []
    for (const [id, rel] of emitted) {
      if (!unique.has(id)) missing.push(`${id} (${rel})`)
    }
    expect(missing).toEqual([])
  })

  test("docs/cli.md total rule count matches screenproof rules --profile all --json", () => {
    const res = spawnSync(process.execPath, [join(ROOT, "src/bin/screenproof.ts"), "rules", "--profile", "all", "--json"], { encoding: "utf8", timeout: 15_000 })
    expect(res.status).toBe(0)
    const parsed = JSON.parse(res.stdout) as unknown
    const count = Array.isArray(parsed) ? parsed.length : (parsed as { readonly rules: readonly unknown[] }).rules.length
    expect(count).toBe(RULE_CATALOG.length)
    const docs = readFileSync(DOCS_RULES, "utf8")
    expect(docs).toContain(`${count} catalog rule IDs`)
  })
})
