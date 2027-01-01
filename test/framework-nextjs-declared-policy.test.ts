import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { buildNextjsBatchModule } from "../src/frameworks/nextjs/compose"
import { extractNextjsObligations } from "../src/frameworks/nextjs/extract"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"

const action = "nextjs/server-action-auth"
const route = "nextjs/route-handler-auth"
const tenant = "nextjs/cache-tenant-isolation"

const actions = [
  '"use server"',
  "/** @screenproof-persistence */ declare const ledger: { entries: { create(): Promise<void> } }",
  "/** @screenproof-auth */ declare function witness(): Promise<void>",
  "/** @screenproof-identity */ declare function signatory(): Promise<{ id: string } | null>",
  "declare function preflight(): Promise<boolean>",
  "export async function accepted() { await witness(); await ledger.entries.create() }",
  "export async function aliased() { const who = await signatory(); const alias = who; if (alias === null) return; await ledger.entries.create() }",
  "export async function finallyRuns() { try { await witness(); return } finally { await ledger.entries.create() } }",
  "export async function unknown() { if (!(await preflight())) return; await ledger.entries.create() }",
  "export async function outOfOrder() { const pending = witness(); await ledger.entries.create(); await pending }",
  "export async function joined() { await Promise.all([witness()]); await ledger.entries.create() }",
  "export async function combined() { await Promise.all([witness(), ledger.entries.create()]) }",
].join("\n")

const handler = [
  "/** @screenproof-write */ declare function apply(): Promise<void>",
  "/** @screenproof-auth */ declare function verify(): Promise<void>",
  "async function implementation() { await verify(); await apply() }",
  "async function unchecked() { await apply() }",
  "export { implementation as POST, unchecked as PATCH }",
].join("\n")

const cache = [
  'import { unstable_cache as hold } from "next/cache"',
  "export const keyed = (/** @screenproof-tenant */ section: string) => {",
  "  const capture = section",
  "  return hold(async () => ({ capture }), [`key-${section}`])",
  "}",
  "export const missing = (/** @screenproof-tenant */ section: string) => {",
  "  const capture = section",
  '  return hold(async () => ({ capture }), ["partitions"])',
  "}",
  "export const closure = (/** @screenproof-tenant */ scope: string) => {",
  '  const load = async () => { "use cache"; return { scope } }',
  "  return load",
  "}",
  "export const unsupported = (/** @screenproof-tenant */ scope: string) => hold(async () => ({ scope }), [scope.toLowerCase()])",
].join("\n")

const verify = async (...entries: readonly { readonly path: string; readonly code: string }[]) =>
  nextjsFrameworkPlugin.verify({ codeFiles: entries, tsxFiles: [], allProjectPaths: entries.map((e) => e.path), bayleafBackend: "native", timeoutMs: 15_000 })

describe("Next.js declared source contracts", () => {
  test("orders real identity resolution before writes and finds exported route aliases", async () => {
    const result = await verify({ path: "app/actions.ts", code: actions }, { path: "app/toy/route.ts", code: handler })
    expect(result.proved.map((p) => [p.ruleId, p.subject, p.level])).toEqual([
      [action, "accepted", "smt-proved"],
      [action, "aliased", "smt-proved"],
      [action, "joined", "smt-proved"],
      [route, "POST", "smt-proved"],
    ])
    const invalid = result.findings.filter((f) => f.severity === "error" || f.severity === "warning")
    expect(invalid.map((f) => f.location)).toEqual(["app/actions.ts:8", "app/actions.ts:10", "app/actions.ts:12", "app/toy/route.ts:4"])
    expect(invalid.every((f) => f.level === "smt-proved" && f.counterexample?.includes("without verified caller identity"))).toBe(true)
    expect(result.findings.filter((f) => f.severity === "inconclusive").map((f) => f.location)).toEqual(["app/actions.ts:9"])
    const dafny = buildNextjsBatchModule("DeclaredAuth", await extractNextjsObligations(ts, undefined, "app/actions.ts", actions))
    expect(dafny).toContain("SourcePersistentWrite")
    expect(dafny).toContain("forall candidate: nat")
  }, 25_000)

  test("checks returned tenant dependencies against cache arguments, captures, and key expressions", async () => {
    const result = await verify({ path: "app/caches.ts", code: cache })
    expect(result.proved.map((p) => [p.ruleId, p.line, p.level])).toEqual([
      [tenant, 4, "smt-proved"],
      [tenant, 11, "smt-proved"],
    ])
    expect(result.findings.map((f) => [f.code, f.location, f.severity, f.level])).toEqual([
      [tenant, "app/caches.ts:8", "error", "smt-proved"],
      [tenant, "app/caches.ts:14", "inconclusive", undefined],
    ])
    expect(result.findings[0]?.counterexample).toContain("section")
    const dafny = buildNextjsBatchModule("TenantKey", await extractNextjsObligations(ts, undefined, "app/caches.ts", cache))
    expect(dafny).toContain("SourceCacheKey")
    expect(dafny).toContain("CacheKeyPreservesTenant")
    expect(dafny).toContain("[107, 101, 121, 45] +")
    expect([`key-${"group-a"}`].join(",")).not.toBe([`key-${"group-b"}`].join(","))
  }, 25_000)
})
