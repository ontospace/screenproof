// Dominance-backed epoch updates and function-local binding escape tests for tenant-purge verification.
import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { isNonEscapingLocal } from "../src/verify/deep/security/tenant-purge-dominance"
import { collectBoundaryVarFacts } from "../src/verify/deep/security/tenant-purge-paths"
import { verifyTenantPurge } from "../src/verify/deep/security/tenant-purge"
import { findZ3Binary } from "../src/verify/smt"

const hasZ3 = findZ3Binary() !== undefined
const parseSf = async (code: string): Promise<ts.SourceFile> => await parseSource("src/epoch.ts", code)

const factsFor = async (code: string): Promise<Awaited<ReturnType<typeof collectBoundaryVarFacts>>> => {
  const sf = await parseSf(code)
  const boundaries = sf.statements
    .filter((s): s is ts.FunctionDeclaration => ts.isFunctionDeclaration(s) && s.body !== undefined && /switch/i.test(s.name?.text ?? ""))
    .map((s) => ({ statements: s.body!.statements, sourceFile: sf }))
  return await collectBoundaryVarFacts(ts, new Set(["gen"]), boundaries)
}

const epochLoad = `
  export async function load(url: string) {
    const start = gen
    const r = await fetch(url)
    if (start !== gen) return
    store.setState(await r.json())
  }
`

describe("tenant-purge dominance over boundary exits", () => {
  test("epoch increment counts only when it dominates every normal exit", async () => {
    expect((await factsFor("let gen = 0\nexport function switchTenant() { gen++ }")).incremented.has("gen")).toBe(true)
    expect((await factsFor("let gen = 0\nexport function switchTenant(x: boolean) { if (x) { gen++ } else { gen += 1 } }")).incremented.has("gen")).toBe(true)
    expect((await factsFor("let gen = 0\nexport function switchTenant(x: boolean) { if (x) gen++ }")).incremented.has("gen")).toBe(false)
    expect((await factsFor("let gen = 0\nexport function switchTenant(x: boolean) { if (x) return; gen++ }")).incremented.has("gen")).toBe(false)
    expect((await factsFor("let gen = 0\nexport function switchTenant() { if (true) return; gen++ }")).incremented.has("gen")).toBe(false)
    expect((await factsFor("let gen = 0\nexport function switchTenant() { if (false) { gen++ } }")).incremented.has("gen")).toBe(false)
    expect((await factsFor("let gen = 0\nexport function switchTenant(ks: string[]) { for (const k of ks) gen++ }")).incremented.has("gen")).toBe(false)
    expect((await factsFor("let gen = 0\nexport function switchTenant() { let gen = 0; gen++ }")).incremented.has("gen")).toBe(false)
  })

  test("a dead-branch epoch bump leaves the async write unguarded", async () => {
    if (!hasZ3) return
    const clean = `let gen = 0\nexport function switchTenant() { gen++ }\n${epochLoad}`
    const dead = `let gen = 0\nexport function switchTenant() { if (true) return; gen++ }\n${epochLoad}`
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: clean }])).ok).toBe(true)
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: dead }])).ok).toBe(false)
  })
})

describe("tenant-purge function-local bindings", () => {
  const nodeNamed = (sf: ts.SourceFile, text: string): ts.Node => {
    let hit: ts.Node | undefined
    const walk = (n: ts.Node): void => {
      if (hit === undefined && ts.isExpressionStatement(n) && n.getText(sf).startsWith(text)) hit = n.expression
      if (hit === undefined) ts.forEachChild(n, walk)
    }
    walk(sf)
    return hit!
  }

  test("escape analysis separates per-call locals from stored or aliased bindings", async () => {
    const sf = await parseSf(`
      self.addEventListener("fetch", (event: any) => { let cached: any; fetch(event.request).then((r) => { cached = r }) })
      export function makeIndex(items: any[]) { const m = new Map(); items.forEach((i) => { m.set(i.tenantId, i) }); return m }
      export function leak(items: any[]) { const m = new Map(); (globalThis as any).idx = m; m.set(items[0].tenantId, 1) }
      export function leakAlias(items: any[]) { const m = new Map(); const a = m; (globalThis as any).idx = a; m.set(items[0].tenantId, 2) }
      export function alias() { const s = store; s.setState({}) }
    `)
    expect(isNonEscapingLocal(ts, nodeNamed(sf, "cached = r"), "cached")).toBe(true)
    expect(isNonEscapingLocal(ts, nodeNamed(sf, "m.set(i.tenantId"), "m", true)).toBe(true)
    expect(isNonEscapingLocal(ts, nodeNamed(sf, "m.set(items[0].tenantId, 1"), "m", true)).toBe(false)
    expect(isNonEscapingLocal(ts, nodeNamed(sf, "m.set(items[0].tenantId, 2"), "m", true)).toBe(false)
    expect(isNonEscapingLocal(ts, nodeNamed(sf, "s.setState"), "s", true)).toBe(false)
  })

  test("service worker local let and helper-returned Map are not shared cross-tenant state", async () => {
    const res = await verifyTenantPurge([
      {
        path: "src/sw.ts",
        code: `
          export function logout() { localStorage.clear() }
          self.addEventListener("fetch", (event: any) => {
            let cached: any = null
            fetch(event.request).then((r) => { cached = r })
          })
          export function indexByTenant(items: any[]) {
            const m = new Map()
            fetch("/api/items").then(() => { for (const i of items) m.set(i.tenantId, i) })
            return m
          }
        `,
      },
    ])
    expect(res.asyncWrites).toHaveLength(0)
    expect(res.findings.filter((f) => f.code === "tenant-purge/stale-async-write")).toHaveLength(0)
  })
})
