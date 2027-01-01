// Mutation and soundness tests for real CFG-to-SMT2 tenant-purge verification.
import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { buildAsyncCfgSmt2 } from "../src/verify/deep/security/tenant-purge-async-cfg"
import { buildCellCfgSmt2 } from "../src/verify/deep/security/tenant-purge-cfg"
import { collectBoundaryVarFacts, makeKeySite } from "../src/verify/deep/security/tenant-purge-paths"
import { verifyTenantPurge } from "../src/verify/deep/security/tenant-purge"
import { findZ3Binary } from "../src/verify/smt"

const hasZ3 = findZ3Binary() !== undefined
const stripSmtComments = (smt2: string): string =>
  smt2
    .split(/\r?\n/)
    .map((l) => l.replace(/;.*$/, "").trim())
    .filter((l) => l.length > 0)
    .join("\n")

const parseSf = async (code: string, path = "src/test.ts"): Promise<ts.SourceFile> => await parseSource(path, code)

const buildBoundaryCellSmt = async (boundaryCode: string, cellName = "store", keyExpr?: string): Promise<string> => {
  const sf = await parseSf(boundaryCode)
  const boundaries = sf.statements
    .filter((s): s is ts.FunctionDeclaration => ts.isFunctionDeclaration(s) && s.name !== undefined && s.body !== undefined)
    .map((s) => ({ name: s.name!.text, location: `src/test.ts:1`, statements: s.body!.statements, sourceFile: sf }))
  const keySites =
    keyExpr !== undefined ? [makeKeySite(ts, sf, (await parseSf(`const __k = ${keyExpr}`)).statements[0]!.getChildAt(0).getChildAt(0) as ts.Expression, "src/test.ts:1")] : []
  const built = buildCellCfgSmt2(ts, { name: cellName, kind: "zustand", keySites }, boundaries, sf)
  if (built.kind !== "ok") throw new Error(`Expected ok SMT2 build, got ${built.kind}: ${built.reason}`)
  return built.smt2
}

const buildAsyncSiteSmt = async (code: string, mutSubstr: string, withFacts = true): Promise<string> => {
  const sf = await parseSf(code)
  const boundaries = sf.statements
    .filter((s): s is ts.FunctionDeclaration => ts.isFunctionDeclaration(s) && s.name !== undefined && s.body !== undefined && /logout|switch/i.test(s.name.text))
    .map((s) => ({ name: s.name!.text, location: "src/test.ts:1", statements: s.body!.statements, sourceFile: sf }))
  const moduleLets = new Set<string>()
  for (const s of sf.statements) {
    if (ts.isVariableStatement(s) && (s.declarationList.flags & ts.NodeFlags.Let) !== 0) {
      for (const d of s.declarationList.declarations) if (ts.isIdentifier(d.name)) moduleLets.add(d.name.text)
    }
  }
  const loadFn = sf.statements.find((s): s is ts.FunctionDeclaration => ts.isFunctionDeclaration(s) && s.name?.text === "load")!
  const body = loadFn.body!
  let mutNode: ts.Node | undefined
  const walk = (n: ts.Node): void => {
    if (mutNode !== undefined) return
    if (ts.isCallExpression(n) && n.getText(sf).includes(mutSubstr)) {
      mutNode = n
      return
    }
    ts.forEachChild(n, walk)
  }
  walk(body)
  if (mutNode === undefined) throw new Error(`Mutation node containing ${mutSubstr} not found`)
  const fetchIdx = body.statements.findIndex((s) => s.getText(sf).includes("fetch("))
  const pre = fetchIdx >= 0 ? body.statements.slice(0, fetchIdx + 1) : []
  const cbStmts = fetchIdx >= 0 ? body.statements.slice(fetchIdx + 1) : body.statements
  const facts = withFacts ? await collectBoundaryVarFacts(ts, moduleLets, boundaries) : undefined
  const built = buildAsyncCfgSmt2(ts, {
    location: "src/test.ts:1",
    source: "await",
    targetName: "store",
    callbackStatements: cbStmts,
    enclosingBeforeStatements: pre,
    mutationNode: mutNode,
    sourceFile: sf,
    hasSignalOpt: code.includes("signal:"),
    ...(facts !== undefined ? { boundaryFacts: facts } : {}),
  })
  if (built.kind !== "ok") throw new Error(`Expected ok async SMT2 build, got ${built.kind}: ${built.reason}`)
  return built.smt2
}

describe("tenant-purge real CFG-to-SMT2 lowering", () => {
  test("never emits laundered boolean template variables", async () => {
    const cellSmt = await buildBoundaryCellSmt(`export function logout(a: boolean) { if (a) store.clear(); else store.clear(); }`)
    const asyncSmt = await buildAsyncSiteSmt(
      `export async function load(url: string, ac: AbortController) { const r = await fetch(url, { signal: ac.signal }); if (ac.signal.aborted) return; store.setState(await r.json()); }`,
      "store.setState"
    )
    for (const smt of [cellSmt, asyncSmt]) {
      expect(smt).not.toContain("is_keyed")
      expect(smt).not.toContain("path_clears")
      expect(smt).not.toContain("guard_enabled")
    }
  })

  test("if/else clear mutation changes non-comment SMT2, flips verdict, and names branch in witness", async () => {
    if (!hasZ3) return
    const cleanCode = `
      import { create } from "zustand"
      export const store = create((set) => ({ rows: [], clear: () => set({ rows: [] }) }))
      export function logout(flag: boolean) { if (flag) { store.clear() } else { store.clear() } }
    `
    const buggyCode = `
      import { create } from "zustand"
      export const store = create((set) => ({ rows: [], clear: () => set({ rows: [] }) }))
      export function logout(flag: boolean) { if (flag) { store.clear() } else { console.log("skip") } }
    `
    expect(stripSmtComments(await buildBoundaryCellSmt(cleanCode))).not.toBe(stripSmtComments(await buildBoundaryCellSmt(buggyCode)))
    const clean = await verifyTenantPurge([{ path: "src/app.ts", code: cleanCode }])
    const buggy = await verifyTenantPurge([{ path: "src/app.ts", code: buggyCode }])
    expect(clean.ok).toBe(true)
    expect(clean.proofLevel).toBe("smt-proved")
    expect(buggy.ok).toBe(false)
    expect(buggy.proofLevel).toBe("smt-proved")
    const f = buggy.findings.find((x) => x.stateName === "store")!
    expect(f.code).toBe("tenant-purge/partial-path-clear")
    expect(f.witnessSteps[1]).toContain("false branch of if (flag)")
  })

  test("switch default clear mutation and fallthrough change SMT2 and flip verdict", async () => {
    if (!hasZ3) return
    const cleanCode = `
      import { create } from "zustand"
      export const store = create((set) => ({ rows: [], clear: () => set({ rows: [] }) }))
      export function switchTenant(mode: string) { switch (mode) { case "a": case "b": store.clear(); break; default: store.clear(); } }
    `
    const dropDefault = `
      import { create } from "zustand"
      export const store = create((set) => ({ rows: [], clear: () => set({ rows: [] }) }))
      export function switchTenant(mode: string) { switch (mode) { case "a": case "b": store.clear(); break; default: break; } }
    `
    const earlyBreak = `
      import { create } from "zustand"
      export const store = create((set) => ({ rows: [], clear: () => set({ rows: [] }) }))
      export function switchTenant(mode: string) { switch (mode) { case "a": break; case "b": store.clear(); break; default: store.clear(); } }
    `
    expect(stripSmtComments(await buildBoundaryCellSmt(cleanCode))).not.toBe(stripSmtComments(await buildBoundaryCellSmt(dropDefault)))
    expect(stripSmtComments(await buildBoundaryCellSmt(cleanCode))).not.toBe(stripSmtComments(await buildBoundaryCellSmt(earlyBreak)))
    expect((await verifyTenantPurge([{ path: "src/app.ts", code: cleanCode }])).ok).toBe(true)
    const f1 = (await verifyTenantPurge([{ path: "src/app.ts", code: dropDefault }])).findings[0]!
    expect(f1.severity).toBe("error")
    expect(f1.witnessSteps[1]).toContain("matched default")
    const f2 = (await verifyTenantPurge([{ path: "src/app.ts", code: earlyBreak }])).findings[0]!
    expect(f2.severity).toBe("error")
    expect(f2.witnessSteps[1]).toContain('matched case "a"')
  })

  test("try/catch/finally preserves exited state and catches throw-before-clear", async () => {
    if (!hasZ3) return
    const safeFin = await verifyTenantPurge([
      {
        path: "src/app.ts",
        code: `
          import { create } from "zustand"
          export const store = create((set) => ({ v: 1, clear: () => set({ v: 0 }) }))
          export function logout() { try { return } finally { store.clear() } }
        `,
      },
    ])
    const leakyCatch = await verifyTenantPurge([
      {
        path: "src/app.ts",
        code: `
          import { create } from "zustand"
          export const store = create((set) => ({ v: 1, clear: () => set({ v: 0 }) }))
          export function logout() { try { store.clear() } catch (e) { console.error(e) } }
        `,
      },
    ])
    expect(safeFin.ok).toBe(true)
    expect(safeFin.proofLevel).toBe("smt-proved")
    expect(leakyCatch.ok).toBe(false)
    expect(leakyCatch.findings[0]?.witnessSteps[1]).toContain("exception path")
  })

  test("complement === / !== branches share symbolic var and flip on mutation", async () => {
    if (!hasZ3) return
    const clean = `
      import { create } from "zustand"
      export const store = create((set) => ({ v: 1, clear: () => set({ v: 0 }) }))
      export function logout(mode: string) { if (mode === "full") store.clear(); if (mode !== "full") store.clear(); }
    `
    const mutated = clean.replace('mode !== "full"', 'mode === "full"')
    expect(stripSmtComments(await buildBoundaryCellSmt(clean))).not.toBe(stripSmtComments(await buildBoundaryCellSmt(mutated)))
    expect((await verifyTenantPurge([{ path: "src/app.ts", code: clean }])).ok).toBe(true)
    expect((await verifyTenantPurge([{ path: "src/app.ts", code: mutated }])).ok).toBe(false)
  })

  test("rejects static string literal containing tenantId, nested closure reset, and mixed keyed/unkeyed writes", async () => {
    if (!hasZ3) return
    const literalTrap = await verifyTenantPurge([
      {
        path: "src/app.ts",
        code: `
          export function save(val: string) { localStorage.setItem("draft:tenantId", val) }
          export function logout() { localStorage.removeItem("token") }
        `,
      },
    ])
    expect(literalTrap.ok).toBe(false)
    expect(literalTrap.findings.some((f) => f.stateName.includes("draft:tenantId"))).toBe(true)

    const keyed = await verifyTenantPurge([
      {
        path: "src/app.ts",
        code: `
          export function save(tenantId: string, val: string) { localStorage.setItem("draft:" + tenantId, val) }
          export function logout() { localStorage.removeItem("token") }
        `,
      },
    ])
    expect(keyed.ok).toBe(true)

    const mixedMap = await verifyTenantPurge([
      {
        path: "src/app.ts",
        code: `
          const cache = new Map<string, string>()
          export function save(tenantId: string, val: string) { cache.set(tenantId, val); cache.set("global", val) }
          export function logout() { localStorage.removeItem("token") }
        `,
      },
    ])
    expect(mixedMap.ok).toBe(false)

    const nestedClosure = await verifyTenantPurge([
      {
        path: "src/app.ts",
        code: `
          import { create } from "zustand"
          export const store = create((set) => ({ v: 1, clear: () => set({ v: 0 }) }))
          export function logout() { const deferred = () => store.clear(); return deferred }
        `,
      },
    ])
    expect(nestedClosure.ok).toBe(false)
  })

  test("multiple boundary functions: Z3 model names the exact leaky boundary", async () => {
    if (!hasZ3) return
    const rep = await verifyTenantPurge([
      {
        path: "src/app.ts",
        code: `
          import { create } from "zustand"
          export const store = create((set) => ({ v: 1, clear: () => set({ v: 0 }) }))
          export function logout() { store.clear() }
          export function switchTenant() { console.log("forgot clear") }
        `,
      },
    ])
    expect(rep.ok).toBe(false)
    expect(rep.findings[0]?.witnessSteps[1]).toContain("'switchTenant()'")
  })

  test("async callback mutations: signal, epoch !== vs ===, missing return, missing epoch++, and tenant guard", async () => {
    if (!hasZ3) return
    const abortClean = `
      export async function load(url: string, ac: AbortController) {
        const r = await fetch(url, { signal: ac.signal })
        if (ac.signal.aborted) return
        store.setState(await r.json())
      }
    `
    const abortNegated = abortClean.replace("if (ac.signal.aborted) return", "if (!ac.signal.aborted) return")
    const abortNoRet = abortClean.replace("if (ac.signal.aborted) return", 'if (ac.signal.aborted) { console.log("stale") }')
    const abortAfter = `
      export async function load(url: string, ac: AbortController) {
        const r = await fetch(url, { signal: ac.signal })
        store.setState(await r.json())
        if (ac.signal.aborted) return
      }
    `
    expect(stripSmtComments(await buildAsyncSiteSmt(abortClean, "store.setState"))).not.toBe(stripSmtComments(await buildAsyncSiteSmt(abortNegated, "store.setState")))
    expect(stripSmtComments(await buildAsyncSiteSmt(abortClean, "store.setState"))).not.toBe(stripSmtComments(await buildAsyncSiteSmt(abortNoRet, "store.setState")))
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: abortClean }])).ok).toBe(true)
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: abortNegated }])).ok).toBe(false)
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: abortNoRet }])).ok).toBe(false)
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: abortAfter }])).ok).toBe(false)

    const epochClean = `
      let gen = 0
      export function switchTenant() { gen++ }
      export async function load(url: string) {
        const start = gen
        const r = await fetch(url)
        if (start !== gen) return
        store.setState(await r.json())
      }
    `
    const epochFlippedOp = epochClean.replace("start !== gen", "start === gen")
    const epochNoBump = epochClean.replace("gen++", "console.log('forgot bump')")
    expect(stripSmtComments(await buildAsyncSiteSmt(epochClean, "store.setState"))).not.toBe(stripSmtComments(await buildAsyncSiteSmt(epochFlippedOp, "store.setState")))
    expect(stripSmtComments(await buildAsyncSiteSmt(epochClean, "store.setState"))).not.toBe(stripSmtComments(await buildAsyncSiteSmt(epochNoBump, "store.setState")))
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: epochClean }])).ok).toBe(true)
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: epochFlippedOp }])).ok).toBe(false)
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: epochNoBump }])).ok).toBe(false)

    const tenantClean = `
      export async function load(url: string, startTenant: string, currentTenant: string) {
        const r = await fetch(url)
        if (currentTenant !== startTenant) return
        store.setState(await r.json())
      }
    `
    const tenantMut = tenantClean.replace("currentTenant !== startTenant", "currentTenant === startTenant")
    expect(stripSmtComments(await buildAsyncSiteSmt(tenantClean, "store.setState"))).not.toBe(stripSmtComments(await buildAsyncSiteSmt(tenantMut, "store.setState")))
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: tenantClean }])).ok).toBe(true)
    expect((await verifyTenantPurge([{ path: "src/a.ts", code: tenantMut }])).ok).toBe(false)
  })

  test("unsupported loop resets and missing Z3 return inconclusive with no fabricated witness", async () => {
    const loopRes = await verifyTenantPurge([
      {
        path: "src/app.ts",
        code: `
          export function save(val: string) { localStorage.setItem("draft", val) }
          export function logout(keys: string[]) { for (const k of keys) { localStorage.removeItem(k) } }
        `,
      },
    ])
    expect(loopRes.proofLevel).not.toBe("smt-proved")
    expect(loopRes.findings.some((f) => f.severity === "inconclusive" && f.witnessSteps.length === 0)).toBe(true)

    const noZ3 = await verifyTenantPurge(
      [
        {
          path: "src/app.ts",
          code: `
            import { create } from "zustand"
            export const store = create((set) => ({ v: 1, clear: () => set({ v: 0 }) }))
            export function logout() { store.clear() }
          `,
        },
      ],
      { z3Path: "/nonexistent/z3" }
    )
    expect(noZ3.proofLevel).toBe("static-ir-proved")
    expect(noZ3.findings.some((f) => f.severity === "inconclusive" && f.witnessSteps.length === 0)).toBe(true)
  })

  test("ignores Playwright QA page.route/addInitScript scripts (spirit-siege FP)", async () => {
    const withImport = await verifyTenantPurge([
      {
        path: "qa/capture-original.ts",
        code: `
          import { chromium } from "playwright-core"
          export async function run(base: string) {
            const browser = await chromium.launch()
            const page = await browser.newPage()
            await page.route(/_astro\\/Root\\..*\\.js/, async (route) => {
              const response = await route.fetch()
              const body = await response.text()
              await route.fulfill({ response, body })
            })
            await page.addInitScript(({ key }) => localStorage.setItem(key, "1"), { key: "save" })
            await page.goto(base)
          }
        `,
      },
    ])
    expect(withImport.findings).toHaveLength(0)

    const withoutImport = await verifyTenantPurge([
      {
        path: "src/qa-helper.ts",
        code: `
          export async function run(page: any, base: string) {
            await page.route(/_astro\\/Root\\..*\\.js/, async (route: any) => {
              const response = await route.fetch()
              await route.fulfill({ response, body: await response.text() })
            })
            await page.addInitScript(({ key }: any) => localStorage.setItem(key, "1"), { key: "save" })
            await page.goto(base)
          }
        `,
      },
    ])
    expect(withoutImport.findings).toHaveLength(0)
  })
})
