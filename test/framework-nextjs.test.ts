// Tests Next.js Server AST rules, batched Bayleaf kernel verification, counterexample hygiene, and ServerKernel vacuity/soundness.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { extractNextjsObligations, NEXTJS_RULE_IDS } from "../src/frameworks/nextjs/extract"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const STORE = "/** @screenproof-persistence */ declare const db: any, prisma: any"
const ID_PROVIDER = "/** @screenproof-identity */ declare function getSession(): Promise<{ userId: string } | null>"
const ASSERT_PROVIDER = "/** @screenproof-auth */ declare function requireUser(request?: unknown): Promise<{ id: string }>"
const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/nextjs/ServerKernel.dfy")
const TENANT_LEAK_PATH = resolve(REPO_ROOT, "examples/nextjs/UncachedTenantLeak.ts")
const SWALLOWED_REDIRECT_PATH = resolve(REPO_ROOT, "examples/nextjs/SwallowedRedirect.ts")

const SOLVER_NOISE_RE = /DafnyDt!|poly!|\bv_\d+__|_module\.|\(define-fun|\$Heap/

describe("Next.js Server framework plugin", () => {
  let registeredByTest = false
  beforeAll(() => {
    registeredByTest = getFrameworkPlugin(nextjsFrameworkPlugin.id) === undefined
    if (registeredByTest) registerFrameworkPlugin(nextjsFrameworkPlugin)
  })

  afterAll(() => {
    if (registeredByTest) unregisterFrameworkPlugin(nextjsFrameworkPlugin.id)
  })

  test("ServerKernel.dfy passes static Dafny vacuity guard", () => {
    const source = readFileSync(KERNEL_PATH, "utf8")
    const vacuity = checkDafnyVacuity(source)
    expect(vacuity.vacuous).toBe(false)
    expect(vacuity.reasons).toEqual([])
    expect(vacuity.assertionCount).toBeGreaterThanOrEqual(15)
  })

  test("cue returns false quickly on non-Next.js projects and true on Next.js Server files", async () => {
    const start = performance.now()
    const noCue = await nextjsFrameworkPlugin.cue({
      codeFiles: [{ path: "src/app.ts", code: 'import { useState } from "react"\nexport const x = 1' }],
      tsxFiles: [],
      allProjectPaths: ["src/app.ts"],
    })
    expect(noCue).toBe(false)
    expect(performance.now() - start).toBeLessThan(10)

    expect(
      await nextjsFrameworkPlugin.cue({
        codeFiles: [{ path: "app/actions.ts", code: '"use server"\nexport async function save() {}' }],
        tsxFiles: [],
        allProjectPaths: ["app/actions.ts"],
      })
    ).toBe(true)

    expect(
      await nextjsFrameworkPlugin.cue({
        codeFiles: [{ path: "app/api/items/route.ts", code: "export async function POST() { return new Response('ok') }" }],
        tsxFiles: [],
        allProjectPaths: ["app/api/items/route.ts"],
      })
    ).toBe(true)
  })

  test("rule 1: server-action-auth catches unauth/late writes and clears authed or read-only actions", async () => {
    const bad = [
      '"use server"',
      STORE,
      "export async function deleteAccount(id: string) {",
      "  await db.user.delete({ where: { id } })",
      "}",
      "export async function lateAuthUpdate(id: string, name: string) {",
      "  await prisma.user.update({ where: { id }, data: { name } })",
      "  await auth()",
      "}",
    ].join("\n")
    const badObs = (await extractNextjsObligations(ts, undefined, "app/actions.ts", bad)).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(badObs.filter((o) => !o.safe).length).toBe(2)

    const good = [
      '"use server"',
      STORE,
      'import { getServerSession } from "next-auth"',
      "export async function updateProfile(name: string) {",
      "  const session = await getServerSession()",
      "  if (!session) throw new Error('unauthorized')",
      "  await prisma.user.update({ where: { id: session.userId }, data: { name } })",
      "}",
      "export async function listPublicPosts() {",
      "  return db.post.findMany()",
      "}",
    ].join("\n")
    const goodObs = (await extractNextjsObligations(ts, undefined, "app/actions.ts", good)).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("regression: no-op auth stub and unchecked auth() are flagged, while unlisted structural guard is proved safe", async () => {
    const noopStub = [
      '"use server"',
      STORE,
      "async function auth() {}",
      "export async function deleteWithStub(id: string) {",
      "  await auth()",
      "  await db.user.delete({ where: { id } })",
      "}",
      "export async function deleteWithCheckedStub(id: string) {",
      "  const s = await auth()",
      "  if (!s) throw new Error('no')",
      "  await db.user.delete({ where: { id } })",
      "}",
    ].join("\n")
    const stubObs = (await extractNextjsObligations(ts, undefined, "app/stub.ts", noopStub)).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(stubObs.length).toBe(1)
    expect(stubObs.every((o) => !o.safe)).toBe(true)

    const unchecked = [
      '"use server"',
      STORE,
      "export async function deleteUnchecked(id: string) {",
      "  await auth()",
      "  await db.user.delete({ where: { id } })",
      "}",
      "export async function deleteUncheckedBound(id: string) {",
      "  const session = await getSession()",
      "  await db.user.delete({ where: { id } })",
      "  return session",
      "}",
    ].join("\n")
    const uncheckedObs = (await extractNextjsObligations(ts, undefined, "app/unchecked.ts", unchecked)).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(uncheckedObs.length).toBe(2)
    expect(uncheckedObs.every((o) => !o.safe)).toBe(true)

    const structural = [
      '"use server"',
      STORE,
      "export async function adminAction(id: string) {",
      "  const who = await loadPrincipal()",
      "  if (who === null || !who.admin) throw new Error('forbidden')",
      "  await db.user.delete({ where: { id } })",
      "}",
      "export async function configuredAction(id: string) {",
      "  await verifyOrgCaller()",
      "  await db.user.delete({ where: { id } })",
      "}",
    ].join("\n")
    const structuralObs = (
      await extractNextjsObligations(ts, undefined, "app/structural.ts", structural, undefined, { authFunctions: ["verifyOrgCaller", "loadPrincipal"] })
    ).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(structuralObs.length).toBe(2)
    expect(structuralObs.every((o) => o.safe)).toBe(true)

    const out = await nextjsFrameworkPlugin.verify({
      codeFiles: [
        { path: "app/stub.ts", code: noopStub },
        { path: "app/unchecked.ts", code: unchecked },
        { path: "app/structural.ts", code: structural },
      ],
      tsxFiles: [],
      allProjectPaths: ["app/stub.ts", "app/unchecked.ts", "app/structural.ts"],
      options: { authFunctions: ["verifyOrgCaller", "loadPrincipal"] },
      timeoutMs: 15_000,
    })
    expect(out.findings.filter((f) => f.code === "nextjs/server-action-auth").length).toBe(3)
    expect(out.proved.filter((p) => p.ruleId === "nextjs/server-action-auth").length).toBe(2)
    expect(out.proved.find((p) => p.ruleId === "nextjs/server-action-auth")?.level).toBe("smt-proved")
  }, 45_000)

  test("regression: ambient declare function guards pass while swallowed/no-exit/wrong/inverted/noop/input-parser guards fail", async () => {
    const safeAmbient = [
      '"use server"',
      STORE,
      "declare function loadPrincipal(): Promise<{ id: string; admin: boolean } | null>",
      "export async function refundSimple(id: string) {",
      "  const who = await loadPrincipal()",
      '  if (!who) throw new Error("forbidden")',
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
      "export async function refundAdmin(id: string) {",
      "  const who = await loadPrincipal()",
      '  if (who === null || !who.admin) throw new Error("forbidden")',
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
      "export async function refundFinally(id: string) {",
      "  try {",
      "    const who = await loadPrincipal()",
      '    if (!who) throw new Error("forbidden")',
      "  } finally {",
      "    console.log('cleanup')",
      "  }",
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
    ].join("\n")
    const badCases = [
      '"use server"',
      STORE,
      ID_PROVIDER,
      "/** @screenproof-non-auth */ declare function parseBody(): Promise<{ id: string } | null>",
      "async function requireUser() { console.log('TODO: enforce') }",
      "export async function noExit(id: string) {",
      "  const session = await getSession()",
      "  if (!session) console.warn('anon')",
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
      "export async function swallowed(id: string) {",
      "  try {",
      "    const session = await getSession()",
      '    if (!session) throw new Error("unauthorized")',
      "  } catch {}",
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
      "export async function wrongGuard(id: string) {",
      "  const session = await getSession()",
      '  if (!id) throw new Error("missing id")',
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
      "export async function noopRequire(id: string) {",
      "  await requireUser()",
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
      "export async function inverted(id: string) {",
      "  const session = await getSession()",
      '  if (session) throw new Error("signed in")',
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
      "export async function inputParserGuard(id: string) {",
      "  const body = await parseBody()",
      '  if (!body) throw new Error("empty")',
      '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
      "}",
    ].join("\n")

    const out = await nextjsFrameworkPlugin.verify({
      codeFiles: [
        { path: "app/safe-ambient.ts", code: safeAmbient },
        { path: "app/bad-cases.ts", code: badCases },
      ],
      tsxFiles: [],
      allProjectPaths: ["app/safe-ambient.ts", "app/bad-cases.ts"],
      options: { authFunctions: ["loadPrincipal"] },
      timeoutMs: 15_000,
    })
    expect(out.proved.filter((p) => p.ruleId === "nextjs/server-action-auth" && p.level === "smt-proved").length).toBe(3)
    expect(out.findings.filter((f) => f.code === "nextjs/server-action-auth" && f.level === "smt-proved").length).toBe(6)
  }, 45_000)

  test("rule 2: cache-tenant-isolation flags unkeyed tenant/session reads and clears keyed/public caches", async () => {
    const leakSource = readFileSync(TENANT_LEAK_PATH, "utf8")
    const leakObs = await extractNextjsObligations(ts, undefined, "examples/nextjs/UncachedTenantLeak.ts", leakSource)
    expect(leakObs.filter((o) => o.ruleId === "nextjs/cache-tenant-isolation" && !o.safe).length).toBe(1)

    const useCacheLeak = [
      "export async function getMyBilling() {",
      '  "use cache"',
      "  const session = await auth()",
      "  return db.billing.findFirst({ where: { userId: session.userId } })",
      "}",
    ].join("\n")
    const useCacheObs = await extractNextjsObligations(ts, undefined, "app/billing.ts", useCacheLeak)
    expect(useCacheObs.filter((o) => o.ruleId === "nextjs/cache-tenant-isolation" && !o.safe).length).toBe(1)

    const safe = [
      'import { unstable_cache } from "next/cache"',
      "export const getTenantInvoices = unstable_cache(",
      "  async (tenantId: string) => db.invoice.findMany({ where: { tenantId } }),",
      '  ["invoices"]',
      ")",
      "export const makeKeyedLoader = (orgId: string) =>",
      '  unstable_cache(async () => db.member.findMany({ where: { orgId } }), ["members", orgId])',
      "export async function getPublicDocs() {",
      '  "use cache"',
      "  return db.doc.findMany()",
      "}",
    ].join("\n")
    const safeObs = await extractNextjsObligations(ts, undefined, "app/safe-cache.ts", safe)
    expect(safeObs.filter((o) => !o.safe)).toEqual([])
    expect(safeObs.filter((o) => o.safe).length).toBe(2)

    const staticKeyLeak = [
      'import { unstable_cache } from "next/cache"',
      "export const getData = unstable_cache(async () => {",
      "  const orgId = await getCurrentOrg()",
      '  return fetch("https://example.com/" + orgId)',
      '}, ["orgId"])',
    ].join("\n")
    const staticObs = (await extractNextjsObligations(ts, undefined, "app/static-key.ts", staticKeyLeak)).filter((o) => o.ruleId === "nextjs/cache-tenant-isolation")
    expect(staticObs.length).toBe(1)
    expect(staticObs[0]?.safe).toBe(false)
  })

  test("rule 3: redirect-swallowed catches swallowed control-flow helpers and allows rethrow or outside-try", async () => {
    const bugSource = readFileSync(SWALLOWED_REDIRECT_PATH, "utf8")
    const bugObs = await extractNextjsObligations(ts, undefined, "examples/nextjs/SwallowedRedirect.ts", bugSource)
    expect(bugObs.filter((o) => o.ruleId === "nextjs/redirect-swallowed" && !o.safe).length).toBe(1)

    const safe = [
      'import { notFound, redirect, unstable_rethrow } from "next/navigation"',
      "export async function safeFlow(ok: boolean) {",
      "  try {",
      "    if (!ok) notFound()",
      "  } catch (err) {",
      "    unstable_rethrow(err)",
      "    return { error: 'failed' }",
      "  }",
      '  redirect("/done")',
      "}",
    ].join("\n")
    const safeObs = await extractNextjsObligations(ts, undefined, "app/safe-flow.ts", safe)
    expect(safeObs.filter((o) => !o.safe)).toEqual([])
    expect(safeObs.filter((o) => o.safe).length).toBe(2)
  })

  test("rule 4: route-handler-auth warns on mutating route.ts without in-handler auth and ignores GET/authed", async () => {
    const badRoute = [
      STORE,
      "export async function POST(req: Request) {",
      "  const body = await req.json()",
      "  return Response.json(await db.order.create({ data: body }))",
      "}",
      "export async function GET() {",
      "  return Response.json(await db.order.findMany())",
      "}",
    ].join("\n")
    const badObs = (await extractNextjsObligations(ts, undefined, "app/api/orders/route.ts", badRoute)).filter((o) => o.ruleId === "nextjs/route-handler-auth")
    expect(badObs.filter((o) => !o.safe).length).toBe(1)

    const goodRoute = [
      STORE,
      ASSERT_PROVIDER,
      "export const DELETE = async (req: Request) => {",
      "  const session = await requireUser(req)",
      "  return Response.json(await db.order.delete({ where: { id: session.id } }))",
      "}",
    ].join("\n")
    const goodObs = (await extractNextjsObligations(ts, undefined, "app/api/orders/route.ts", goodRoute)).filter((o) => o.ruleId === "nextjs/route-handler-auth")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("plugin verifies all 4 rules in one batched Bayleaf call with legible counterexamples", async () => {
    const leakCode = readFileSync(TENANT_LEAK_PATH, "utf8")
    const redirectCode = readFileSync(SWALLOWED_REDIRECT_PATH, "utf8")
    const actionCode = `"use server"\n${STORE}\nexport async function wipe(id: string) { await db.item.delete({ where: { id } }) }\n`
    const routeCode = `${STORE}\nexport async function PATCH(req: Request) { await prisma.item.update({ where: { id: '1' }, data: await req.json() }); return new Response('ok') }\n`
    const out = await nextjsFrameworkPlugin.verify({
      codeFiles: [
        { path: "examples/nextjs/UncachedTenantLeak.ts", code: leakCode },
        { path: "examples/nextjs/SwallowedRedirect.ts", code: redirectCode },
        { path: "app/actions.ts", code: actionCode },
        { path: "app/api/items/route.ts", code: routeCode },
      ],
      tsxFiles: [],
      allProjectPaths: ["examples/nextjs/UncachedTenantLeak.ts", "examples/nextjs/SwallowedRedirect.ts", "app/actions.ts", "app/api/items/route.ts"],
      timeoutMs: 15_000,
    })

    for (const ruleId of NEXTJS_RULE_IDS) {
      expect(out.coveredRuleIds.has(ruleId)).toBe(true)
      const finding = out.findings.find((f) => f.code === ruleId)
      expect(finding).toBeDefined()
      expect(finding!.level).toBe("smt-proved")
      expect(finding?.message).not.toMatch(SOLVER_NOISE_RE)
      expect(finding?.counterexample ?? "").not.toMatch(SOLVER_NOISE_RE)
    }
    expect(out.findings.find((f) => f.code === "nextjs/route-handler-auth")?.severity).toBe("warning")
  }, 45_000)

  test("plugin proves clean Next.js Server files safe via Bayleaf with zero findings", async () => {
    const cleanAction = [
      '"use server"',
      STORE,
      'import { unstable_cache } from "next/cache"',
      'import { redirect, unstable_rethrow } from "next/navigation"',
      'import { getServerSession as auth } from "next-auth"',
      "export async function saveItem(name: string) {",
      "  const session = await auth()",
      "  if (!session) redirect('/login')",
      "  try {",
      "    await db.item.create({ data: { name, userId: session.userId } })",
      "    redirect('/items')",
      "  } catch (err) {",
      "    unstable_rethrow(err)",
      "    return { error: 'save failed' }",
      "  }",
      "}",
      "export const getItems = unstable_cache(async (tenantId: string) => db.item.findMany({ where: { tenantId } }), ['items'])",
    ].join("\n")
    const cleanRoute = `${STORE}\n${ASSERT_PROVIDER}\nexport async function POST() { await requireUser(); await db.item.create({ data: {} }); return new Response('ok') }\n`
    const out = await nextjsFrameworkPlugin.verify({
      codeFiles: [
        { path: "app/actions.ts", code: cleanAction },
        { path: "app/api/items/route.ts", code: cleanRoute },
      ],
      tsxFiles: [],
      allProjectPaths: ["app/actions.ts", "app/api/items/route.ts"],
      timeoutMs: 15_000,
    })

    expect(out.findings).toEqual([])
    expect(out.proved.length).toBeGreaterThanOrEqual(4)
    expect(out.proved.every((p) => p.level === "smt-proved")).toBe(true)
  }, 45_000)

  const nativeBayleaf = findBayleafBinary()
  const describeNative = nativeBayleaf !== undefined ? describe : describe.skip

  describeNative("native Bayleaf ServerKernel proof and mutation refutation", () => {
    test("nextjs/ServerKernel verifies with 0 errors in native Bayleaf", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const res = await proveDafnyWithBayleaf(source, {
        fileName: "NextjsServerKernel.dfy",
        ruleId: "screenproof/framework-spec/nextjs/ServerKernel",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("verified")
      expect(res.backendUsed).toBe("native")
      expect(res.assertionCount).toBeGreaterThan(0)
      expect(res.receipt).toBeDefined()
    }, 45_000)

    test("nextjs/ServerKernel refutes mutant dropping tenant cache key check", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "forall k :: k in store && k.tenantKey.Some? ==> store[k].ownerTenant == k.tenantKey.value"
      const replacement = "true"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "NextjsServerKernel_mutant_cache.dfy",
        ruleId: "screenproof/framework-spec/nextjs/ServerKernel/mutant-cache",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("nextjs/ServerKernel refutes mutant dropping CVE-2025-29927 bypass header guard", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "req.path in matcher.coveredPaths && !req.hasSubrequestBypassHeader"
      const replacement = "req.path in matcher.coveredPaths"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "NextjsServerKernel_mutant_mw.dfy",
        ruleId: "screenproof/framework-spec/nextjs/ServerKernel/mutant-mw",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("nextjs/ServerKernel refutes mutant allowing swallowing TryCatch to deliver signal", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "if rethrows then UnwindStackFrom(sig, frames[1..], depth + 1)\n          else Swallowed(sig, depth)"
      const replacement = "UnwindStackFrom(sig, frames[1..], depth + 1)"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "NextjsServerKernel_mutant_unwind.dfy",
        ruleId: "screenproof/framework-spec/nextjs/ServerKernel/mutant-unwind",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("nextjs/ServerKernel refutes mutant skipping session tenant check on mutation", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "else if sess.tenantId != row.ownerTenant then"
      const replacement = "else if false then"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "NextjsServerKernel_mutant_tenant_write.dfy",
        ruleId: "screenproof/framework-spec/nextjs/ServerKernel/mutant-tenant-write",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)
  })
})
