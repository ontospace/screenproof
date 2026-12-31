// lemmascript-exempt(test-harness): Tests Next.js Server AST rules, batched Bayleaf kernel verification, counterexample hygiene, and ServerKernel vacuity/soundness.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import ts from "typescript"
import { extractNextjsObligations, NEXTJS_RULE_IDS } from "../src/frameworks/nextjs/extract"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/nextjs/ServerKernel.dfy")
const TENANT_LEAK_PATH = resolve(REPO_ROOT, "example-bugs/nextjs/UncachedTenantLeak.ts")
const SWALLOWED_REDIRECT_PATH = resolve(REPO_ROOT, "example-bugs/nextjs/SwallowedRedirect.ts")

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

  test("cue returns false quickly on non-Next.js projects and true on Next.js Server files", () => {
    const start = performance.now()
    const noCue = nextjsFrameworkPlugin.cue({
      codeFiles: [{ path: "src/app.ts", code: 'import { useState } from "react"\nexport const x = 1' }],
      tsxFiles: [],
      allProjectPaths: ["src/app.ts"],
    })
    expect(noCue).toBe(false)
    expect(performance.now() - start).toBeLessThan(10)

    expect(
      nextjsFrameworkPlugin.cue({
        codeFiles: [{ path: "app/actions.ts", code: '"use server"\nexport async function save() {}' }],
        tsxFiles: [],
        allProjectPaths: ["app/actions.ts"],
      })
    ).toBe(true)

    expect(
      nextjsFrameworkPlugin.cue({
        codeFiles: [{ path: "app/api/items/route.ts", code: "export async function POST() { return new Response('ok') }" }],
        tsxFiles: [],
        allProjectPaths: ["app/api/items/route.ts"],
      })
    ).toBe(true)
  })

  test("rule 1: server-action-auth catches unauth/late writes and clears authed or read-only actions", () => {
    const bad = [
      '"use server"',
      "export async function deleteAccount(id: string) {",
      "  await db.user.delete({ where: { id } })",
      "}",
      "export async function lateAuthUpdate(id: string, name: string) {",
      "  await prisma.user.update({ where: { id }, data: { name } })",
      "  await auth()",
      "}",
    ].join("\n")
    const badObs = extractNextjsObligations(ts, undefined, "app/actions.ts", bad).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(badObs.filter((o) => !o.safe).length).toBe(2)

    const good = [
      '"use server"',
      "export async function updateProfile(name: string) {",
      "  const session = await getServerSession()",
      "  if (!session) throw new Error('unauthorized')",
      "  await prisma.user.update({ where: { id: session.userId }, data: { name } })",
      "}",
      "export async function listPublicPosts() {",
      "  return db.post.findMany()",
      "}",
    ].join("\n")
    const goodObs = extractNextjsObligations(ts, undefined, "app/actions.ts", good).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("rule 2: cache-tenant-isolation flags unkeyed tenant/session reads and clears keyed/public caches", () => {
    const leakSource = readFileSync(TENANT_LEAK_PATH, "utf8")
    const leakObs = extractNextjsObligations(ts, undefined, "example-bugs/nextjs/UncachedTenantLeak.ts", leakSource)
    expect(leakObs.filter((o) => o.ruleId === "nextjs/cache-tenant-isolation" && !o.safe).length).toBe(1)

    const useCacheLeak = [
      "export async function getMyBilling() {",
      '  "use cache"',
      "  const session = await auth()",
      "  return db.billing.findFirst({ where: { userId: session.userId } })",
      "}",
    ].join("\n")
    const useCacheObs = extractNextjsObligations(ts, undefined, "app/billing.ts", useCacheLeak)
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
    const safeObs = extractNextjsObligations(ts, undefined, "app/safe-cache.ts", safe)
    expect(safeObs.filter((o) => !o.safe)).toEqual([])
    expect(safeObs.filter((o) => o.safe).length).toBe(2)
  })

  test("rule 3: redirect-swallowed catches swallowed control-flow helpers and allows rethrow or outside-try", () => {
    const bugSource = readFileSync(SWALLOWED_REDIRECT_PATH, "utf8")
    const bugObs = extractNextjsObligations(ts, undefined, "example-bugs/nextjs/SwallowedRedirect.ts", bugSource)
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
    const safeObs = extractNextjsObligations(ts, undefined, "app/safe-flow.ts", safe)
    expect(safeObs.filter((o) => !o.safe)).toEqual([])
    expect(safeObs.filter((o) => o.safe).length).toBe(2)
  })

  test("rule 4: route-handler-auth warns on mutating route.ts without in-handler auth and ignores GET/authed", () => {
    const badRoute = [
      "export async function POST(req: Request) {",
      "  const body = await req.json()",
      "  return Response.json(await db.order.create({ data: body }))",
      "}",
      "export async function GET() {",
      "  return Response.json(await db.order.findMany())",
      "}",
    ].join("\n")
    const badObs = extractNextjsObligations(ts, undefined, "app/api/orders/route.ts", badRoute).filter((o) => o.ruleId === "nextjs/route-handler-auth")
    expect(badObs.filter((o) => !o.safe).length).toBe(1)

    const goodRoute = [
      "export const DELETE = async (req: Request) => {",
      "  const session = await requireUser(req)",
      "  return Response.json(await db.order.delete({ where: { id: session.id } }))",
      "}",
    ].join("\n")
    const goodObs = extractNextjsObligations(ts, undefined, "app/api/orders/route.ts", goodRoute).filter((o) => o.ruleId === "nextjs/route-handler-auth")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("plugin verifies all 4 rules in one batched Bayleaf call with legible counterexamples", async () => {
    const leakCode = readFileSync(TENANT_LEAK_PATH, "utf8")
    const redirectCode = readFileSync(SWALLOWED_REDIRECT_PATH, "utf8")
    const actionCode = '"use server"\nexport async function wipe(id: string) { await db.item.delete({ where: { id } }) }\n'
    const routeCode = "export async function PATCH(req: Request) { await prisma.item.update({ where: { id: '1' }, data: await req.json() }); return new Response('ok') }\n"
    const out = await nextjsFrameworkPlugin.verify({
      codeFiles: [
        { path: "example-bugs/nextjs/UncachedTenantLeak.ts", code: leakCode },
        { path: "example-bugs/nextjs/SwallowedRedirect.ts", code: redirectCode },
        { path: "app/actions.ts", code: actionCode },
        { path: "app/api/items/route.ts", code: routeCode },
      ],
      tsxFiles: [],
      allProjectPaths: ["example-bugs/nextjs/UncachedTenantLeak.ts", "example-bugs/nextjs/SwallowedRedirect.ts", "app/actions.ts", "app/api/items/route.ts"],
      timeoutMs: 15_000,
    })

    for (const ruleId of NEXTJS_RULE_IDS) {
      expect(out.coveredRuleIds.has(ruleId)).toBe(true)
      const finding = out.findings.find((f) => f.code === ruleId)
      expect(finding).toBeDefined()
      expect(["smt-proved", "static-ir-proved"]).toContain(finding!.level ?? "")
      expect(finding?.message).not.toMatch(SOLVER_NOISE_RE)
      expect(finding?.counterexample ?? "").not.toMatch(SOLVER_NOISE_RE)
    }
    expect(out.findings.find((f) => f.code === "nextjs/route-handler-auth")?.severity).toBe("warning")
  }, 45_000)

  test("plugin proves clean Next.js Server files safe via Bayleaf with zero findings", async () => {
    const cleanAction = [
      '"use server"',
      'import { unstable_cache } from "next/cache"',
      'import { redirect, unstable_rethrow } from "next/navigation"',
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
    const cleanRoute = "export async function POST() { await requireAuth(); await db.item.create({ data: {} }); return new Response('ok') }\n"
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

    test("nextjs/ServerKernel refutes mutant dropping tenant cache dimension check", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "case TenantScoped(t) => key.hasTenantDimension && key.keyTenantId == t"
      const replacement = "case TenantScoped(t) => true"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "NextjsServerKernel_mutant.dfy",
        ruleId: "screenproof/framework-spec/nextjs/ServerKernel/mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)
  })
})
