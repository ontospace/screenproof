// Tests three-valued Next.js auth semantics, transitive helper guards, known auth packages, strict inequality guards, and cache key shadowing.
import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { extractNextjsObligations } from "../src/frameworks/nextjs/extract"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"
import { classifyAuthFnBody, hasDominatingAuthGuard } from "../src/verify/auth-guard-analysis"

const STORE = "/** @screenproof-persistence */ declare const db: any"
const verifyFiles = async (files: readonly { readonly path: string; readonly code: string }[], authFunctions?: readonly string[]) =>
  nextjsFrameworkPlugin.verify({
    codeFiles: files,
    tsxFiles: [],
    allProjectPaths: files.map((f) => f.path),
    ...(authFunctions !== undefined ? { options: { authFunctions } } : {}),
    timeoutMs: 15_000,
  })

describe("Next.js three-valued auth semantics and guard soundness", () => {
  test("h1-h7 semantics: unknown guards are inconclusive, non-auth and partial guards are smt-proved errors, strict role guard is smt-proved safe", async () => {
    const files = [
      {
        path: "app/h1.ts",
        code: [
          '"use server"',
          STORE,
          "declare function loadPrincipal(): Promise<{ admin: boolean } | null>",
          "async function mustBeAdmin() {",
          "  const u = await loadPrincipal()",
          '  if (!u || !u.admin) throw new Error("forbidden")',
          "}",
          "export async function refundInvoice(id: string) {",
          "  await mustBeAdmin()",
          '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
          "}",
        ].join("\n"),
      },
      {
        path: "app/h2.ts",
        code: [
          '"use server"',
          STORE,
          "declare function loadPrincipal(): Promise<{ admin: boolean } | null>",
          "async function mustBeAdmin() {",
          "  const u = await loadPrincipal()",
          '  if (!u || !u.admin) console.warn("not admin")',
          "}",
          "export async function refundInvoice(id: string) {",
          "  await mustBeAdmin()",
          '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
          "}",
        ].join("\n"),
      },
      {
        path: "app/h3.ts",
        code: [
          '"use server"',
          STORE,
          "declare function fetchFeatureFlags(): Promise<{ refunds: boolean } | null>",
          "declare function auditLog(msg: string): void",
          "export async function refundInvoice(id: string) {",
          '  auditLog("start")',
          "  const flags = await fetchFeatureFlags()",
          '  if (!flags) throw new Error("flags unavailable")',
          '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
          "}",
        ].join("\n"),
      },
      {
        path: "app/h4.ts",
        code: [
          '"use server"',
          STORE,
          "declare function takeToken(bucket: string): Promise<boolean>",
          "export async function refundInvoice(id: string) {",
          '  const ok = await takeToken("refunds")',
          '  if (!ok) throw new Error("slow down")',
          '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
          "}",
        ].join("\n"),
      },
      {
        path: "app/h5.ts",
        code: [
          '"use server"',
          STORE,
          "/** @screenproof-identity */ declare function getSession(): Promise<{ userId: string } | null>",
          "export async function refundInvoice(id: string) {",
          '  if (id.startsWith("inv_")) {',
          "    const session = await getSession()",
          '    if (!session) throw new Error("unauthorized")',
          "  }",
          '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
          "}",
        ].join("\n"),
      },
      {
        path: "app/h6.ts",
        code: [
          '"use server"',
          STORE,
          "/** @screenproof-identity */ declare function getSession(): Promise<{ user?: { role: string } } | null>",
          "export async function refundInvoice(id: string) {",
          "  const session = await getSession()",
          '  if (session?.user?.role !== "admin") return',
          '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
          "}",
        ].join("\n"),
      },
      {
        path: "app/h7.ts",
        code: [
          '"use server"',
          STORE,
          "export async function refundInvoice(id: string) {",
          "  const invoice = await db.invoice.findUnique({ where: { id } })",
          '  if (!invoice) throw new Error("not found")',
          '  await db.invoice.update({ where: { id }, data: { status: "refunded" } })',
          "}",
        ].join("\n"),
      },
    ]

    const out = await verifyFiles(files)
    const findingFor = (p: string) => out.findings.find((f) => f.location.startsWith(`${p}:`))

    for (const [path, expectedSource] of [
      ["app/h1.ts", "loadPrincipal"],
      ["app/h3.ts", "fetchFeatureFlags"],
      ["app/h4.ts", "takeToken"],
    ] as const) {
      const f = findingFor(path)
      expect(f?.severity).toBe("inconclusive")
      expect(f?.level).toBeUndefined()
      expect(f?.message).toContain(expectedSource)
      expect(f?.message).toContain("authFunctions")
    }
    expect(findingFor("app/h3.ts")?.message).not.toContain("auditLog")

    for (const path of ["app/h2.ts", "app/h5.ts", "app/h7.ts"]) {
      const f = findingFor(path)
      expect(f?.severity).toBe("error")
      expect(f?.level).toBe("smt-proved")
    }
    expect(findingFor("app/h5.ts")?.counterexample).toContain("does not start with")
    expect(findingFor("app/h6.ts")).toBeUndefined()
    expect(out.proved.filter((p) => p.ruleId === "nextjs/server-action-auth" && p.level === "smt-proved").length).toBe(1)

    const configured = await verifyFiles([files[0]!], ["loadPrincipal"])
    expect(configured.findings).toEqual([])
    expect(configured.proved.filter((p) => p.ruleId === "nextjs/server-action-auth" && p.level === "smt-proved").length).toBe(1)
  }, 45_000)

  test("transitive local helpers propagate known and unknown auth across 3+ hops and reject returning/swallowing/conditional helpers", async () => {
    const knownChain = [
      '"use server"',
      STORE,
      "/** @screenproof-identity */ declare function getSession(): Promise<{ admin: boolean } | null>",
      'async function hop3() { const s = await getSession(); if (!s || !s.admin) throw new Error("no") }',
      "async function hop2() { await hop3() }",
      "async function hop1() { await hop2() }",
      'export async function act(id: string) { await hop1(); await db.invoice.update({ where: { id }, data: { status: "ok" } }) }',
    ].join("\n")
    const unknownChain = knownChain.replace("/** @screenproof-identity */ ", "").replaceAll("getSession", "loadCustomPrincipal")
    const badHelpers = [
      '"use server"',
      STORE,
      "/** @screenproof-identity */ declare function getSession(): Promise<{ admin: boolean } | null>",
      "async function returnsInsteadOfThrows() { const s = await getSession(); if (!s) return }",
      'async function swallows() { try { const s = await getSession(); if (!s) throw new Error("no") } catch {} }',
      'async function conditional(flag: boolean) { if (flag) { const s = await getSession(); if (!s) throw new Error("no") } }',
      "export async function a(id: string) { await returnsInsteadOfThrows(); await db.invoice.update({ where: { id }, data: { ok: 1 } }) }",
      "export async function b(id: string) { await swallows(); await db.invoice.update({ where: { id }, data: { ok: 1 } }) }",
      "export async function c(id: string, requested: boolean) { await conditional(requested); await db.invoice.update({ where: { id }, data: { ok: 1 } }) }",
    ].join("\n")

    const out = await verifyFiles([
      { path: "app/known-chain.ts", code: knownChain },
      { path: "app/unknown-chain.ts", code: unknownChain },
      { path: "app/bad-helpers.ts", code: badHelpers },
    ])
    expect(out.findings.filter((f) => f.location.startsWith("app/known-chain.ts:"))).toEqual([])
    expect(out.proved.filter((p) => p.ruleId === "nextjs/server-action-auth" && p.level === "smt-proved").length).toBe(1)

    const unk = out.findings.find((f) => f.location.startsWith("app/unknown-chain.ts:"))
    expect(unk?.severity).toBe("inconclusive")
    expect(unk?.level).toBeUndefined()
    expect(unk?.message).toContain("loadCustomPrincipal")

    const bad = out.findings.filter((f) => f.location.startsWith("app/bad-helpers.ts:"))
    expect(bad.length).toBe(3)
    expect(bad.every((f) => f.severity === "error" && f.level === "smt-proved")).toBe(true)
  }, 45_000)

  test("known auth package imports are recognized as known auth sources without authFunctions config", async () => {
    const cases = [
      ["next-auth", "getServerSession", "loadIdentity", "safe"],
      ["@clerk/nextjs/server", "currentUser", "loadIdentity", "safe"],
      ["next-auth", "unrelatedFactory", "other", "inconclusive"],
      ["@supabase/ssr", "createServerClient", "clientFactory", "inconclusive"],
    ] as const
    for (const [pkg, actualExport, alias, verdict] of cases) {
      const code = [
        '"use server"',
        STORE,
        `import { ${actualExport} as ${alias} } from "${pkg}"`,
        `export async function act() { const who = await ${alias}(); if (!who) return; await db.invoice.update({}) }`,
      ].join("\n")
      const obs = (await extractNextjsObligations(ts, undefined, "app/pkg.ts", code)).filter((o) => o.ruleId === "nextjs/server-action-auth")
      expect(obs.length).toBe(1)
      expect(obs[0]?.authVerdict).toBe(verdict)
    }
  })

  test("strict inequality guard edge cases handle !=, reversed operands, typed boolean === false, loose != null, and reject unsafe === guest / !== null / nullable === false / optional === false; equivalent absence guards succeed", async () => {
    const code = [
      '"use server"',
      STORE,
      "/** @screenproof-identity */ declare function getSession(): Promise<{ user?: { role: string; active: boolean } } | null>",
      "/** @screenproof-identity */ declare function verifyToken(): Promise<boolean>",
      'export async function safeNeqLoose(id: string) { const s = await getSession(); if (s?.user?.role != "admin") return; await db.x.update({ where: { id }, data: {} }) }',
      'export async function safeReversed(id: string) { const s = await getSession(); if ("admin" !== s?.user?.role) return; await db.x.update({ where: { id }, data: {} }) }',
      "export async function safeOptBoolNeq(id: string) { const s = await getSession(); if (s?.user?.active !== true) return; await db.x.update({ where: { id }, data: {} }) }",
      "export async function safeBoolFalse(id: string) { const ok = await verifyToken(); if (ok === false) return; await db.x.update({ where: { id }, data: {} }) }",
      "export async function safePosLooseNotNull(id: string) { const s = await getSession(); if (s?.user?.role != null) { await db.x.update({ where: { id }, data: {} }) } }",
      'export async function badGuestReturn(id: string) { const s = await getSession(); if (s?.user?.role === "guest") return; await db.x.update({ where: { id }, data: {} }) }',
      "export async function safeNotNullReturn(id: string) { const s = await getSession(); if (s?.user?.role !== null) return; await db.x.update({ where: { id }, data: {} }) }",
      "export async function badOptFalseReturn(id: string) { const s = await getSession(); if (s?.user?.active === false) return; await db.x.update({ where: { id }, data: {} }) }",
      "export async function badNullableFalse(id: string) { const ok = await getSession(); if (ok === false) return; await db.x.update({ where: { id }, data: {} }) }",
      "export async function badPosStrictNotNull(id: string) { const s = await getSession(); if (s?.user?.role !== null) { await db.x.update({ where: { id }, data: {} }) } }",
    ].join("\n")

    const out = await verifyFiles([{ path: "app/guards.ts", code }])
    expect(out.proved.filter((p) => p.ruleId === "nextjs/server-action-auth" && p.level === "smt-proved").length).toBe(6)
    const bad = out.findings.filter((f) => f.code === "nextjs/server-action-auth")
    expect(bad.length).toBe(4)
    expect(bad.every((f) => f.severity === "error" && f.level === "smt-proved")).toBe(true)
  }, 45_000)

  test("ts-dataflow handles un-awaited Promise, reassignment, alias mutation, Promise.all concurrency, write-before-auth, nested if, dead && false, and unmodeled fail-closed", async () => {
    const code = [
      '"use server"',
      STORE,
      "/** @screenproof-identity */ declare function getSession(): Promise<{ role: string } | null>",
      "/** @screenproof-auth */ declare function requireAuth(): Promise<void>",
      "declare function readOther(): Promise<string>",
      "declare const tasks: Promise<unknown>[]",
      "export async function unawaitedPromise(id: string) {",
      "  const s = getSession()",
      '  if (!s) throw new Error("unauthorized")',
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function reassignedNull(id: string) {",
      "  let s = await getSession()",
      "  s = null",
      '  if (!s) throw new Error("unauthorized")',
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function condReassignNull(id: string, flag: boolean) {",
      "  let s = await getSession()",
      "  if (flag) { s = null }",
      '  if (!s) throw new Error("unauthorized")',
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function mutatedProp(id: string) {",
      "  const s = await getSession()",
      '  if (s) { s.role = "admin" }',
      '  if (s?.role !== "admin") throw new Error("forbidden")',
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function mutatedAlias(id: string) {",
      "  const s = await getSession()",
      "  const alias = s",
      '  if (alias) { alias.role = "admin" }',
      '  if (s?.role !== "admin") throw new Error("forbidden")',
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function concurrentPromiseAll(id: string) {",
      "  await Promise.all([requireAuth(), db.x.update({ where: { id }, data: { ok: 1 } })])",
      "}",
      "export async function unawaitedPromiseAll(id: string) {",
      "  Promise.all([requireAuth(), readOther()])",
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function promiseRaceAuth(id: string) {",
      "  await Promise.race([requireAuth(), readOther()])",
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function afterAwaitedPromiseAll(id: string) {",
      "  await Promise.all([requireAuth(), readOther()])",
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function writeStartedBeforeAuth(id: string) {",
      "  const pending = db.x.update({ where: { id }, data: { ok: 1 } })",
      "  await requireAuth()",
      "  await pending",
      "}",
      "export async function nestedIfPartial(id: string, a: boolean, b: boolean) {",
      "  if (a) {",
      "    if (b) { await requireAuth() }",
      "    await db.x.update({ where: { id }, data: { ok: 1 } })",
      "  }",
      "}",
      "export async function nestedIfAllGuarded(id: string, a: boolean, b: boolean) {",
      "  if (a) {",
      "    if (b) { await requireAuth() } else { const s = await getSession(); if (!s) return }",
      "    await db.x.update({ where: { id }, data: { ok: 1 } })",
      "  }",
      "}",
      "export async function deadWriteBranch(id: string, flag: boolean) {",
      "  if (flag && false) {",
      "    await db.x.update({ where: { id }, data: { ok: 1 } })",
      "  }",
      "}",
      "export async function deadGuardBranch(id: string) {",
      "  const s = await getSession()",
      '  if (!s && false) throw new Error("unauthorized")',
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function unmodeledEval(id: string) {",
      "  await requireAuth()",
      '  eval("void 0")',
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function unmodeledAssign(id: string) {",
      "  const s = await getSession()",
      '  Object.assign(s ?? {}, { role: "admin" })',
      '  if (!s) throw new Error("unauthorized")',
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
      "export async function unmodeledDynamicAll(id: string) {",
      "  await Promise.all(tasks)",
      "  await db.x.update({ where: { id }, data: { ok: 1 } })",
      "}",
    ].join("\n")

    const obs = (await extractNextjsObligations(ts, undefined, "app/df.ts", code)).filter((o) => o.ruleId === "nextjs/server-action-auth")
    const byName = new Map(obs.map((o) => [o.subject, o]))

    // Note: reassignedNull kills the fallthrough after `if (!s) throw` when `s = null` is unconditionally thrown?
    // Verify exact verdict for each case:
    expect(byName.get("unawaitedPromise")?.authVerdict).toBe("error")
    expect(byName.get("condReassignNull")?.authVerdict).toBe("safe")
    expect(byName.get("mutatedProp")?.authVerdict).toBe("inconclusive")
    expect(byName.get("mutatedAlias")?.authVerdict).toBe("inconclusive")
    expect(byName.get("concurrentPromiseAll")?.authVerdict).toBe("error")
    expect(byName.get("unawaitedPromiseAll")?.authVerdict).toBe("error")
    expect(byName.get("promiseRaceAuth")?.authVerdict).toBe("error")
    expect(byName.get("writeStartedBeforeAuth")?.authVerdict).toBe("error")
    expect(byName.get("nestedIfPartial")?.authVerdict).toBe("error")
    expect(byName.get("deadGuardBranch")?.authVerdict).toBe("error")
    expect(byName.get("reassignedNull")).toBeUndefined()

    expect(byName.get("afterAwaitedPromiseAll")?.authVerdict).toBe("safe")
    expect(byName.get("nestedIfAllGuarded")?.authVerdict).toBe("safe")
    expect(byName.get("deadWriteBranch")).toBeUndefined()

    for (const name of ["unmodeledEval", "unmodeledAssign", "unmodeledDynamicAll"] as const) {
      expect(byName.get(name)?.authVerdict).toBe("inconclusive")
      expect(byName.get(name)?.safe).toBe(false)
    }

    const verified = await verifyFiles([{ path: "app/df.ts", code }])
    for (const name of ["unmodeledEval", "unmodeledAssign", "unmodeledDynamicAll"] as const) {
      const ob = byName.get(name)!
      const f = verified.findings.find((x) => x.location === `app/df.ts:${ob.line}`)
      expect(f?.severity).toBe("inconclusive")
      expect(f?.level).toBeUndefined()
    }
    expect(verified.proved.filter((p) => p.ruleId === "nextjs/server-action-auth").length).toBe(3)
  }, 45_000)

  test("auth-guard-analysis shares ts-dataflow semantics (un-awaited Promise, Promise.all, unmodeled -> unknown)", async () => {
    const parseFn = async (code: string): Promise<{ sf: ts.SourceFile; fn: ts.FunctionDeclaration }> => {
      const sf = await parseSource("m.ts", code)
      const fn = sf.statements.find((s): s is ts.FunctionDeclaration => ts.isFunctionDeclaration(s) && s.body !== undefined)!
      return { sf, fn }
    }
    const isWrite = (n: ts.Node): boolean => ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "write"

    const unawaited = await parseFn(
      `/** @screenproof-identity */ declare function getSession(): Promise<{ id: string } | null>\nasync function mw(req: any, res: any, next: any) { const s = getSession(); if (!s) return res.status(401).end(); next() }`
    )
    expect(await classifyAuthFnBody(ts, unawaited.sf, unawaited.fn.body!, new Map())).toBe("noop-stub")

    const unmod = await parseFn(
      `/** @screenproof-identity */ declare function getSession(): Promise<{ id: string } | null>\nasync function mw(req: any, res: any, next: any) { const s = await getSession(); if (!s) return res.status(401).end(); eval("1"); next() }`
    )
    expect(await classifyAuthFnBody(ts, unmod.sf, unmod.fn.body!, new Map())).toBe("unknown")

    const conc = await parseFn(
      `/** @screenproof-identity */ declare function getSession(): Promise<{ id: string } | null>\nasync function h(db: any) { await Promise.all([getSession(), db.write()]) }`
    )
    expect(await hasDominatingAuthGuard(ts, conc.sf, conc.fn.body!, new Map(), isWrite)).toBe(false)

    const evalGuard = await parseFn(
      `/** @screenproof-identity */ declare function getSession(): Promise<{ id: string } | null>\nasync function h(db: any) { const s = await getSession(); if (!s) throw new Error("no"); eval("1"); await db.write() }`
    )
    expect(await hasDominatingAuthGuard(ts, evalGuard.sf, evalGuard.fn.body!, new Map(), isWrite)).toBe(false)

    const ok = await parseFn(
      `/** @screenproof-identity */ declare function getSession(): Promise<{ id: string } | null>\nasync function h(db: any) { const s = await getSession(); if (!s) throw new Error("no"); await db.write() }`
    )
    expect(await hasDominatingAuthGuard(ts, ok.sf, ok.fn.body!, new Map(), isWrite)).toBe(true)
  })

  test("unstable_cache rejects shadowed tenant identifier matching an outer keyPart variable (P1-2)", async () => {
    const shadowed = [
      'import { unstable_cache } from "next/cache"',
      'const orgId = "global-default"',
      "/** @screenproof-tenant */ declare function getCurrentOrg(): Promise<string>",
      "export const getData = unstable_cache(async () => {",
      "  const orgId = await getCurrentOrg()",
      '  return fetch("https://example.com/" + orgId)',
      "}, [orgId])",
    ].join("\n")
    const notShadowed = [
      'import { unstable_cache } from "next/cache"',
      "export const makeLoader = (orgId: string) =>",
      '  unstable_cache(async () => db.member.findMany({ where: { orgId } }), ["members", orgId])',
    ].join("\n")
    const out = await verifyFiles([
      { path: "app/shadow.ts", code: shadowed },
      { path: "app/clean.ts", code: notShadowed },
    ])
    expect(out.findings.length).toBe(1)
    expect(out.findings[0]?.code).toBe("nextjs/cache-tenant-isolation")
    expect(out.findings[0]?.location.startsWith("app/shadow.ts:")).toBe(true)
    expect(out.findings[0]?.level).toBe("smt-proved")
    expect(out.proved.filter((p) => p.ruleId === "nextjs/cache-tenant-isolation" && p.level === "smt-proved").length).toBe(1)
  }, 45_000)

  test("wrapped action builders and HOF route wrappers verify actual guard bodies without trusting names (P1-9)", async () => {
    const safeAction = [
      '"use server"',
      'import { createSafeActionClient } from "next-safe-action"',
      "/** @screenproof-identity */ declare function getSession(): Promise<{ userId: string } | null>",
      STORE,
      "const safeClient = createSafeActionClient().use(async ({ next }) => {",
      "  const session = await getSession()",
      '  if (!session) throw new Error("unauthorized")',
      "  return next({ ctx: { userId: session.userId } })",
      "})",
      "export const updateItem = safeClient.inputSchema({}).action(async ({ parsedInput }) => {",
      "  await db.item.update(parsedInput)",
      "})",
    ].join("\n")

    const fakeAuthAction = [
      '"use server"',
      'import { createSafeActionClient } from "next-safe-action"',
      STORE,
      "const authActionClient = createSafeActionClient().use(async ({ next }) => {",
      "  return await next({ ctx: {} })",
      "})",
      "export const deleteItem = authActionClient.inputSchema({}).action(async ({ parsedInput }) => {",
      "  await db.item.update(parsedInput)",
      "})",
    ].join("\n")

    const safeRoute = [
      "/** @screenproof-identity */ declare function getSession(): Promise<{ userId: string } | null>",
      STORE,
      "const guard = (fn: (req: Request) => Promise<Response>) => async (req: Request) => {",
      "  const session = await getSession()",
      '  if (!session) return new Response("no", { status: 401 })',
      "  return await fn(req)",
      "}",
      "export const POST = guard(async (req: Request) => {",
      "  await db.item.update(req)",
      '  return new Response("ok")',
      "})",
    ].join("\n")

    const fakeAuthRoute = [
      STORE,
      "const withWorkspace = (fn: (req: Request) => Promise<Response>) => async (req: Request) => {",
      "  return await fn(req)",
      "}",
      "export const POST = withWorkspace(async (req: Request) => {",
      "  await db.item.update(req)",
      '  return new Response("ok")',
      "})",
    ].join("\n")

    const externalWrapperRoute = [
      'import { withOpaqueAuth } from "external-auth-pkg"',
      STORE,
      "export const POST = withOpaqueAuth(async (req: Request) => {",
      "  await db.item.update(req)",
      '  return new Response("ok")',
      "})",
    ].join("\n")

    const out = await verifyFiles([
      { path: "app/safe-action.ts", code: safeAction },
      { path: "app/fake-action.ts", code: fakeAuthAction },
      { path: "app/api/safe/route.ts", code: safeRoute },
      { path: "app/api/fake/route.ts", code: fakeAuthRoute },
      { path: "app/api/ext/route.ts", code: externalWrapperRoute },
    ])
    expect(out.proved.some((p) => p.ruleId === "nextjs/server-action-auth" && p.subject === "updateItem" && p.level === "smt-proved")).toBe(true)
    expect(out.proved.some((p) => p.ruleId === "nextjs/route-handler-auth" && p.subject === "POST" && p.file === "app/api/safe/route.ts" && p.level === "smt-proved")).toBe(true)
    expect(
      out.findings.some((f) => f.code === "nextjs/server-action-auth" && f.severity === "error" && f.level === "smt-proved" && f.location.startsWith("app/fake-action.ts:"))
    ).toBe(true)
    expect(
      out.findings.some((f) => f.code === "nextjs/route-handler-auth" && f.severity === "warning" && f.level === "smt-proved" && f.location.startsWith("app/api/fake/route.ts:"))
    ).toBe(true)
    expect(out.findings.some((f) => f.code === "nextjs/route-handler-auth" && f.severity === "inconclusive" && f.location.startsWith("app/api/ext/route.ts:"))).toBe(true)
  }, 60_000)
})
