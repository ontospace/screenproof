// Verifies real symbolic CFG, 2-thread interleaving, and set<string> verification across nextjs, http, db, and prisma.
import { parseSource } from "../src/lang/ts/client"
import { beforeAll, describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { buildDbBatchModule, verifyDbObligationsWithBayleaf } from "../src/frameworks/db/compose"
import { extractDbObligationsFromCodeFile } from "../src/frameworks/db/extract"
import { buildHttpBatchModule, verifyHttpObligationsWithBayleaf } from "../src/frameworks/http/compose"
import { extractHttpAstObligations } from "../src/frameworks/http/extract"
import { buildNextjsBatchModule, verifyNextjsObligationsWithBayleaf } from "../src/frameworks/nextjs/compose"
import { extractNextjsObligations } from "../src/frameworks/nextjs/extract"
import { buildPrismaBatchModule, verifyPrismaObligationsWithBayleaf } from "../src/frameworks/prisma/compose"
import { extractPrismaObligationsFromCodeFile } from "../src/frameworks/prisma/extract"
import { parsePrismaSchemaText } from "../src/frameworks/prisma/schema"
import { classifyAuthFnBody, classifyExternalAuthCall } from "../src/verify/auth-guard-analysis"
import { formatBranchCounterexample, lowerBodyToCfg } from "../src/verify/symbolic-cfg"
import { checkDafnyVacuity } from "../src/verify/vacuity-dafny"
import { loadSqlParser } from "../src/lang/sql/parser"

const parse = async (file: string, code: string): Promise<ts.SourceFile> => await parseSource(file, code)

const FORBIDDEN_GROUND_PATTERNS = [
  /IsTxClientCallSafe\s*\(\s*(?:true|false)\s*\)/,
  /NoFindThenCreateRace\s*\(\s*UnguardedFindThenCreate\s*\)/,
  /NoFindThenCreateRace\s*\(\s*AtomicUpsert\s*\)/,
  /EvalDoubleSend\s*\(\s*(?:true|false)\s*\)/,
  /IsTxExitSafe\s*\(\s*(?:true|false)\s*,\s*(?:true|false)\s*\)/,
  /ServerActionAuthDominatesMutation\s*\(\s*StepAction\s*\(/,
  /ControlFlowNotSwallowed\s*\(\s*SwallowsSignal\s*\)/,
]

const RAW_DAFNY_NOISE_RE = /\b(?:DeliverSignal|DafnyDt!|poly!|unauthWrites\s*==|effectsApplied\s*==|leakedOpen\s*=|queryAfterTerminal\s*=)\b/

const expectNoGroundLemmas = (dfy: string): void => {
  for (const re of FORBIDDEN_GROUND_PATTERNS) {
    expect(dfy).not.toMatch(re)
  }
}

const expectCleanEnglishCe = (text: string | undefined): void => {
  expect(text).toBeDefined()
  expect(text!).not.toMatch(RAW_DAFNY_NOISE_RE)
}

beforeAll(loadSqlParser)

describe("symbolic CFG, 2-thread interleaving, and set<string> verification", () => {
  test("Next.js server-action-auth emits real branch CFG and earns smt-proved on safe and buggy multi-branch actions", async () => {
    const code = [
      '"use server"',
      "/** @screenproof-persistence */ declare const db: { billing: { update(value: unknown): Promise<void> } }",
      "/** @screenproof-auth */ declare function requireAuth(): Promise<void>",
      "/** @screenproof-auth */ declare function requireUser(): Promise<void>",
      "/** @screenproof-identity */ declare function auth(): Promise<{ id: string } | null>",
      "export async function buggyBranchAction(isAdmin: boolean, id: string) {",
      "  if (isAdmin) {",
      "    await requireAuth()",
      "    await db.billing.update({ where: { id }, data: { ok: true } })",
      "  } else {",
      "    await db.billing.update({ where: { id }, data: { ok: false } })",
      "  }",
      "}",
      "export async function safeBranchAction(isAdmin: boolean, id: string) {",
      "  if (isAdmin) {",
      "    await requireUser()",
      "    await db.billing.update({ where: { id }, data: { ok: true } })",
      "  } else {",
      "    const session = await auth()",
      "    if (!session) throw new Error('unauth')",
      "    await db.billing.update({ where: { id }, data: { ok: false } })",
      "  }",
      "}",
    ].join("\n")
    const obs = (await extractNextjsObligations(ts, undefined, "app/actions.ts", code)).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(obs.length).toBe(2)
    const dfy = buildNextjsBatchModule("TestNextAuth", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("SourcePersistentWrite")
    expect(dfy).toContain("SourceWritesAuthorized")

    const batch = await verifyNextjsObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.findings.length).toBe(1)
    expect(batch.proved.length).toBe(1)
    expect(batch.findings[0]!.level).toBe("smt-proved")
    expect(batch.proved[0]!.level).toBe("smt-proved")
    expectCleanEnglishCe(batch.findings[0]!.counterexample)
    expect(batch.findings[0]!.counterexample!).toContain("isAdmin")
    expect(batch.findings[0]!.counterexample!).toContain("falsy")
  }, 30_000)

  test("Next.js redirect-swallowed and cache-tenant-isolation compose signal tokens and actual key expressions", async () => {
    const code = [
      'import { redirect, unstable_rethrow } from "next/navigation"',
      'import { unstable_cache } from "next/cache"',
      "export async function swallowedFlow(missing: boolean) {",
      "  try {",
      "    if (missing) { redirect('/login') }",
      "  } catch {",
      "    return { error: 'oops' }",
      "  }",
      "}",
      "export async function safeFlow(missing: boolean) {",
      "  try {",
      "    if (missing) { redirect('/login') }",
      "  } catch (err) {",
      "    unstable_rethrow(err)",
      "    return { error: 'oops' }",
      "  }",
      "}",
      "export const badCache = (tenantId: string) => unstable_cache(async () => db.inv.findMany({ where: { tenantId } }), ['inv'])",
      "export const goodCache = unstable_cache(async (tenantId: string) => db.inv.findMany({ where: { tenantId } }), ['inv'])",
    ].join("\n")
    const obs = await extractNextjsObligations(ts, undefined, "app/flow.ts", code)
    const dfy = buildNextjsBatchModule("TestNextMisc", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("SourceCacheKey")
    expect(dfy).toContain("CacheKeyPreservesTenant")
    expect(dfy).toContain("SourceSignalPreserved")

    const batch = await verifyNextjsObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.findings.filter((f) => f.code === "nextjs/redirect-swallowed").length).toBe(1)
    expect(batch.proved.filter((p) => p.ruleId === "nextjs/redirect-swallowed").length).toBe(1)
    expect(batch.findings.filter((f) => f.code === "nextjs/cache-tenant-isolation").length).toBe(1)
    expect(batch.proved.filter((p) => p.ruleId === "nextjs/cache-tenant-isolation").length).toBe(1)
    for (const f of batch.findings) {
      expect(f.level).toBe("smt-proved")
      expectCleanEnglishCe(f.counterexample)
    }
    for (const p of batch.proved) {
      expect(p.level).toBe("smt-proved")
    }
  }, 30_000)

  test("HTTP double-response and unauthenticated-mutation emit real symbolic CFG methods", async () => {
    const code = [
      'import express from "express"',
      "/** @screenproof-persistence */ declare const db: { items: { create(value: unknown): Promise<void> } }",
      "/** @screenproof-identity */ declare function identity(): Promise<{ id: string } | null>",
      "const app = express()",
      'app.get("/bug", (req, res) => {',
      "  if (!req.query.id) {",
      "    res.status(400).json({ error: 'missing' })",
      "  }",
      "  res.json({ ok: true })",
      "})",
      'app.get("/safe", (req, res) => {',
      "  if (!req.query.id) {",
      "    return res.status(400).json({ error: 'missing' })",
      "  }",
      "  res.json({ ok: true })",
      "})",
      'app.post("/auth-bug", async (req, res) => {',
      "  const person = await identity()",
      "  if (!person) {",
      "    res.status(401).json({ error: 'no' })",
      "  }",
      "  await db.items.create(req.body)",
      "  res.end()",
      "})",
      'app.post("/auth-safe", async (req, res) => {',
      "  const person = await identity()",
      "  if (!person) {",
      "    return res.status(401).json({ error: 'no' })",
      "  }",
      "  await db.items.create(req.body)",
      "  res.end()",
      "})",
    ].join("\n")
    const obs = await extractHttpAstObligations(ts, await parse("routes.ts", code), "routes.ts")
    const dfy = buildHttpBatchModule("TestHttpCfg", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("StepResp(state, SendAndEnd)")
    expect(dfy).toContain("SourceWritesAuthorized")

    const batch = await verifyHttpObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    const doubleBugs = batch.findings.filter((f) => f.code === "http/double-response")
    const authBugs = batch.findings.filter((f) => f.code === "http/unauthenticated-mutation")
    expect(doubleBugs.length).toBe(2)
    expect(authBugs.length).toBe(1)
    expect(doubleBugs.every((f) => f.level === "smt-proved")).toBe(true)
    expect(authBugs[0]!.level).toBe("smt-proved")
    for (const f of doubleBugs) expectCleanEnglishCe(f.counterexample)
    expectCleanEnglishCe(authBugs[0]!.counterexample)
    expect(doubleBugs.some((f) => f.counterexample!.includes("request.query.id"))).toBe(true)
    expect(authBugs[0]!.counterexample!).toContain("identity")
    expect(batch.proved.length).toBeGreaterThanOrEqual(2)
    expect(batch.proved.every((p) => p.level === "smt-proved")).toBe(true)
  }, 30_000)

  test("DB transaction-leak and toctou-double-spend emit real CFG try/catch and 2-thread interleaving", async () => {
    const code = [
      'import type { Pool } from "pg"',
      "export async function leakyTx(pool: Pool) {",
      "  const client = await pool.connect()",
      '  await client.query("BEGIN")',
      "  try {",
      '    await client.query("UPDATE accounts SET balance = balance - 10 WHERE id = 1")',
      '    await client.query("COMMIT")',
      "  } catch (err) {",
      "    throw err",
      "  }",
      "}",
      "export async function safeTx(pool: Pool) {",
      "  const client = await pool.connect()",
      '  await client.query("BEGIN")',
      "  try {",
      '    await client.query("UPDATE accounts SET balance = balance - 10 WHERE id = 1")',
      '    await client.query("COMMIT")',
      "  } catch (err) {",
      '    await client.query("ROLLBACK")',
      "    throw err",
      "  }",
      "}",
    ].join("\n")
    const obs = await extractDbObligationsFromCodeFile(ts, undefined, "tx.ts", code)
    const dfy = buildDbBatchModule("TestDbCfg", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("ensures !bad")
    expect(dfy).toContain("StepPool(pool, BeginTx(0))")
    expect(dfy).toContain("StepPool(pool, RollbackTx(0))")
    expect(dfy).toContain("pool.checkedOut[0].InTx?")

    const batch = await verifyDbObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.findings.filter((f) => f.code === "db/transaction-leak").length).toBe(1)
    expect(batch.proved.filter((p) => p.ruleId === "db/transaction-leak").length).toBe(1)
    expect(batch.findings[0]!.level).toBe("smt-proved")
    expect(batch.proved[0]!.level).toBe("smt-proved")
    expectCleanEnglishCe(batch.findings[0]!.counterexample)
  }, 30_000)

  test("Prisma emits symbolic tx-escape CFG, 2-thread find-then-create race, and tenant predicates and sensitive field sets", async () => {
    const schema = await parsePrismaSchemaText(
      [
        'datasource db {\n provider = "postgresql"\n}',
        "model User {\n id String @id @default(cuid())\n email String @unique\n passwordHash String?\n refreshToken String?\n}",
        "model Invoice {\n id String @id\n organizationId String\n amountCents Int\n}",
      ].join("\n")
    )
    const code = [
      'import type { PrismaClient } from "@prisma/client"',
      "export async function escapeBranch(prisma: PrismaClient, audit: boolean, id: string) {",
      "  await prisma.$transaction(async (tx) => {",
      "    await tx.invoice.update({ where: { id, organizationId: 'o' }, data: { amountCents: 1 } })",
      "    if (audit) { await prisma.user.update({ where: { id }, data: { email: 'a@b.com' } }) }",
      "  })",
      "}",
      "export async function raceCreate(prisma: PrismaClient, email: string) {",
      "  const existing = await prisma.user.findUnique({ where: { email } })",
      "  if (!existing) return prisma.user.create({ data: { email } })",
      "  return existing",
      "}",
      "export async function safeUpsert(prisma: PrismaClient, email: string) {",
      "  return prisma.user.upsert({ where: { email }, create: { email }, update: { email }, select: { id: true, email: true } })",
      "}",
      "export async function partialOmitLeak(prisma: PrismaClient, id: string) {",
      "  return prisma.user.findUnique({ where: { id }, omit: { passwordHash: true } })",
      "}",
      "export async function fullSafeSelect(prisma: PrismaClient, id: string) {",
      "  return prisma.user.findUnique({ where: { id }, select: { id: true, email: true } })",
      "}",
      "export async function unscopedDel(prisma: PrismaClient, id: string) {",
      "  await prisma.invoice.delete({ where: { id } })",
      "}",
    ].join("\n")
    const obs = await extractPrismaObligationsFromCodeFile(ts, undefined, "svc.ts", code, schema)
    const dfy = buildPrismaBatchModule("TestPrismaSym", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("if branch0 {")
    expect(dfy).toContain("WriteThrough(TxWrite(OuterClient,")
    expect(dfy).toContain("safe := safe && AllSourceOpsScoped(operations)")
    expect(dfy).toContain("var row: map<nat, int>")
    expect(dfy).toContain("PrismaWhere(row, FieldEquals(")
    expect(dfy).toContain("ensures !foreignAffected")
    expect(dfy).toContain("foreignAffected := column0 != owner && !filter1.Rejected?")
    expect(dfy).toContain("ExcludesSensitive({0, 1, 2, 3}, {2, 3}, Select(exposed))")

    const batch = await verifyPrismaObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    for (const [code, line, trace] of [
      ["prisma/tx-client-escape", 5, "outer client"],
      ["prisma/find-then-create-race", 10, "create receives P2002"],
      ["prisma/tenant-scope-missing", 23, "organizationId="],
      ["prisma/sensitive-field-leak", 17, "refreshToken"],
      ["prisma/sensitive-field-leak", 9, "passwordHash"],
    ] as const) {
      expect(batch.findings.find((f) => f.code === code && f.location === `svc.ts:${line}`)?.counterexample).toContain(trace)
    }
    expect(batch.proved).toEqual(
      expect.arrayContaining([
        expect.objectContaining({ ruleId: "prisma/find-then-create-race", subject: "prisma.user.upsert" }),
        expect.objectContaining({ ruleId: "prisma/sensitive-field-leak", subject: "prisma.user.findUnique" }),
        expect.objectContaining({ ruleId: "prisma/tenant-scope-missing", subject: "tx.invoice.update" }),
      ])
    )
    for (const f of batch.findings) {
      expect(f.level).toBe("smt-proved")
      expectCleanEnglishCe(f.counterexample)
    }
    for (const p of batch.proved) {
      expect(p.level).toBe("smt-proved")
    }
  }, 30_000)

  test("an unfinished source exploration cannot borrow a sibling proof", async () => {
    const bools = Array.from({ length: 12 }, (_, i) => `c${i}: boolean`).join(", ")
    const ifs = Array.from({ length: 12 }, (_, i) => `  if (c${i}) { await db.item.update({ id: "${i}" }) }`).join("\n")
    const code = `"use server"\n/** @screenproof-auth */ declare function requireAuth(): Promise<void>\n/** @screenproof-persistence */ declare const db: { item: { update(data: unknown): Promise<void> } }\nexport async function manyBranches(${bools}) {\n  await requireAuth()\n${ifs}\n}\nexport async function short() { await requireAuth(); await db.item.update({ id: "short" }) }`
    const obs = (await extractNextjsObligations(ts, undefined, "app/big.ts", code)).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(obs.length).toBe(2)
    expect(obs[0]!.authFlow?.status).toBe("inconclusive")
    expect(obs[0]!.incompleteReason).toContain("budget")
    const batch = await verifyNextjsObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.proved.map((p) => [p.subject, p.level])).toEqual([["short", "smt-proved"]])
    expect(batch.findings).toHaveLength(1)
    expect(batch.findings[0]?.severity).toBe("inconclusive")
  }, 30_000)

  test("formatBranchCounterexample translates Bayleaf v_i__0 bindings into English source-line paths", async () => {
    const code = "function f(a: boolean, b: boolean) { if (a) { if (b) { return 1 } } return 2 }"
    const sf = await parse("f.ts", code)
    const fn = sf.statements[0] as ts.FunctionDeclaration
    const cfg = lowerBodyToCfg(ts, sf, fn.body!, { classifyNode: () => [] })
    const raw = "Counterexample:\n  poly!0 = true\n  v_0__0 = false\n  v_1__0 = true"
    const formatted = formatBranchCounterexample(cfg, raw, "line 17 db.billing.update runs unauthenticated")
    expect(formatted).toContain("a at line 1 is false")
    expect(formatted).toContain("b at line 1 is true")
    expect(formatted).toContain("line 17 db.billing.update runs unauthenticated")
  })

  test("R4 P0-2: rejects non-auth throw, if-next fallthrough, and .protect auto-trust", async () => {
    const debugThrowCode = `function debugThrowMw(req: any, res: any, next: any) { if (req.query.debug) throw new Error("debug disabled"); next(); }`
    const debugThrowSf = await parse("dt.ts", debugThrowCode)
    const debugThrowFn = debugThrowSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, debugThrowSf, debugThrowFn.body!, new Map())).toBe("noop-stub")

    const spoofThrowCode = `function spoofMw(req: any, res: any, next: any) { if (req.query.debug) throw new Error("401"); next(); }`
    const spoofThrowSf = await parse("sp.ts", spoofThrowCode)
    const spoofThrowFn = spoofThrowSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, spoofThrowSf, spoofThrowFn.body!, new Map())).toBe("noop-stub")

    const realThrowCode = `function verifyMw(req: any, res: any, next: any) { if (!req.headers.authorization) throw new Error("401"); next(); }`
    const realThrowSf = await parse("rt.ts", realThrowCode)
    const realThrowFn = realThrowSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, realThrowSf, realThrowFn.body!, new Map())).toBe("verified-guard")

    const ifNextCode = `function passAllMw(req: any, res: any, next: any) { if (req.path) return next(); return res.status(401).end(); }`
    const ifNextSf = await parse("in.ts", ifNextCode)
    const ifNextFn = ifNextSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, ifNextSf, ifNextFn.body!, new Map())).toBe("noop-stub")

    expect(classifyExternalAuthCall("logger.protect", { isGuardedReturn: false })).toBe("unchecked-call")
    expect(classifyExternalAuthCall("logger.protect", { isGuardedReturn: false, authFunctions: new Set(["logger.protect"]) })).toBe("verified-guard")

    const flagsCode = `async function flagsMw(req: any, res: any, next: any) { const flags = await fetchFeatureFlags(); if (!flags) throw new Error("unauthorized"); next(); }`
    const flagsSf = await parse("fl.ts", flagsCode)
    const flagsFn = flagsSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, flagsSf, flagsFn.body!, new Map())).toBe("unknown")

    const principalCode = `async function principalMw(req: any, res: any, next: any) { const who = await loadPrincipal(req); if (!who) return res.status(403).end(); next(); }`
    const principalSf = await parse("pr.ts", principalCode)
    const principalFn = principalSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, principalSf, principalFn.body!, new Map())).toBe("unknown")
    expect(await classifyAuthFnBody(ts, principalSf, principalFn.body!, new Map(), { authFunctions: new Set(["loadPrincipal"]) })).toBe("verified-guard")

    const takeTokenCode = `async function tokMw(req: any, res: any, next: any) { const t = takeToken(); if (!t) throw new Error("unauthorized"); next(); }`
    const takeTokenSf = await parse("tt.ts", takeTokenCode)
    const takeTokenFn = takeTokenSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, takeTokenSf, takeTokenFn.body!, new Map())).toBe("unknown")

    const warnOnlyCode = `function warnMw(req: any, res: any, next: any) { console.warn("check"); next(); }`
    const warnOnlySf = await parse("wo.ts", warnOnlyCode)
    const warnOnlyFn = warnOnlySf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, warnOnlySf, warnOnlyFn.body!, new Map())).toBe("noop-stub")

    const bareUserCode = `function userMw(user: any, res: any, next: any) { if (!user) return res.status(401).end(); next(); }`
    const bareUserSf = await parse("bu.ts", bareUserCode)
    const bareUserFn = bareUserSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, bareUserSf, bareUserFn.body!, new Map())).toBe("noop-stub")

    const flag401Code = `function flag401Mw(req: any, res: any, next: any) { if (someFlag) return res.status(401).end(); next(); }`
    const flag401Sf = await parse("f401.ts", flag401Code)
    const flag401Fn = flag401Sf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, flag401Sf, flag401Fn.body!, new Map())).toBe("noop-stub")

    const session401Code = `async function sessionMw(req: any, res: any, next: any) { const session = await getSession(req); if (!session) return res.status(401).end(); next(); }`
    const session401Sf = await parse("s401.ts", session401Code)
    const session401Fn = session401Sf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, session401Sf, session401Fn.body!, new Map())).toBe("verified-guard")

    const header401Code = `function headerMw(req: any, res: any, next: any) { if (!req.header("authorization")) return res.status(401).end(); next(); }`
    const header401Sf = await parse("h401.ts", header401Code)
    const header401Fn = header401Sf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, header401Sf, header401Fn.body!, new Map())).toBe("verified-guard")

    const customAuthCode = `async function customMw(req: any, res: any, next: any) { const ok = await verifyTenant(req); if (!ok) throw new Error("unauthorized"); next(); }`
    const customAuthSf = await parse("ca.ts", customAuthCode)
    const customAuthFn = customAuthSf.statements[0] as ts.FunctionDeclaration
    expect(await classifyAuthFnBody(ts, customAuthSf, customAuthFn.body!, new Map())).toBe("unknown")
    expect(await classifyAuthFnBody(ts, customAuthSf, customAuthFn.body!, new Map(), { authFunctions: new Set(["verifyTenant"]) })).toBe("verified-guard")
  })

  test("R4 P1-3: lowers loops, ternaries, and logical short-circuit expressions into CFG branches", async () => {
    const code = [
      "function withLoop(db: any, req: any) {",
      "  for (let i = 0; i < 1; i++) {",
      "    if (false) { requireAuth(); }",
      "    db.write();",
      "  }",
      "  const y = req.ok ? requireAuth() : null;",
      "  const z = req.a && requireAuth();",
      "  const w = req.b || requireAuth();",
      "  const q = req.c ?? requireAuth();",
      "  while (req.loop) { requireAuth(); }",
      "  db.write();",
      "}",
    ].join("\n")
    const sf = await parse("loop.ts", code)
    const fn = sf.statements[0] as ts.FunctionDeclaration
    const cfg = lowerBodyToCfg(ts, sf, fn.body!, {
      classifyNode: (t, s, n) => {
        if (!t.isCallExpression(n)) return []
        const name = n.expression.getText(s)
        if (name === "requireAuth") return [{ kind: "event", event: "auth-check", line: 1, label: name }]
        if (name === "db.write") return [{ kind: "event", event: "db-write", line: 1, label: name }]
        return []
      },
    })
    // 2-iteration unrolling duplicates the `for` body (iter2 + inner `if`) and the `while` loop guard: 7 + 2 + 1 = 10.
    expect(cfg.branches.length).toBe(10)
    expect(cfg.stmts.filter((s) => s.kind === "event" && s.event === "auth-check")).toEqual([])
    expect(cfg.stmts[cfg.stmts.length - 1]).toEqual({ kind: "event", event: "db-write", line: 1, label: "db.write" })
  })

  test("R4 P2-2: catches !!true, multiline contradictory requires, and constant arithmetic tautologies", () => {
    expect(checkDafnyVacuity("method M(x: int) ensures !!true {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method M(x: int)\n  requires x > 10\n  && x < 5\n  ensures x == 0\n{}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method M(x: int) ensures 1 + 1 == 2 {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method M(x: int) ensures (1 + 2) * 3 >= 9 {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method M(x: int) requires 2 * 2 == 5 ensures x == 0 {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method M(x: int) returns (y: int)\n  requires x > 0\n  && x < 10\n  ensures y == x + 1\n{ y := x + 1; }").vacuous).toBe(false)
  })
})
