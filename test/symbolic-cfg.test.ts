// Verifies real symbolic CFG, 2-thread interleaving, and set<string> verification across nextjs, http, db, and prisma.
import { describe, expect, test } from "bun:test"
import ts from "typescript"
import { buildDbBatchModule, verifyDbObligationsWithBayleaf } from "../src/frameworks/db/compose"
import { extractDbObligationsFromCodeFile } from "../src/frameworks/db/extract"
import { buildHttpBatchModule, verifyHttpObligationsWithBayleaf } from "../src/frameworks/http/compose"
import { extractHttpAstObligations } from "../src/frameworks/http/extract"
import { buildNextjsBatchModule, verifyNextjsObligationsWithBayleaf } from "../src/frameworks/nextjs/compose"
import { extractNextjsObligations } from "../src/frameworks/nextjs/extract"
import { buildPrismaBatchModule, verifyPrismaObligationsWithBayleaf } from "../src/frameworks/prisma/compose"
import { extractPrismaObligationsFromCodeFile } from "../src/frameworks/prisma/extract"
import { parsePrismaSchemaText } from "../src/frameworks/prisma/schema"
import { formatBranchCounterexample, lowerBodyToCfg } from "../src/verify/symbolic-cfg"

const parse = (file: string, code: string): ts.SourceFile => ts.createSourceFile(file, code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)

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

describe("symbolic CFG, 2-thread interleaving, and set<string> verification", () => {
  test("Next.js server-action-auth emits real branch CFG and earns smt-proved on safe and buggy multi-branch actions", async () => {
    const code = [
      '"use server"',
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
    const obs = extractNextjsObligations(ts, undefined, "app/actions.ts", code).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(obs.length).toBe(2)
    const dfy = buildNextjsBatchModule("TestNextAuth", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("(b0: bool)")
    expect(dfy).toContain("ensures !mutatedWithoutAuth")

    const batch = await verifyNextjsObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.findings.length).toBe(1)
    expect(batch.proved.length).toBe(1)
    expect(batch.findings[0]!.level).toBe("smt-proved")
    expect(batch.proved[0]!.level).toBe("smt-proved")
    expectCleanEnglishCe(batch.findings[0]!.counterexample)
    expect(batch.findings[0]!.counterexample!).toContain("isAdmin")
    expect(batch.findings[0]!.counterexample!).toContain("false")
  }, 30_000)

  test("Next.js redirect-swallowed and cache-tenant-isolation emit symbolic try/catch and t1 != t2 set checks", async () => {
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
    const obs = extractNextjsObligations(ts, undefined, "app/flow.ts", code)
    const dfy = buildNextjsBatchModule("TestNextMisc", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("t1 != t2")
    expect(dfy).toContain("var bodyTenantRefs: set<string>")
    expect(dfy).toContain("ensures !signalSwallowed")

    const batch = await verifyNextjsObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.findings.filter((f) => f.code === "nextjs/redirect-swallowed").length).toBe(1)
    expect(batch.proved.filter((p) => p.subject === "nextjs/redirect-swallowed").length).toBe(1)
    expect(batch.findings.filter((f) => f.code === "nextjs/cache-tenant-isolation").length).toBe(1)
    expect(batch.proved.filter((p) => p.subject === "nextjs/cache-tenant-isolation").length).toBe(1)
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
      "  if (!req.user) {",
      "    res.status(401).json({ error: 'no' })",
      "  }",
      "  await db.items.create(req.body)",
      "  res.end()",
      "})",
      'app.post("/auth-safe", async (req, res) => {',
      "  if (!req.user) {",
      "    return res.status(401).json({ error: 'no' })",
      "  }",
      "  await db.items.create(req.body)",
      "  res.end()",
      "})",
    ].join("\n")
    const obs = extractHttpAstObligations(ts, parse("routes.ts", code), "routes.ts")
    const dfy = buildHttpBatchModule("TestHttpCfg", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("ensures sentCount <= 1")
    expect(dfy).toContain("ensures !mutatedWithoutAuth")

    const batch = await verifyHttpObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    const doubleBugs = batch.findings.filter((f) => f.code === "http/double-response")
    const authBugs = batch.findings.filter((f) => f.code === "http/unauthenticated-mutation")
    expect(doubleBugs.length).toBe(2)
    expect(authBugs.length).toBe(1)
    expect(doubleBugs.every((f) => f.level === "smt-proved")).toBe(true)
    expect(authBugs[0]!.level).toBe("smt-proved")
    for (const f of doubleBugs) expectCleanEnglishCe(f.counterexample)
    expectCleanEnglishCe(authBugs[0]!.counterexample)
    expect(doubleBugs.some((f) => f.counterexample!.includes("!req.query.id"))).toBe(true)
    expect(authBugs[0]!.counterexample!).toContain("!req.user")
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
    const obs = extractDbObligationsFromCodeFile(ts, undefined, "tx.ts", code)
    const dfy = buildDbBatchModule("TestDbCfg", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("ensures !txOpen")

    const batch = await verifyDbObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.findings.filter((f) => f.code === "db/transaction-leak").length).toBe(1)
    expect(batch.proved.filter((p) => p.subject === "db/transaction-leak").length).toBe(1)
    expect(batch.findings[0]!.level).toBe("smt-proved")
    expect(batch.proved[0]!.level).toBe("smt-proved")
    expectCleanEnglishCe(batch.findings[0]!.counterexample)
  }, 30_000)

  test("Prisma emits symbolic tx-escape CFG, 2-thread find-then-create race, and set<string> tenant/sensitive checks", async () => {
    const schema = parsePrismaSchemaText(
      [
        "model User { id String @id\n email String @unique\n passwordHash String\n refreshToken String }",
        "model Invoice { id String @id\n organizationId String\n amountCents Int }",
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
      "  return prisma.user.upsert({ where: { email }, create: { email }, update: {}, select: { id: true, email: true } })",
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
    const obs = extractPrismaObligationsFromCodeFile(ts, undefined, "svc.ts", code, schema)
    const dfy = buildPrismaBatchModule("TestPrismaSym", obs)
    expectNoGroundLemmas(dfy)
    expect(dfy).toContain("TenantRow")
    expect(dfy).toContain("ExcludesSensitive(")
    expect(dfy).toContain("ensures !escaped")

    const batch = await verifyPrismaObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.findings.some((f) => f.code === "prisma/tx-client-escape")).toBe(true)
    expect(batch.findings.some((f) => f.code === "prisma/find-then-create-race")).toBe(true)
    expect(batch.findings.some((f) => f.code === "prisma/tenant-scope-missing")).toBe(true)
    expect(batch.findings.some((f) => f.code === "prisma/sensitive-field-leak")).toBe(true)
    expect(batch.proved.some((p) => p.subject === "prisma/find-then-create-race")).toBe(true)
    expect(batch.proved.some((p) => p.subject === "prisma/sensitive-field-leak")).toBe(true)
    expect(batch.proved.some((p) => p.subject === "prisma/tenant-scope-missing")).toBe(true)
    for (const f of batch.findings) {
      expect(f.level).toBe("smt-proved")
      expectCleanEnglishCe(f.counterexample)
    }
    for (const p of batch.proved) {
      expect(p.level).toBe("smt-proved")
    }
  }, 30_000)

  test("branch budget overflow (> 10 branches) degrades cleanly to static-ir-proved", async () => {
    const ifs = Array.from({ length: 12 }, (_, i) => `  if (c${i}) { await db.item.update({ where: { id: "${i}" }, data: {} }) }`).join("\n")
    const code = `"use server"\nexport async function manyBranches() {\n  await requireAuth()\n${ifs}\n}\n`
    const obs = extractNextjsObligations(ts, undefined, "app/big.ts", code).filter((o) => o.ruleId === "nextjs/server-action-auth")
    expect(obs.length).toBe(1)
    expect(obs[0]!.cfg?.overBudget).toBe(true)
    const batch = await verifyNextjsObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(batch.proved.length).toBe(1)
    expect(batch.proved[0]!.level).toBe("static-ir-proved")
  }, 30_000)

  test("formatBranchCounterexample translates Bayleaf v_i__0 bindings into English source-line paths", () => {
    const code = "function f(a: boolean, b: boolean) { if (a) { if (b) { return 1 } } return 2 }"
    const sf = parse("f.ts", code)
    const fn = sf.statements[0] as ts.FunctionDeclaration
    const cfg = lowerBodyToCfg(ts, sf, fn.body!, { classifyNode: () => [] })
    const raw = "Counterexample:\n  poly!0 = true\n  v_0__0 = false\n  v_1__0 = true"
    const formatted = formatBranchCounterexample(cfg, raw, "line 17 db.billing.update runs unauthenticated")
    expect(formatted).toContain("a at line 1 is false")
    expect(formatted).toContain("b at line 1 is true")
    expect(formatted).toContain("line 17 db.billing.update runs unauthenticated")
  })
})
