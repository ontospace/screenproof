// lemmascript-exempt(test-harness): Tests DB & Workflows AST extraction, batched Bayleaf kernel verification, and TransactionKernel vacuity/soundness.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import ts from "typescript"
import { DB_RULE_IDS, extractDbObligationsFromCodeFile } from "../src/frameworks/db/extract"
import { dbFrameworkPlugin } from "../src/frameworks/db/plugin"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/db/TransactionKernel.dfy")
const DOUBLE_SPEND_PATH = resolve(REPO_ROOT, "example-bugs/db/DoubleSpendCheckout.ts")
const LEAKED_TX_PATH = resolve(REPO_ROOT, "example-bugs/db/LeakedTransaction.ts")

const hasRawSolverNoise = (text: string): boolean => /\bDafnyDt!|\bpoly!/.test(text)

describe("Database & Workflows framework plugin", () => {
  let registeredByTest = false
  beforeAll(() => {
    registeredByTest = getFrameworkPlugin(dbFrameworkPlugin.id) === undefined
    if (registeredByTest) registerFrameworkPlugin(dbFrameworkPlugin)
  })

  afterAll(() => {
    if (registeredByTest) unregisterFrameworkPlugin(dbFrameworkPlugin.id)
  })

  test("TransactionKernel.dfy passes static Dafny vacuity guard", () => {
    const source = readFileSync(KERNEL_PATH, "utf8")
    const vacuity = checkDafnyVacuity(source)
    expect(vacuity.vacuous).toBe(false)
    expect(vacuity.reasons).toEqual([])
    expect(vacuity.assertionCount).toBeGreaterThanOrEqual(15)
  })

  test("cue returns false quickly on non-DB projects and true for pg/prisma/ioredis/stripe", () => {
    const start = performance.now()
    const noCue = dbFrameworkPlugin.cue({
      codeFiles: [{ path: "src/App.tsx", code: 'import { useState } from "react"\nexport const App = () => null' }],
      tsxFiles: [],
      allProjectPaths: ["src/App.tsx"],
    })
    expect(noCue).toBe(false)
    expect(performance.now() - start).toBeLessThan(10)

    for (const pkg of ["drizzle-orm", "@prisma/client", "prisma", "pg", "mysql2", "ioredis", "stripe", "bullmq"]) {
      expect(
        dbFrameworkPlugin.cue({
          codeFiles: [{ path: "src/db.ts", code: `import type { X } from "${pkg}"` }],
          tsxFiles: [],
          allProjectPaths: ["src/db.ts"],
        })
      ).toBe(true)
    }
  })

  test("rule 1: db/transaction-leak flags manual BEGIN without ROLLBACK and query after COMMIT, ignores callback db.transaction", () => {
    const bad = [
      'import type { Pool } from "pg"',
      "async function transfer(pool: Pool) {",
      "  const client = await pool.connect()",
      '  await client.query("BEGIN")',
      "  try {",
      '    await client.query("UPDATE accounts SET balance = balance - 10 WHERE id = 1")',
      '    await client.query("COMMIT")',
      '    await client.query("SELECT * FROM accounts WHERE id = 1")',
      "  } catch (err) {",
      "    console.error(err)",
      "    throw err",
      "  }",
      "}",
    ].join("\n")
    const badObs = extractDbObligationsFromCodeFile(ts, undefined, "bad-tx.ts", bad).filter((o) => o.ruleId === "db/transaction-leak")
    expect(badObs.some((o) => !o.safe && o.queryAfterEnd === false)).toBe(true)
    expect(badObs.some((o) => !o.safe && o.queryAfterEnd === true)).toBe(true)

    const good = [
      'import type { Pool } from "pg"',
      'import { drizzle } from "drizzle-orm/node-postgres"',
      "async function transferSafe(pool: Pool) {",
      "  const client = await pool.connect()",
      '  await client.query("BEGIN")',
      "  try {",
      '    await client.query("UPDATE accounts SET balance = balance - 10 WHERE id = 1")',
      '    await client.query("COMMIT")',
      "  } catch (err) {",
      '    await client.query("ROLLBACK")',
      "    throw err",
      "  } finally {",
      "    client.release()",
      "  }",
      "}",
      "async function transferCallback(pool: Pool) {",
      "  const db = drizzle(pool)",
      "  await db.transaction(async (tx) => {",
      '    await tx.execute("UPDATE accounts SET balance = balance - 10 WHERE id = 1")',
      "  })",
      "}",
    ].join("\n")
    const goodObs = extractDbObligationsFromCodeFile(ts, undefined, "good-tx.ts", good).filter((o) => o.ruleId === "db/transaction-leak")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("rule 2: db/toctou-double-spend flags unguarded check-then-act and allows $transaction / atomic WHERE / FOR UPDATE", () => {
    const bad = [
      'import type { PrismaClient } from "@prisma/client"',
      "async function spend(prisma: PrismaClient, id: string, amount: number) {",
      "  const acc = await prisma.account.findUnique({ where: { id } })",
      "  if (!acc || acc.balance < amount) throw new Error('low')",
      "  await prisma.account.update({ where: { id }, data: { balance: { decrement: amount } } })",
      "}",
    ].join("\n")
    const badObs = extractDbObligationsFromCodeFile(ts, undefined, "bad-spend.ts", bad).filter((o) => o.ruleId === "db/toctou-double-spend")
    expect(badObs.filter((o) => !o.safe).length).toBe(1)

    const goodTx = [
      'import type { PrismaClient } from "@prisma/client"',
      "async function spendTx(prisma: PrismaClient, id: string, amount: number) {",
      "  await prisma.$transaction(async (tx) => {",
      "    const acc = await tx.account.findUnique({ where: { id } })",
      "    if (!acc || acc.balance < amount) throw new Error('low')",
      "    await tx.account.update({ where: { id }, data: { balance: { decrement: amount } } })",
      "  })",
      "}",
    ].join("\n")
    expect(extractDbObligationsFromCodeFile(ts, undefined, "good-tx-spend.ts", goodTx).filter((o) => o.ruleId === "db/toctou-double-spend" && !o.safe)).toEqual([])

    const goodAtomic = [
      'import type { Pool } from "pg"',
      "async function spendAtomic(pool: Pool, id: string, amount: number) {",
      '  const row = await pool.query("SELECT balance FROM wallets WHERE id = $1 FOR UPDATE", [id])',
      "  if (row.rows[0].balance < amount) throw new Error('low')",
      '  await pool.query("UPDATE wallets SET balance = balance - $1 WHERE id = $2 AND balance >= $1", [amount, id])',
      "}",
    ].join("\n")
    const atomicObs = extractDbObligationsFromCodeFile(ts, undefined, "good-atomic.ts", goodAtomic).filter((o) => o.ruleId === "db/toctou-double-spend")
    expect(atomicObs.filter((o) => !o.safe)).toEqual([])
    expect(atomicObs.filter((o) => o.safe).length).toBe(1)
  })

  test("rule 3: db/webhook-non-idempotent flags unguarded mutation and accepts processedEvent / ON CONFLICT", () => {
    const bad = [
      'import type Stripe from "stripe"',
      'import type { PrismaClient } from "@prisma/client"',
      "async function onStripe(stripe: Stripe, prisma: PrismaClient, body: string, sig: string) {",
      '  const event = stripe.webhooks.constructEvent(body, sig, "whsec")',
      "  await prisma.order.create({ data: { externalId: event.id } })",
      "}",
    ].join("\n")
    const badObs = extractDbObligationsFromCodeFile(ts, undefined, "bad-hook.ts", bad).filter((o) => o.ruleId === "db/webhook-non-idempotent")
    expect(badObs.filter((o) => !o.safe).length).toBe(1)

    const good = [
      'import type Stripe from "stripe"',
      'import type { PrismaClient } from "@prisma/client"',
      "async function onStripeSafe(stripe: Stripe, prisma: PrismaClient, body: string, sig: string) {",
      '  const event = stripe.webhooks.constructEvent(body, sig, "whsec")',
      "  const seen = await prisma.processedEvent.findUnique({ where: { id: event.id } })",
      "  if (seen) return",
      "  await prisma.processedEvent.create({ data: { id: event.id } })",
      "  await prisma.order.create({ data: { externalId: event.id } })",
      "}",
      "async function processJob(job: { id: string }, pool: { query: (sql: string, args: unknown[]) => Promise<unknown> }) {",
      '  await pool.query("INSERT INTO processed_jobs (id) VALUES ($1) ON CONFLICT DO NOTHING", [job.id])',
      '  await pool.query("UPDATE orders SET paid = true WHERE id = $1", [job.id])',
      "}",
    ].join("\n")
    const goodObs = extractDbObligationsFromCodeFile(ts, undefined, "good-hook.ts", good).filter((o) => o.ruleId === "db/webhook-non-idempotent")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(2)
  })

  test("rule 4: db/lock-unreleased flags missing finally release and accepts release in finally", () => {
    const bad = [
      'import type { Redis } from "ioredis"',
      "async function work(redis: Redis, fn: () => Promise<void>) {",
      '  const ok = await redis.set("job:lock", "1", "EX", 30, "NX")',
      "  if (!ok) return",
      "  await fn()",
      '  await redis.del("job:lock")',
      "}",
    ].join("\n")
    const badObs = extractDbObligationsFromCodeFile(ts, undefined, "bad-lock.ts", bad).filter((o) => o.ruleId === "db/lock-unreleased")
    expect(badObs.filter((o) => !o.safe).length).toBe(1)

    const good = [
      'import type { Redis } from "ioredis"',
      "async function workSafe(redis: Redis, fn: () => Promise<void>) {",
      "  const lock = await acquireLock('job:lock')",
      "  try {",
      "    await fn()",
      "  } finally {",
      "    await lock.release()",
      "  }",
      "}",
    ].join("\n")
    const goodObs = extractDbObligationsFromCodeFile(ts, undefined, "good-lock.ts", good).filter((o) => o.ruleId === "db/lock-unreleased")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("plugin verifies example-bugs/db/* in one batched Bayleaf call covering all 4 rules with clean counterexamples", async () => {
    const dsCode = readFileSync(DOUBLE_SPEND_PATH, "utf8")
    const ltCode = readFileSync(LEAKED_TX_PATH, "utf8")
    const out = await dbFrameworkPlugin.verify({
      codeFiles: [
        { path: "example-bugs/db/DoubleSpendCheckout.ts", code: dsCode },
        { path: "example-bugs/db/LeakedTransaction.ts", code: ltCode },
      ],
      tsxFiles: [],
      allProjectPaths: ["example-bugs/db/DoubleSpendCheckout.ts", "example-bugs/db/LeakedTransaction.ts"],
      timeoutMs: 15_000,
    })

    for (const ruleId of DB_RULE_IDS) {
      expect(out.coveredRuleIds.has(ruleId)).toBe(true)
      const finding = out.findings.find((f) => f.code === ruleId)
      expect(finding).toBeDefined()
      expect(["smt-proved", "static-ir-proved"]).toContain(finding!.level ?? "")
      expect(hasRawSolverNoise(finding?.message ?? "")).toBe(false)
      expect(hasRawSolverNoise(finding?.counterexample ?? "")).toBe(false)
    }
  }, 45_000)

  test("plugin proves clean DB workflow fixtures safe via Bayleaf", async () => {
    const cleanCode = [
      'import type { Pool } from "pg"',
      'import type Stripe from "stripe"',
      "export async function safeTransfer(pool: Pool, id: string, amount: number) {",
      "  const client = await pool.connect()",
      '  await client.query("BEGIN")',
      "  try {",
      '    const row = await client.query("SELECT balance FROM wallets WHERE id = $1 FOR UPDATE", [id])',
      "    if (row.rows[0].balance < amount) throw new Error('low')",
      '    await client.query("UPDATE wallets SET balance = balance - $1 WHERE id = $2 AND balance >= $1", [amount, id])',
      '    await client.query("COMMIT")',
      "  } catch (err) {",
      '    await client.query("ROLLBACK")',
      "    throw err",
      "  } finally {",
      "    client.release()",
      "  }",
      "}",
      "export async function safeWebhook(stripe: Stripe, pool: Pool, body: string, sig: string) {",
      '  const event = stripe.webhooks.constructEvent(body, sig, "whsec")',
      '  await pool.query("INSERT INTO webhook_events (id) VALUES ($1) ON CONFLICT DO NOTHING", [event.id])',
      '  await pool.query("UPDATE orders SET paid = true WHERE event_id = $1", [event.id])',
      "}",
      "export async function safeLock(fn: () => Promise<void>) {",
      '  const lock = await acquireLock("payouts")',
      "  try {",
      "    await fn()",
      "  } finally {",
      "    await lock.release()",
      "  }",
      "}",
    ].join("\n")

    const out = await dbFrameworkPlugin.verify({
      codeFiles: [{ path: "src/clean-db.ts", code: cleanCode }],
      tsxFiles: [],
      allProjectPaths: ["src/clean-db.ts"],
      timeoutMs: 15_000,
    })

    expect(out.findings).toEqual([])
    expect(out.proved.length).toBeGreaterThanOrEqual(4)
    expect(out.proved.every((p) => p.level === "smt-proved")).toBe(true)
  }, 45_000)

  const nativeBayleaf = findBayleafBinary()
  const describeNative = nativeBayleaf !== undefined ? describe : describe.skip

  describeNative("native Bayleaf TransactionKernel proof and mutation refutation", () => {
    test("db/TransactionKernel verifies with 0 errors in native Bayleaf", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const res = await proveDafnyWithBayleaf(source, {
        fileName: "DbTransactionKernel.dfy",
        ruleId: "screenproof/framework-spec/db/TransactionKernel",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("verified")
      expect(res.backendUsed).toBe("native")
      expect(res.assertionCount).toBeGreaterThan(0)
      expect(res.receipt).toBeDefined()
    }, 45_000)

    test("db/TransactionKernel refutes mutant dropping rollback on throw", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "if s.hasRollbackHandler then\n              TxState(RolledBack, s.leakedOpen, s.queryAfterTerminal, s.hasRollbackHandler)"
      const replacement = "if s.hasRollbackHandler then\n              TxState(InTx, true, s.queryAfterTerminal, s.hasRollbackHandler)"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "DbTransactionKernel_mutant.dfy",
        ruleId: "screenproof/framework-spec/db/TransactionKernel/mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)
  })
})
