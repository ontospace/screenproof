// Tests DB & Workflows AST extraction, batched Bayleaf kernel verification, and TransactionKernel vacuity/soundness.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { buildDbBatchModule, buildToctouSmt2, verifyDbObligationsWithBayleaf } from "../src/frameworks/db/compose"
import { DB_RULE_IDS, extractDbObligationsFromCodeFile, type ToctouFacts } from "../src/frameworks/db/extract"
import { runZ3Smt2 } from "../src/verify/smt"
import { dbFrameworkPlugin } from "../src/frameworks/db/plugin"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"
import { loadSqlParser } from "../src/lang/sql/parser"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/db/TransactionKernel.dfy")
const DOUBLE_SPEND_PATH = resolve(REPO_ROOT, "examples/db/DoubleSpendCheckout.ts")
const LEAKED_TX_PATH = resolve(REPO_ROOT, "examples/db/LeakedTransaction.ts")

const hasRawSolverNoise = (text: string): boolean => /\bDafnyDt!|\bpoly!/.test(text)

beforeAll(loadSqlParser)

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

  test("cue returns false quickly on non-DB projects and true for pg/prisma/ioredis/stripe", async () => {
    const start = performance.now()
    const noCue = await dbFrameworkPlugin.cue({
      codeFiles: [{ path: "src/App.tsx", code: 'import { useState } from "react"\nexport const App = () => null' }],
      tsxFiles: [],
      allProjectPaths: ["src/App.tsx"],
    })
    expect(noCue).toBe(false)
    expect(performance.now() - start).toBeLessThan(10)

    for (const pkg of ["drizzle-orm", "@prisma/client", "prisma", "pg", "mysql2", "ioredis", "stripe", "bullmq"]) {
      expect(
        await dbFrameworkPlugin.cue({
          codeFiles: [{ path: "src/db.ts", code: `import type { X } from "${pkg}"` }],
          tsxFiles: [],
          allProjectPaths: ["src/db.ts"],
        })
      ).toBe(true)
    }
  })

  test("rule 1: db/transaction-leak distinguishes an open transaction from using a released client, ignores callback db.transaction", async () => {
    const bad = [
      'import type { Pool } from "pg"',
      "async function transfer(pool: Pool) {",
      '  const client = await pool.connect(); await client.query("BEGIN")',
      '  try { await client.query("UPDATE accounts SET balance = balance - 10 WHERE id = 1"); await client.query("COMMIT"); const alias = client; client.release(); await alias.query("SELECT * FROM accounts WHERE id = 1") }',
      "  catch (err) { console.error(err); throw err }",
      "}",
    ].join("\n")
    const badObs = (await extractDbObligationsFromCodeFile(ts, undefined, "bad-tx.ts", bad)).filter((o) => o.ruleId === "db/transaction-leak")
    const failures = await verifyDbObligationsWithBayleaf(badObs)
    expect(failures.findings).toHaveLength(2)
    expect(failures.findings.map((x) => x.counterexample)).toEqual(expect.arrayContaining([expect.stringContaining("reject at"), expect.stringMatching(/drop at .*query at/)]))
    const afterCommit = bad.replace("client.release(); await alias.query", "await alias.query").replace("console.error(err)", 'await client.query("ROLLBACK")')
    const continued = await verifyDbObligationsWithBayleaf(await extractDbObligationsFromCodeFile(ts, undefined, "continued.ts", afterCommit))
    expect(continued.findings).toEqual([])
    expect(continued.proved).toHaveLength(1)

    const good = [
      'import type { Pool } from "pg"',
      'import { drizzle } from "drizzle-orm/node-postgres"',
      "async function transferSafe(pool: Pool) {",
      '  const client = await pool.connect(); await client.query("BEGIN")',
      '  try { await client.query("UPDATE accounts SET balance = balance - 10 WHERE id = 1"); await client.query("COMMIT") }',
      '  catch (err) { await client.query("ROLLBACK"); throw err } finally { client.release() }',
      "}",
      'async function transferCallback(pool: Pool) { const db = drizzle(pool); await db.transaction(async (tx) => { await tx.execute("UPDATE accounts SET balance = balance - 10 WHERE id = 1") }) }',
    ].join("\n")
    const goodObs = (await extractDbObligationsFromCodeFile(ts, undefined, "good-tx.ts", good)).filter((o) => o.ruleId === "db/transaction-leak")
    const safeBatch = await verifyDbObligationsWithBayleaf(goodObs)
    expect(safeBatch.findings).toEqual([])
    expect(safeBatch.proved).toHaveLength(1)
  })

  test("emitTxTry models sequential throw points without forcing txOpen before tx-open", async () => {
    const code = [
      'import type { Pool } from "pg"',
      "export async function tryAroundBeginAndCommit(pool: Pool) {",
      "  const client = await pool.connect()",
      "  try {",
      '    await client.query("BEGIN")',
      '    await client.query("UPDATE accounts SET balance = balance - 10 WHERE id = 1")',
      '    await client.query("COMMIT")',
      "  } catch (err) {",
      "    throw err",
      "  }",
      "}",
    ].join("\n")
    const obs = (await extractDbObligationsFromCodeFile(ts, undefined, "try-begin.ts", code)).filter((o) => o.ruleId === "db/transaction-leak")
    expect(obs.length).toBeGreaterThanOrEqual(1)
    const dfy = buildDbBatchModule("TrySeqCheck", obs)
    expect(dfy).toContain("StepPool(pool, BeginTx(0))")
    expect(dfy).toContain("StepPool(pool, QueryClient(0))")
    expect(dfy).toContain("pool.checkedOut[0].InTx?")
  })

  test("rule 2: db/toctou-double-spend flags bare $transaction and allows Serializable / atomic WHERE / FOR UPDATE", async () => {
    const bad = [
      'import type { PrismaClient } from "@prisma/client"',
      "async function spend(prisma: PrismaClient, id: string, amount: number) {",
      "  const acc = await prisma.account.findUnique({ where: { id } })",
      "  if (!acc || acc.balance < amount) throw new Error('low')",
      "  await prisma.account.update({ where: { id }, data: { balance: { decrement: amount } } })",
      "}",
    ].join("\n")
    const badObs = (await extractDbObligationsFromCodeFile(ts, undefined, "bad-spend.ts", bad)).filter((o) => o.ruleId === "db/toctou-double-spend")
    expect(badObs[0]?.toctouFacts).toBeDefined()
    expect(badObs[0]).not.toHaveProperty("safe")

    const bareTx = [
      'import type { PrismaClient } from "@prisma/client"',
      "async function spendBareTx(prisma: PrismaClient, id: string, amount: number) {",
      "  await prisma.$transaction(async (tx) => {",
      "    const acc = await tx.account.findUnique({ where: { id } })",
      "    if (!acc || acc.balance < amount) throw new Error('low')",
      "    await tx.account.update({ where: { id }, data: { balance: { decrement: amount } } })",
      "  })",
      "}",
    ].join("\n")
    const bareTxObs = (await extractDbObligationsFromCodeFile(ts, undefined, "bare-tx-spend.ts", bareTx)).filter((o) => o.ruleId === "db/toctou-double-spend")
    expect(bareTxObs.length).toBe(1)
    expect(bareTxObs[0]?.guardMode).toBe("Unguarded")
    expect(bareTxObs[0]?.guardMode).toBe("Unguarded")

    const serializableTx = [
      'import type { PrismaClient } from "@prisma/client"',
      "async function spendSerializableTx(prisma: PrismaClient, id: string, amount: number) {",
      "  await prisma.$transaction(async (tx) => {",
      "    const acc = await tx.account.findUnique({ where: { id } })",
      "    if (!acc || acc.balance < amount) throw new Error('low')",
      "    await tx.account.update({ where: { id }, data: { balance: { decrement: amount } } })",
      '  }, { isolationLevel: "Serializable" })',
      "}",
    ].join("\n")
    const serObs = (await extractDbObligationsFromCodeFile(ts, undefined, "ser-tx-spend.ts", serializableTx)).filter((o) => o.ruleId === "db/toctou-double-spend")
    expect(serObs.length).toBe(1)
    expect(serObs[0]?.guardMode).toBe("SerializableTx")

    const out = await dbFrameworkPlugin.verify({
      codeFiles: [
        { path: "bare-tx-spend.ts", code: bareTx },
        { path: "ser-tx-spend.ts", code: serializableTx },
      ],
      tsxFiles: [],
      allProjectPaths: ["bare-tx-spend.ts", "ser-tx-spend.ts"],
      timeoutMs: 15_000,
    })
    const bareFinding = out.findings.find((f) => f.location.startsWith("bare-tx-spend.ts"))
    expect(bareFinding).toBeDefined()
    expect(bareFinding?.code).toBe("db/toctou-double-spend")
    expect(bareFinding?.level).toBe("smt-proved")
    expect(bareFinding?.counterexample).toContain("Solver witness (Read Committed interleaving):")
    expect(bareFinding?.counterexample).not.toContain("Initial balance 100")
    expect(bareFinding?.counterexample).not.toContain("A=70")

    const serClaim = out.proved.find((p) => p.ruleId === "db/toctou-double-spend")
    expect(serClaim).toBeDefined()
    expect(serClaim?.level).toBe("smt-proved")
    expect(serClaim?.detail).toContain("unsat")

    const goodAtomic = [
      'import type { Pool } from "pg"',
      "async function spendAtomic(pool: Pool, id: string, amount: number) {",
      '  const row = await pool.query("SELECT balance FROM wallets WHERE id = $1 FOR UPDATE", [id])',
      "  if (row.rows[0].balance < amount) throw new Error('low')",
      '  await pool.query("UPDATE wallets SET balance = balance - $1 WHERE id = $2 AND balance >= $1", [amount, id])',
      "}",
    ].join("\n")
    const atomicObs = (await extractDbObligationsFromCodeFile(ts, undefined, "good-atomic.ts", goodAtomic)).filter((o) => o.ruleId === "db/toctou-double-spend")
    const atomicProof = await verifyDbObligationsWithBayleaf(atomicObs)
    expect(atomicProof.findings).toEqual([])
    expect(atomicProof.proved).toHaveLength(1)
  }, 45_000)

  test("regression: TOCTOU resolves const tx options, rejects comment/ReadCommitted spoofing, handles arbitrary fields and 1-hop helpers, avoids non-numeric false positives", async () => {
    const commentSpoof = `import type { PrismaClient } from "@prisma/client"
export async function checkout(prisma: PrismaClient, id: string, amount: number) {
  // TODO: pass { isolationLevel: "Serializable" }
  await prisma.$transaction(async (tx) => {
    const w = await tx.wallet.findUnique({ where: { id } })
    if (!w || w.balance < amount) throw new Error('low')
    await tx.wallet.update({ where: { id }, data: { balance: w.balance - amount } })
  }, { maxWait: 5000 })
}`
    const readCommitted = `import { Prisma, type PrismaClient } from "@prisma/client"
export async function checkout(prisma: PrismaClient, id: string, amount: number) {
  await prisma.$transaction(async (tx) => {
    const w = await tx.wallet.findUnique({ where: { id } })
    if (!w || w.balance < amount) throw new Error('low')
    await tx.wallet.update({ where: { id }, data: { balance: w.balance - amount } })
  }, { isolationLevel: Prisma.TransactionIsolationLevel.ReadCommitted })
}`
    const constOptsSafe = `import type { PrismaClient } from "@prisma/client"
const TX = { isolationLevel: "Serializable" } as const
export async function checkout(prisma: PrismaClient, id: string, amount: number) {
  await prisma.$transaction(async (tx) => {
    const w = await tx.wallet.findUnique({ where: { id } })
    if (!w || w.balance < amount) throw new Error('low')
    await tx.wallet.update({ where: { id }, data: { balance: w.balance - amount } })
  }, TX)
}`
    const sqlCommentSpoof = `import type { Pool } from "pg"
export async function checkout(pool: Pool, id: string, amount: number) {
  const client = await pool.connect()
  // SET TRANSACTION ISOLATION LEVEL SERIALIZABLE
  const w = await client.query('SELECT balance FROM wallets WHERE id = $1', [id])
  if (w.rows[0].balance < amount) throw new Error('low')
  await client.query('UPDATE wallets SET balance = balance - $1 WHERE id = $2', [amount, id])
}`
    const pointsBug = `import type { PrismaClient } from "@prisma/client"
export async function redeem(prisma: PrismaClient, memberId: string, cost: number) {
  const m = await prisma.member.findUnique({ where: { id: memberId } })
  if (!m || m.points < cost) throw new Error('low')
  await prisma.member.update({ where: { id: memberId }, data: { points: m.points - cost } })
}`
    const helperBug = `import type { PrismaClient } from "@prisma/client"
function ensure(ok: boolean): asserts ok { if (!ok) throw new Error('low') }
export async function checkout(prisma: PrismaClient, userId: string, amount: number) {
  const wallet = await prisma.wallet.findUnique({ where: { id: userId } })
  ensure(wallet !== null && wallet.balance >= amount)
  await prisma.wallet.update({ where: { id: userId }, data: { balance: { decrement: amount } } })
}`
    const nonToctou = `import type { PrismaClient } from "@prisma/client"
export async function activate(prisma: PrismaClient, id: string) {
  const row = await prisma.user.findUnique({ where: { id } })
  if (!row) return
  if (row.status === "pending") await prisma.user.update({ where: { id }, data: { status: "active" } })
}
export async function unrelatedField(prisma: PrismaClient, id: string) {
  const row = await prisma.user.findUnique({ where: { id } })
  if (!row || row.age < 18) throw new Error('minor')
  await prisma.user.update({ where: { id }, data: { verified: false } })
}`

    expect((await extractDbObligationsFromCodeFile(ts, undefined, "non-toctou.ts", nonToctou)).filter((o) => o.ruleId === "db/toctou-double-spend")).toEqual([])
    expect((await extractDbObligationsFromCodeFile(ts, undefined, "comment-spoof.ts", commentSpoof))[0]?.guardMode).toBe("Unguarded")
    expect((await extractDbObligationsFromCodeFile(ts, undefined, "read-committed.ts", readCommitted))[0]?.guardMode).toBe("Unguarded")
    expect((await extractDbObligationsFromCodeFile(ts, undefined, "const-opts.ts", constOptsSafe))[0]?.guardMode).toBe("SerializableTx")
    expect((await extractDbObligationsFromCodeFile(ts, undefined, "sql-comment.ts", sqlCommentSpoof))[0]?.guardMode).toBe("Unguarded")
    expect((await extractDbObligationsFromCodeFile(ts, undefined, "points.ts", pointsBug))[0]?.subject).toBe("points")
    expect((await extractDbObligationsFromCodeFile(ts, undefined, "helper.ts", helperBug))[0]?.guardMode).toBe("Unguarded")

    const out = await dbFrameworkPlugin.verify({
      codeFiles: [
        { path: "comment-spoof.ts", code: commentSpoof },
        { path: "read-committed.ts", code: readCommitted },
        { path: "const-opts.ts", code: constOptsSafe },
        { path: "sql-comment.ts", code: sqlCommentSpoof },
        { path: "points.ts", code: pointsBug },
        { path: "helper.ts", code: helperBug },
        { path: "non-toctou.ts", code: nonToctou },
      ],
      tsxFiles: [],
      allProjectPaths: ["comment-spoof.ts", "read-committed.ts", "const-opts.ts", "sql-comment.ts", "points.ts", "helper.ts", "non-toctou.ts"],
      timeoutMs: 15_000,
    })
    expect(out.findings.filter((f) => f.code === "db/toctou-double-spend" && f.level === "smt-proved").length).toBe(5)
    expect(out.proved.filter((p) => p.ruleId === "db/toctou-double-spend" && p.level === "smt-proved").length).toBe(1)
  }, 45_000)

  test("rule 3: db/webhook-non-idempotent flags unguarded mutation and accepts processedEvent / ON CONFLICT", async () => {
    const bad = [
      'import type Stripe from "stripe"',
      'import type { PrismaClient } from "@prisma/client"',
      "async function onStripe(stripe: Stripe, prisma: PrismaClient, body: string, sig: string) {",
      '  const event = stripe.webhooks.constructEvent(body, sig, "whsec")',
      "  await prisma.order.create({ data: { externalId: event.id } })",
      "}",
    ].join("\n")
    const badObs = (await extractDbObligationsFromCodeFile(ts, undefined, "bad-hook.ts", bad)).filter((o) => o.ruleId === "db/webhook-non-idempotent")
    const badBatch = await verifyDbObligationsWithBayleaf(badObs)
    expect(badBatch.findings).toEqual([expect.objectContaining({ severity: "error", level: "smt-proved" })])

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
      "async function processJob(job: { id: string }, pool: { query: (sql: string, args: unknown[]) => Promise<{ rowCount: number }> }) {",
      '  const ins = await pool.query("INSERT INTO processed_jobs (id) VALUES ($1) ON CONFLICT DO NOTHING", [job.id])',
      "  if (ins.rowCount === 0) return",
      '  await pool.query("UPDATE orders SET paid = true WHERE id = $1", [job.id])',
      "}",
    ].join("\n")
    const goodObs = (await extractDbObligationsFromCodeFile(ts, undefined, "good-hook.ts", good)).filter((o) => o.ruleId === "db/webhook-non-idempotent")
    const safeBatch = await verifyDbObligationsWithBayleaf(goodObs)
    expect(safeBatch.findings).toEqual([])
    expect(safeBatch.proved).toHaveLength(2)
    expect(goodObs.every((o) => o.webhookModel?.paths.some((path) => path.events.some((event) => event.operation === "effect")))).toBe(true)
    expect(goodObs[0]?.webhookModel?.paths.some((path) => path.events.some((event) => event.operation === "unique-create"))).toBe(true)
  })

  test("regression (P1-1, P2-3): unrelated/ungated ON CONFLICT, comment bypass message, and seen === null polarity", async () => {
    const code = `import type Stripe from "stripe"\nimport type { Pool } from "pg"
export async function hookWrong(stripe: Stripe, pool: Pool, body: string, sig: string) {
  const event = stripe.webhooks.constructEvent(body, sig, "whsec")
  await pool.query("INSERT INTO audit_log (msg) VALUES ('x') ON CONFLICT DO NOTHING")
  await pool.query("UPDATE orders SET paid = true WHERE id = $1", [event.id])
}
export async function hookUngated(stripe: Stripe, pool: Pool, body: string, sig: string) {
  const event = stripe.webhooks.constructEvent(body, sig, "whsec")
  await pool.query("INSERT INTO processed_events (id) VALUES ($1) ON CONFLICT DO NOTHING", [event.id])
  await pool.query("UPDATE orders SET paid = true WHERE id = $1", [event.id])
}
export async function hookComment(stripe: Stripe, pool: Pool, body: string, sig: string) {
  const event = stripe.webhooks.constructEvent(body, sig, "whsec")
  // TODO: add idempotency check using processed_events table
  await pool.query("UPDATE orders SET paid = true WHERE id = $1", [event.id])
}
export async function hookEqNull(stripe: Stripe, prisma: { processedEvent: { findUnique: (q: unknown) => Promise<unknown>; create: (q: unknown) => Promise<unknown> } }, pool: Pool, body: string, sig: string) {
  const event = stripe.webhooks.constructEvent(body, sig, "whsec")
  const seen = await prisma.processedEvent.findUnique({ where: { id: event.id } })
  if (seen === null) { await prisma.processedEvent.create({ data: { id: event.id } }); await pool.query("UPDATE orders SET paid = true WHERE id = $1", [event.id]) }
}`
    const out = await dbFrameworkPlugin.verify({ codeFiles: [{ path: "src/hook-bypass.ts", code }], tsxFiles: [], allProjectPaths: ["src/hook-bypass.ts"], timeoutMs: 15_000 })
    const hookFindings = out.findings.filter((f) => f.code === "db/webhook-non-idempotent")
    expect(hookFindings.length).toBe(3)
    expect(hookFindings.every((f) => !f.message.includes("checks or records an idempotency/event ID"))).toBe(true)
    expect(out.proved.filter((p) => p.ruleId === "db/webhook-non-idempotent").length).toBe(1)
  }, 45_000)

  test("rule 4: db/lock-unreleased flags missing finally release and accepts release in finally", async () => {
    const bad = [
      'import type { Redis } from "ioredis"',
      "async function work(redis: Redis, fn: () => Promise<void>) {",
      '  const ok = await redis.set("job:lock", "1", "EX", 30, "NX")',
      "  if (!ok) return",
      "  await fn()",
      '  await redis.del("job:lock")',
      "}",
    ].join("\n")
    const badObs = (await extractDbObligationsFromCodeFile(ts, undefined, "bad-lock.ts", bad)).filter((o) => o.ruleId === "db/lock-unreleased")
    const badBatch = await verifyDbObligationsWithBayleaf(badObs)
    expect(badBatch.findings).toEqual([expect.objectContaining({ severity: "error", level: "smt-proved" })])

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
    const goodObs = (await extractDbObligationsFromCodeFile(ts, undefined, "good-lock.ts", good)).filter((o) => o.ruleId === "db/lock-unreleased")
    const safeBatch = await verifyDbObligationsWithBayleaf(goodObs)
    expect(safeBatch.findings).toEqual([])
    expect(safeBatch.proved).toHaveLength(1)
  })

  test("plugin verifies examples/db/* in one batched Bayleaf call covering all 4 rules with clean counterexamples", async () => {
    const dsCode = readFileSync(DOUBLE_SPEND_PATH, "utf8")
    const ltCode = readFileSync(LEAKED_TX_PATH, "utf8")
    const out = await dbFrameworkPlugin.verify({
      codeFiles: [
        { path: "examples/db/DoubleSpendCheckout.ts", code: dsCode },
        { path: "examples/db/LeakedTransaction.ts", code: ltCode },
      ],
      tsxFiles: [],
      allProjectPaths: ["examples/db/DoubleSpendCheckout.ts", "examples/db/LeakedTransaction.ts"],
      timeoutMs: 15_000,
    })

    for (const ruleId of DB_RULE_IDS) {
      expect(out.coveredRuleIds.has(ruleId)).toBe(true)
      const finding = out.findings.find((f) => f.code === ruleId)
      expect(finding).toBeDefined()
      expect(finding!.level).toBe("smt-proved")
      expect(hasRawSolverNoise(finding?.message ?? "")).toBe(false)
      expect(hasRawSolverNoise(finding?.counterexample ?? "")).toBe(false)
    }
  }, 45_000)

  test("plugin proves clean DB workflow fixtures safe via Bayleaf", async () => {
    const cleanCode = [
      'import type { Pool } from "pg"',
      'import type Stripe from "stripe"',
      "export async function safeTransfer(pool: Pool, id: string, amount: number) {",
      '  const client = await pool.connect(); await client.query("BEGIN")',
      '  try { const row = await client.query("SELECT balance FROM wallets WHERE id = $1 FOR UPDATE", [id]); if (row.rows[0].balance < amount) throw new Error("low"); await client.query("UPDATE wallets SET balance = balance - $1 WHERE id = $2 AND balance >= $1", [amount, id]); await client.query("COMMIT") }',
      '  catch (err) { await client.query("ROLLBACK"); throw err } finally { client.release() }',
      "}",
      "export async function safeWebhook(stripe: Stripe, pool: Pool, body: string, sig: string) {",
      '  const event = stripe.webhooks.constructEvent(body, sig, "whsec")',
      '  const ins = await pool.query("INSERT INTO webhook_events (id) VALUES ($1) ON CONFLICT DO NOTHING", [event.id])',
      '  if (ins.rowCount === 0) return; await pool.query("UPDATE orders SET paid = true WHERE event_id = $1", [event.id])',
      "}",
      'export async function safeLock(fn: () => Promise<void>) { const lock = await acquireLock("payouts"); try { await fn() } finally { await lock.release() } }',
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

  test("regression (R4 P0-1, P0-5, P1-4): TOCTOU SMT2 mutation flips, static ON CONFLICT rejected, try/finally preserves side effects", async () => {
    const safeFacts: ToctouFacts = {
      readField: "balance",
      checkOp: "<",
      checkRhs: { kind: "literal", value: 50 },
      writeOp: "sub",
      writeOperand: { kind: "literal", value: 50 },
      whereGuard: { op: ">=", rhsKind: "literal", rhsValue: 50 },
      hasRowLockSqlLiteral: false,
      hasSerializableTx: false,
      hasOptimisticVersionWhere: false,
    }
    const weakGuardFacts: ToctouFacts = { ...safeFacts, whereGuard: { op: ">=", rhsKind: "literal", rhsValue: 49 } }
    const zeroGuardFacts: ToctouFacts = { ...safeFacts, whereGuard: { op: ">=", rhsKind: "literal", rhsValue: 0 } }
    const lockedFacts: ToctouFacts = {
      readField: "balance",
      checkOp: "<",
      checkRhs: { kind: "param", name: "amount" },
      writeOp: "sub",
      writeOperand: { kind: "param", name: "amount" },
      hasRowLockSqlLiteral: true,
      hasSerializableTx: false,
      hasOptimisticVersionWhere: false,
    }
    const unboundPlaceholderFacts: ToctouFacts = { ...lockedFacts, writeOperand: { kind: "param", name: "$1", key: "sql:$1" } }
    const invertedCheckFacts: ToctouFacts = { ...lockedFacts, checkNegated: false }
    const unlockedFacts: ToctouFacts = { ...lockedFacts, hasRowLockSqlLiteral: false }
    const addSafeFacts: ToctouFacts = {
      readField: "seatsUsed",
      checkOp: ">=",
      checkRhs: { kind: "literal", value: 10 },
      writeOp: "add",
      writeOperand: { kind: "literal", value: 1 },
      hasRowLockSqlLiteral: false,
      hasSerializableTx: true,
      hasOptimisticVersionWhere: false,
    }
    const addUnsafeFacts: ToctouFacts = { ...addSafeFacts, hasSerializableTx: false }

    expect(buildToctouSmt2(safeFacts)).toContain("(assert (= guardRhsB 50))")
    expect(buildToctouSmt2(weakGuardFacts)).toContain("(assert (= guardRhsB 49))")
    expect(buildToctouSmt2(zeroGuardFacts)).toContain("(assert (= guardRhsB 0))")
    expect(buildToctouSmt2(lockedFacts)).toContain("(assert (= hasRowLock 1))")
    expect(buildToctouSmt2(unlockedFacts)).toContain("(assert (= hasRowLock 0))")

    const [rSafe, rWeak, rZero, rLocked, rUnbound, rInverted, rUnlocked, rAddSafe, rAddUnsafe] = await Promise.all([
      runZ3Smt2(buildToctouSmt2(safeFacts), { logic: "QF_LIA", ruleId: "test/toctou-safe" }),
      runZ3Smt2(buildToctouSmt2(weakGuardFacts), { logic: "QF_LIA", ruleId: "test/toctou-weak" }),
      runZ3Smt2(buildToctouSmt2(zeroGuardFacts), { logic: "QF_LIA", ruleId: "test/toctou-zero" }),
      runZ3Smt2(buildToctouSmt2(lockedFacts), { logic: "QF_LIA", ruleId: "test/toctou-locked" }),
      runZ3Smt2(buildToctouSmt2(unboundPlaceholderFacts), { logic: "QF_LIA", ruleId: "test/toctou-unbound" }),
      runZ3Smt2(buildToctouSmt2(invertedCheckFacts), { logic: "QF_LIA", ruleId: "test/toctou-inverted" }),
      runZ3Smt2(buildToctouSmt2(unlockedFacts), { logic: "QF_LIA", ruleId: "test/toctou-unlocked" }),
      runZ3Smt2(buildToctouSmt2(addSafeFacts), { logic: "QF_LIA", ruleId: "test/toctou-add-safe" }),
      runZ3Smt2(buildToctouSmt2(addUnsafeFacts), { logic: "QF_LIA", ruleId: "test/toctou-add-unsafe" }),
    ])
    expect(rSafe.status).toBe("unsat")
    expect(rWeak.status).toBe("sat")
    expect(rZero.status).toBe("sat")
    expect(rLocked.status).toBe("unsat")
    expect(rUnbound.status).toBe("sat")
    expect(rInverted.status).toBe("sat")
    expect(rUnlocked.status).toBe("sat")
    expect(rAddSafe.status).toBe("unsat")
    expect(rAddUnsafe.status).toBe("sat")

    const missingFacts = await verifyDbObligationsWithBayleaf([{ ruleId: "db/toctou-double-spend", file: "syn.ts", line: 1, subject: "balance", guardMode: "AtomicConditional" }])
    expect(missingFacts.proved).toEqual([])
    expect(missingFacts.findings[0]?.severity).toBe("inconclusive")
    expect(missingFacts.findings[0]?.level).toBe("unverified")

    const webhookCode = `import type { Pool } from "pg"
export async function handleStripeWebhookStatic(pool: Pool, event: { id: string }) {
  const res = await pool.query("INSERT INTO processed_events (msg) VALUES ('static') ON CONFLICT DO NOTHING")
  if (res.rowCount === 0) return
  await pool.query("UPDATE accounts SET balance = balance + 100")
}
export async function handleWebhookStaticArg(pool: Pool, event: { id: string }) {
  const res = await pool.query("INSERT INTO processed_events (id) VALUES ($1) ON CONFLICT DO NOTHING", ["static"])
  if (res.rowCount === 0) return
  await pool.query("UPDATE accounts SET balance = balance + 100")
}
export async function handleWebhookUnusedArg(pool: Pool, event: { id: string }) {
  const res = await pool.query("INSERT INTO processed_events (msg) VALUES ('static') ON CONFLICT DO NOTHING", [event.id])
  if (res.rowCount === 0) return
  await pool.query("UPDATE accounts SET balance = balance + 100")
}
export async function handleWebhookLiteralVar(pool: Pool, event: { id: string }) {
  const eventId = "static"
  const res = await pool.query("INSERT INTO processed_events (id) VALUES ($1) ON CONFLICT DO NOTHING", [eventId])
  if (res.rowCount === 0) return
  await pool.query("UPDATE accounts SET balance = balance + 100")
}
export async function handleWebhookTemplateStatic(pool: Pool, event: { id: string }) {
  const res = await pool.query(\`INSERT INTO processed_events (id) VALUES (\${"static"}) ON CONFLICT DO NOTHING\`)
  if (res.rowCount === 0) return
  await pool.query("UPDATE accounts SET balance = balance + 100")
}
export async function handleWebhookTemplateSafe(pool: Pool, event: { id: string }) {
  const res = await pool.query(\`INSERT INTO processed_events (id) VALUES (\${event.id}) ON CONFLICT DO NOTHING\`)
  if (res.rowCount === 0) return
  await pool.query("UPDATE accounts SET balance = balance + 100")
}
export async function handleWebhookTryFinally(pool: Pool, event: { id: string }) {
  try {
    return
  } finally {
    await pool.query("UPDATE accounts SET balance = balance + 100")
  }
}`
    const hookObs = (await extractDbObligationsFromCodeFile(ts, undefined, "r4-hooks.ts", webhookCode)).filter((o) => o.ruleId === "db/webhook-non-idempotent")
    const finallyModel = hookObs.find((o) => o.subject === "handleWebhookTryFinally")?.webhookModel
    expect(finallyModel?.paths.some((path) => path.events.some((event) => event.operation === "effect"))).toBe(true)

    const out = await dbFrameworkPlugin.verify({
      codeFiles: [{ path: "r4-hooks.ts", code: webhookCode }],
      tsxFiles: [],
      allProjectPaths: ["r4-hooks.ts"],
      timeoutMs: 15_000,
    })
    const hookFindings = out.findings.filter((f) => f.code === "db/webhook-non-idempotent")
    expect(hookFindings.length).toBe(6)
    expect(out.proved.filter((p) => p.ruleId === "db/webhook-non-idempotent").length).toBe(1)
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

    test("db/TransactionKernel refutes mutant dropping rollback on throw in pool", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "if hasRollbackHandler then\n            PoolState(p.checkedOut[c := RolledBack], p.savepointDepth[c := 0], p.leaked, p.terminalQueries)"
      const replacement = "if hasRollbackHandler then\n            PoolState(p.checkedOut, p.savepointDepth, p.leaked + {c}, p.terminalQueries)"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "DbTransactionKernel_mutant_pool.dfy",
        ruleId: "screenproof/framework-spec/db/TransactionKernel/mutant-pool",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("db/TransactionKernel refutes mutant dropping version check in OptimisticCas", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "case OptimisticCas =>\n            if s.version == ws.snapshotVersion then"
      const replacement = "case OptimisticCas =>\n            if true then"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "DbTransactionKernel_mutant_cas.dfy",
        ruleId: "screenproof/framework-spec/db/TransactionKernel/mutant-cas",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("db/TransactionKernel refutes mutant dropping fencing token check on writes", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "case WriteFenced(_, token) =>\n        if token <= ls.storageMaxToken || token > ls.currentToken then"
      const replacement = "case WriteFenced(_, token) =>\n        if token > ls.currentToken then"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "DbTransactionKernel_mutant_fence.dfy",
        ruleId: "screenproof/framework-spec/db/TransactionKernel/mutant-fence",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)
  })

  test("handles no-substitution and interpolated SQL tagged templates without tsrs t.head.text crash", async () => {
    const code = `
      import { sql } from "drizzle-orm"
      export async function runTemplates(db: { execute: (q: unknown) => Promise<unknown> }, id: string) {
        const staticQuery = sql\`SELECT 1 AS ok\`
        await db.execute(staticQuery)
        const dynamicQuery = sql\`SELECT id FROM accounts WHERE id = \${id}\`
        await db.execute(dynamicQuery)
      }
    `
    const out = await dbFrameworkPlugin.verify({
      codeFiles: [{ path: "src/templates.ts", code }],
      tsxFiles: [],
      allProjectPaths: ["src/templates.ts"],
      skipSmt: true,
    })
    expect(out.findings.some((f) => f.meta?.analysisFailure === true || f.message.includes("t.head.text"))).toBe(false)
    const { extractSqlCalls } = await import("../src/frameworks/db/toctou-sql")
    const { loadTypeScript } = await import("../src/verify/ast-utils")
    const ts = (await loadTypeScript())!
    const { createDataflowProgram } = await import("../src/verify/ts-dataflow")
    const prog = await createDataflowProgram(ts, [{ path: "src/templates.ts", code }])
    const sf = prog.getSourceFile("src/templates.ts")!
    const fn = sf.statements.find((s) => ts.isFunctionDeclaration(s))!
    const calls = extractSqlCalls(ts, fn)
    expect(calls.map((c) => ({ sql: c.sql, holes: c.holes ?? 0, params: c.params.length }))).toEqual([
      { sql: "SELECT 1 AS ok", holes: 0, params: 0 },
      { sql: "SELECT id FROM accounts WHERE id = $1", holes: 1, params: 1 },
    ])
  })
})
