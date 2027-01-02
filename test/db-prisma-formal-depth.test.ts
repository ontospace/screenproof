import { Database } from "bun:sqlite"
import { beforeAll, describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { dbFrameworkPlugin } from "../src/frameworks/db/plugin"
import { extractDbObligationsFromCodeFile } from "../src/frameworks/db/extract"
import { initialName, inputName, ROW_COUNT } from "../src/frameworks/db/toctou-execution"
import { buildSpendQuery } from "../src/frameworks/db/toctou-schedule"
import { prismaFrameworkPlugin } from "../src/frameworks/prisma/plugin"
import type { FrameworkPlugin, FrameworkVerifyContext } from "../src/frameworks/types"
import { parseSmtIntModel } from "../src/verify/deep/concurrency/interleaving-z3"
import { runZ3Smt2 } from "../src/verify/smt"
import { loadSqlParser } from "../src/lang/sql/parser"

const RUN_MS = 30_000
const source = (path: string, code: string) => ({ path, code })
const check = async (plugin: FrameworkPlugin, rule: string, codeFiles: FrameworkVerifyContext["codeFiles"], signal?: AbortSignal) =>
  plugin.verify({ codeFiles, tsxFiles: [], allProjectPaths: codeFiles.map((f) => f.path), enabledRuleIds: new Set([rule]), timeoutMs: 12_000, signal })

const schema = source(
  "schema.prisma",
  `datasource local {
  provider = "postgresql"
}
model Account {
  id String @id @default(cuid())
  email String @unique
  organizationId String
  passwordHash String
  displayName String
}`
)
const usePrisma = 'import type { PrismaClient } from "@prisma/client"'
const usePg = 'import type { PoolClient } from "pg"'
const makeSpend = (where: string) => `${usePg}
export async function debit(client: PoolClient, id: string, charge: number) {
  const result = await client.query("SELECT balance FROM wallet WHERE id = $1", [id])
  const wallet = result.rows[0]
  if (wallet.balance < charge) return
  await client.query("UPDATE wallet SET balance = balance - $1 WHERE ${where}", [charge, id])
}`

beforeAll(loadSqlParser)

describe("Database and Prisma source lowering with real solvers", () => {
  test(
    "SQL OR, NOT and subquery conditions retain their scope; replay a violating write in SQLite",
    async () => {
      const sql = "id = $2 AND (balance >= $1 OR id = $2)"
      const rule = "db/toctou-double-spend"
      const out = await check(dbFrameworkPlugin, rule, [
        source("unsafe.ts", makeSpend(sql)),
        source("safe.ts", makeSpend("id = $2 AND NOT (balance < $1)")),
        source("nested.ts", makeSpend("id = $2 AND EXISTS (SELECT 1 FROM flags WHERE flags.balance >= $1)")),
        source("unknown.ts", makeSpend("id = $2 AND balance >= COALESCE($1, 0)")),
      ])
      expect(out.findings.find((f) => f.location.startsWith("unsafe.ts"))).toMatchObject({ code: rule, severity: "error", level: "smt-proved" })
      expect(out.findings.find((f) => f.location.startsWith("nested.ts"))).toMatchObject({ code: rule, severity: "error", level: "smt-proved" })
      expect(out.findings.find((f) => f.location.startsWith("unknown.ts"))).toMatchObject({ code: rule, severity: "inconclusive" })
      expect(out.proved).toEqual([expect.objectContaining({ ruleId: rule, subject: "balance", file: "safe.ts", level: "smt-proved" })])
      const ob = (await extractDbObligationsFromCodeFile(ts, undefined, "unsafe.ts", makeSpend(sql))).find((item) => item.ruleId === rule)!
      const query = buildSpendQuery(ob.toctouFacts!.relation!)
      expect(query.violation).toContain("(distinct read_A write_A read_B write_B)")
      expect(query.violation).toContain("(or ")
      const solved = await runZ3Smt2(query.violation, { logic: "QF_LIA", ruleId: rule })
      expect(solved.status).toBe("sat")
      const witness = parseSmtIntModel(solved.model)
      const db = new Database(":memory:")
      try {
        db.exec("CREATE TABLE wallet(id INTEGER PRIMARY KEY, balance INTEGER NOT NULL)")
        for (let row = 0; row < ROW_COUNT; row += 1) {
          db.query("INSERT INTO wallet VALUES (?, ?)").run(witness.get(initialName(query.fields, row, "id"))!, witness.get(initialName(query.fields, row, "balance"))!)
        }
        const steps = (["A", "B"] as const)
          .flatMap((w) => (["read", "write"] as const).map((kind) => ({ w, kind, order: witness.get(`${kind}_${w}`)! })))
          .sort((a, b) => a.order - b.order)
        const allowed = new Map<string, boolean>()
        for (const { w, kind } of steps) {
          const arg = (label: string): number => witness.get(inputName(query.fields, w, [...query.fields.inputs].find(([, name]) => name === label)![0]))!
          const id = arg("id")
          const cost = arg("charge")
          if (kind === "read") {
            const current = db.query<{ balance: number }, [number]>("SELECT balance FROM wallet WHERE id = ?").get(id)!
            allowed.set(w, current.balance >= cost)
          } else if (allowed.get(w)) {
            db.query("UPDATE wallet SET balance = balance - ? WHERE id = ? AND (balance >= ? OR id = ?)").run(cost, id, cost, id)
          }
        }
        expect(db.query<{ total: number }, []>("SELECT MIN(balance) AS total FROM wallet").get()!.total).toBeLessThan(0)
      } finally {
        db.close()
      }
    },
    RUN_MS
  )

  test(
    "delivery identity comes from the conflict target's bound column and a reachable guard",
    async () => {
      const hook = (field: string, branch: string) => `${usePg}
export async function processJob(client: PoolClient, job: { id: string; type: string }) {
  const delivery = job
  const applied = await client.query("INSERT INTO processed_jobs (delivery_id) VALUES ($1) ON CONFLICT (delivery_id) DO NOTHING", [delivery.${field}])
  ${branch}
  await client.query("UPDATE wallet SET balance = balance + 1")
}`
      const rule = "db/webhook-non-idempotent"
      const out = await check(dbFrameworkPlugin, rule, [
        source("hook-wrong-id.ts", hook("type", "if (applied.rowCount === 0) return")),
        source("hook-ignored-result.ts", hook("id", "if (applied.rowCount === 0) { console.log('duplicate') }")),
        source("hook-safe.ts", hook("id", "const { rowCount: inserted } = applied; if (!inserted) return")),
      ])
      expect(out.findings.find((f) => f.location.startsWith("hook-wrong-id"))).toMatchObject({
        code: rule,
        severity: "error",
        level: "smt-proved",
        counterexample: expect.stringContaining("Different delivery IDs"),
      })
      expect(out.findings.find((f) => f.location.startsWith("hook-ignored-result"))).toMatchObject({
        code: rule,
        severity: "error",
        level: "smt-proved",
        counterexample: expect.stringContaining("Same delivery"),
      })
      expect(out.proved).toEqual([expect.objectContaining({ ruleId: rule, file: "hook-safe.ts", subject: "processJob", level: "smt-proved" })])
    },
    RUN_MS
  )

  test(
    "P2002 recovery follows continuation and exact key values, and requires an awaited create",
    async () => {
      const create = (key: string, awaitWord: string) => `${usePrisma}
export async function register(client: PrismaClient, email: string, other: string) {
  let winner
  try {
    return ${awaitWord} client.account.create({ data: { email, organizationId: "local", passwordHash: "synthetic", displayName: "sample" } })
  } catch (failure: any) {
    const { code: reason } = failure
    if (reason !== "P2002") throw failure
    winner = await client.account.findUnique({ where: { email: ${key} } })
  }
  if (winner === null) throw new Error("missing account")
  return winner
}`
      const rule = "prisma/find-then-create-race"
      const out = await check(prismaFrameworkPlugin, rule, [
        schema,
        source("recovery.ts", create("email", "await")),
        source("wrong-key.ts", create("other", "await")),
        source("returned-promise.ts", create("email", "")),
      ])
      expect(out.findings.find((f) => f.location.startsWith("wrong-key"))).toMatchObject({
        code: rule,
        severity: "error",
        level: "smt-proved",
        counterexample: expect.stringContaining("P2002"),
      })
      expect(out.findings.find((f) => f.location.startsWith("returned-promise"))).toMatchObject({ code: rule, severity: "error", level: "smt-proved" })
      expect(out.proved).toEqual([expect.objectContaining({ ruleId: rule, subject: "client.account.create", file: "recovery.ts", level: "smt-proved" })])
    },
    RUN_MS
  )

  test(
    "conditional projections and composite WHERE alternatives use values on actual paths",
    async () => {
      const code = source(
        "flow.ts",
        `${usePrisma}
export async function publicAccount(client: PrismaClient, id: string, detail: boolean) {
  const result = await client.account.findUnique({ where: { id }, select: { displayName: true, passwordHash: detail } })
  if (detail) return null
  return result
}
export async function leak(client: PrismaClient, id: string) {
  const record = await client.account.findUniqueOrThrow({ where: { id } })
  const { passwordHash: sample, ...publicFields } = record
  return { ...publicFields, preview: sample }
}
export async function scoped(client: PrismaClient, id: string, scope: string) {
  return client.account.deleteMany({ where: { OR: [{ id, organizationId: scope }, { organizationId: scope }] } })
}
export async function escaped(client: PrismaClient, id: string, scope: string) {
  return client.account.deleteMany({ where: { OR: [{ id, organizationId: scope }, { id }] } })
}`
      )
      const sensitive = "prisma/sensitive-field-leak"
      const result = await check(prismaFrameworkPlugin, sensitive, [schema, code])
      expect(result.findings).toEqual([
        expect.objectContaining({ code: sensitive, severity: "warning", level: "smt-proved", counterexample: expect.stringContaining("passwordHash") }),
      ])
      expect(result.proved).toEqual([expect.objectContaining({ ruleId: sensitive, subject: "client.account.findUnique", level: "smt-proved" })])
      const tenant = "prisma/tenant-scope-missing"
      const scope = await check(prismaFrameworkPlugin, tenant, [schema, code])
      expect(scope.findings).toEqual([expect.objectContaining({ code: tenant, severity: "error", level: "smt-proved", counterexample: expect.stringContaining("organizationId") })])
      expect(scope.proved).toEqual([expect.objectContaining({ ruleId: tenant, subject: "client.account.deleteMany", level: "smt-proved" })])
    },
    RUN_MS
  )

  test(
    "lock and rollback effects stay bound to the acquired resource",
    async () => {
      const tx = (cleanup: string) => `${usePg}
export async function transfer(first: PoolClient, second: PoolClient, task: () => Promise<void>) {
  const connection = first
  await connection.query("BEGIN")
  try { await task(); await connection.query("COMMIT") }
  catch (err) { await ${cleanup}.query("ROLLBACK"); throw err }
}`
      const locks = (release: string) => `import type { Redis } from "ioredis"
export async function lockJob(redis: Redis, task: () => Promise<void>) {
  const ok = await redis.set("queue:claim", "1", "NX")
  if (ok !== "OK") return
  try { await task() }
  finally { await redis.del("${release}") }
}`
      const txRule = "db/transaction-leak"
      const txResult = await check(dbFrameworkPlugin, txRule, [source("tx-good.ts", tx("first")), source("tx-wrong-client.ts", tx("second"))])
      expect(txResult.findings).toEqual([expect.objectContaining({ code: txRule, level: "smt-proved", severity: "error", location: expect.stringContaining("tx-wrong-client") })])
      expect(txResult.proved).toEqual([expect.objectContaining({ ruleId: txRule, subject: "query", file: "tx-good.ts", level: "smt-proved" })])
      const lock = "db/lock-unreleased"
      const lockResult = await check(dbFrameworkPlugin, lock, [source("lock-good.ts", locks("queue:claim")), source("lock-wrong-key.ts", locks("other:claim"))])
      expect(lockResult.findings).toEqual([expect.objectContaining({ code: lock, level: "smt-proved", severity: "error", counterexample: expect.stringContaining("unlock") })])
      expect(lockResult.proved).toEqual([expect.objectContaining({ ruleId: lock, subject: "set", file: "lock-good.ts", level: "smt-proved" })])
    },
    RUN_MS
  )

  test(
    "the webhook model publishes markers and transactional effects at commit",
    async () => {
      const create = (work: string) => `import type { Pool } from "pg"
export async function handleWebhook(pool: Pool, delivery: { id: string }) {
  const client = await pool.connect()
  await client.query("BEGIN")
  const inserted = await client.query("INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT (event_id) DO NOTHING", [delivery.id])
  if (!inserted.rowCount) { await client.query("ROLLBACK"); return }
  ${work}
}`
      const rule = "db/webhook-non-idempotent"
      const out = await check(dbFrameworkPlugin, rule, [
        source("commit-effect.ts", create('await client.query("UPDATE wallet SET balance = balance + 1"); await client.query("COMMIT")')),
        source("effect-survives-rollback.ts", create('await pool.query("UPDATE wallet SET balance = balance + 1"); await client.query("ROLLBACK")')),
      ])
      expect(out.findings).toEqual([expect.objectContaining({ code: rule, severity: "error", level: "smt-proved", counterexample: expect.stringContaining("rolls back") })])
      expect(out.proved).toEqual([expect.objectContaining({ ruleId: rule, subject: "handleWebhook", file: "commit-effect.ts", level: "smt-proved" })])
    },
    RUN_MS
  )

  test(
    "transaction-client aliases follow bindings and dead outer operations cannot leak",
    async () => {
      const specimen = (when: string) => `${usePrisma}
export async function update(prisma: PrismaClient, id: string, enabled: boolean) {
  const mainClient = prisma
  return prisma.$transaction(async (session) => {
    const scoped = session.account
    await scoped.update({ where: { id }, data: { displayName: "local" } })
    if (${when}) await mainClient.account.update({ where: { id }, data: { displayName: "outer" } })
  })
}`
      const rule = "prisma/tx-client-escape"
      const out = await check(prismaFrameworkPlugin, rule, [source("tx-outer-alias.ts", specimen("enabled")), source("tx-dead-outer.ts", specimen("false"))])
      expect(out.findings).toEqual([
        expect.objectContaining({ code: rule, severity: "error", level: "smt-proved", counterexample: expect.stringContaining("mainClient.account.update") }),
      ])
      expect(out.proved).toEqual([expect.objectContaining({ ruleId: rule, subject: "prisma.$transaction", file: "tx-dead-outer.ts", level: "smt-proved" })])
    },
    RUN_MS
  )

  test(
    "cancelled solver contributes an inconclusive result and no proof",
    async () => {
      const controller = new AbortController()
      controller.abort()
      const rule = "db/toctou-double-spend"
      const result = await check(dbFrameworkPlugin, rule, [source("cancelled.ts", makeSpend("id = $2 AND balance >= $1"))], controller.signal)
      expect(result.findings).toEqual([expect.objectContaining({ code: rule, severity: "inconclusive" })])
      expect(result.proved).toEqual([])
    },
    RUN_MS
  )
})
