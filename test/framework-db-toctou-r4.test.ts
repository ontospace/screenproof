// Regression tests for DB TOCTOU const-bound compares, N-hop throwing helpers, ToctouFacts, and R4 P0-4/P2-5 hardening.
import { parseSource } from "../src/lang/ts/client"
import { beforeAll, describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { dbFrameworkPlugin } from "../src/frameworks/db/plugin"
import { findToctouMatch } from "../src/frameworks/db/toctou-extract"
import { loadSqlParser } from "../src/lang/sql/parser"

const parseFn = async (name: string, code: string): Promise<{ readonly sf: ts.SourceFile; readonly fn: ts.FunctionDeclaration }> => {
  const sf = await parseSource(`${name}.ts`, code)
  const fn = sf.statements.find((s): s is ts.FunctionDeclaration => ts.isFunctionDeclaration(s) && s.name?.text === name)
  if (fn === undefined) throw new Error(`missing fn ${name}`)
  return { sf, fn }
}

const isCtrl = () => false

beforeAll(loadSqlParser)

describe("DB TOCTOU extraction (meta3 k1..k7 + R4 P0-4/P2-5)", () => {
  test("k1: resolves const boolean guard holding field-to-field comparison", async () => {
    const { sf, fn } = await parseFn(
      "addSeat",
      `import type { PrismaClient } from "@prisma/client"
export async function addSeat(prisma: PrismaClient, orgId: string): Promise<void> {
  const org = await prisma.org.findUnique({ where: { id: orgId } })
  if (!org) throw new Error("missing")
  const full = org.seatsUsed >= org.seatLimit
  if (full) throw new Error("plan full")
  await prisma.org.update({ where: { id: orgId }, data: { seatsUsed: org.seatsUsed + 1 } })
}`
    )
    const m = await findToctouMatch(ts, sf, fn, isCtrl)
    expect(m).toBeDefined()
    expect(m!.field).toBe("seatsUsed")
    expect(m!.guardMode).toBe("Unguarded")
    expect(m!.facts).toMatchObject({
      readField: "seatsUsed",
      checkOp: ">=",
      checkRhs: { kind: "field", name: "seatLimit" },
      checkNegated: true,
      writeOp: "add",
      hasRowLockSqlLiteral: false,
      hasSerializableTx: false,
      hasOptimisticVersionWhere: false,
    })
  })

  test("k4: resolves 2-hop and 3-hop throwing helpers with least fixed point and findUniqueOrThrow", async () => {
    const { sf, fn } = await parseFn(
      "spend",
      `import type { PrismaClient } from "@prisma/client"
function fail(msg: string): never { throw new Error(msg) }
function ensure(ok: boolean, msg: string): void { if (!ok) fail(msg) }
function ensureFunds(bal: number, amt: number): void { ensure(bal >= amt, "Insufficient") }
function checkAccount(bal: number, amt: number): void { ensureFunds(bal, amt) }
export async function spend(prisma: PrismaClient, userId: string, amount: number): Promise<void> {
  const w = await prisma.wallet.findUniqueOrThrow({ where: { id: userId } })
  checkAccount(w.balance, amount)
  await prisma.wallet.update({ where: { id: userId }, data: { balance: w.balance - amount } })
}`
    )
    const m = await findToctouMatch(ts, sf, fn, isCtrl)
    expect(m).toBeDefined()
    expect(m!.field).toBe("balance")
    expect(m!.guardMode).toBe("Unguarded")
    expect(m!.facts).toMatchObject({
      readField: "balance",
      checkOp: ">=",
      checkRhs: { kind: "param", name: "amount" },
      checkNegated: false,
      writeOp: "sub",
      writeOperand: { kind: "param", name: "amount" },
    })
  })

  test("rejects comment FOR UPDATE, balance >= 0, unreachable SET SERIALIZABLE, and version >= 0", async () => {
    const commentLock = await parseFn(
      "w1",
      `export async function w1(db: any, id: string, amount: number) {
  const acc = await db.query("SELECT balance FROM accounts WHERE id = $1" /* FOR UPDATE */, [id])
  if (acc.balance < amount) throw new Error("low")
  await db.query("UPDATE accounts SET balance = balance - $1 WHERE id = $2", [amount, id])
}`
    )
    const m1 = await findToctouMatch(ts, commentLock.sf, commentLock.fn, isCtrl)
    expect(m1?.guardMode).toBe("Unguarded")
    expect(m1?.facts.hasRowLockSqlLiteral).toBe(false)

    const zeroGuard = await parseFn(
      "w2",
      `export async function w2(db: any, id: string, amount: number) {
  const acc = await db.query("SELECT balance FROM accounts WHERE id = $1", [id])
  if (acc.balance < amount) throw new Error("low")
  await db.query("UPDATE accounts SET balance = balance - $1 WHERE id = $2 AND balance >= 0", [amount, id])
}`
    )
    const m2 = await findToctouMatch(ts, zeroGuard.sf, zeroGuard.fn, isCtrl)
    expect(m2?.guardMode).toBe("Unguarded")
    expect(m2?.facts.whereGuard).toEqual({ op: ">=", rhsKind: "literal", rhsValue: 0 })

    const unreachableSer = await parseFn(
      "w3",
      `export async function w3(db: any, id: string, amount: number) {
  if (false) await db.query("SET TRANSACTION ISOLATION LEVEL SERIALIZABLE")
  const acc = await db.query("SELECT balance FROM accounts WHERE id = $1", [id])
  if (acc.balance < amount) throw new Error("low")
  await db.query("UPDATE accounts SET balance = balance - $1 WHERE id = $2", [amount, id])
}`
    )
    const m3 = await findToctouMatch(ts, unreachableSer.sf, unreachableSer.fn, isCtrl)
    expect(m3?.guardMode).toBe("Unguarded")
    expect(m3?.facts.hasSerializableTx).toBe(false)

    const weakVer = await parseFn(
      "w4",
      `export async function w4(prisma: any, id: string, amount: number) {
  const w = await prisma.wallet.findUnique({ where: { id } })
  if (!w || w.balance < amount) throw new Error("low")
  await prisma.wallet.updateMany({ where: { id, version: { gte: 0 } }, data: { balance: w.balance - amount } })
}`
    )
    const m4 = await findToctouMatch(ts, weakVer.sf, weakVer.fn, isCtrl)
    expect(m4?.guardMode).toBe("Unguarded")
    expect(m4?.facts.hasOptimisticVersionWhere).toBe(false)
  })

  test("final pass: SQL comments, FOR UPDATE tx scope, CAS checks, Drizzle/rows/helper reads, placeholders, webhooks, and unmodeled fail-closed", async () => {
    const sqlCommentInside = await parseFn(
      "c1",
      `export async function c1(db: any, id: string, amount: number) {
  await db.query("BEGIN")
  const acc = await db.query("SELECT balance FROM accounts WHERE id = $1 -- FOR UPDATE\\n", [id])
  if (acc.balance < amount) throw new Error("low")
  await db.query("UPDATE accounts SET balance = balance - $1 /* , version = version + 1 */ WHERE id = $2 /* AND balance >= $1 AND version = $3 */", [amount, id, acc.version])
}`
    )
    const mc1 = await findToctouMatch(ts, sqlCommentInside.sf, sqlCommentInside.fn, isCtrl)
    expect(mc1?.guardMode).toBe("Unguarded")
    expect(mc1?.facts.hasRowLockSqlLiteral).toBe(false)
    expect(mc1?.facts.hasOptimisticVersionWhere).toBe(false)
    expect(mc1?.facts.whereGuard).toBeUndefined()

    const lockNoTx = await parseFn(
      "c2",
      `export async function c2(db: any, id: string, amount: number) {
  const acc = await db.query("SELECT balance FROM accounts WHERE id = $1 FOR UPDATE", [id])
  if (acc.balance < amount) throw new Error("low")
  await db.query("UPDATE accounts SET balance = balance - $1 WHERE id = $2", [amount, id])
}`
    )
    expect((await findToctouMatch(ts, lockNoTx.sf, lockNoTx.fn, isCtrl))?.facts.hasRowLockSqlLiteral).toBe(false)

    const lockInTx = await parseFn(
      "c3",
      `export async function c3(db: any, id: string, amount: number) {
  await db.query("BEGIN")
  const res = await db.query("SELECT balance FROM accounts WHERE id = $1 FOR UPDATE", [id])
  const acc = res.rows[0]
  if (acc.balance < amount) throw new Error("low")
  await db.query("UPDATE accounts SET balance = balance - $1 WHERE id = $2", [amount, id])
}`
    )
    const mc3 = await findToctouMatch(ts, lockInTx.sf, lockInTx.fn, isCtrl)
    expect(mc3?.guardMode).toBe("RowLockForUpdate")
    expect(mc3?.facts.hasRowLockSqlLiteral).toBe(true)
    // The client is `any`. SQLite has no row locks, so the lock cannot support a proof.
    expect(mc3?.unmodeled.join()).toContain("row lock FOR UPDATE can have another meaning in the unresolved client dialect")

    const casBad = await parseFn(
      "c4",
      `export async function c4(db: any, id: string, amount: number) {
  const w = await db.query("SELECT balance, version FROM wallets WHERE id = $1", [id])
  if (w.balance < amount) throw new Error("low")
  await db.query("UPDATE wallets SET balance = balance - $1, version = version + 0 WHERE id = $2 AND version = version", [amount, id])
}`
    )
    expect((await findToctouMatch(ts, casBad.sf, casBad.fn, isCtrl))?.facts.hasOptimisticVersionWhere).toBe(false)

    const casGood = await parseFn(
      "c5",
      `export async function c5(db: any, id: string, amount: number) {
  const w = await db.query("SELECT balance, version FROM wallets WHERE id = $1", [id])
  if (w.balance < amount) throw new Error("low")
  await db.query("UPDATE wallets SET balance = balance - $1, version = version + 1 WHERE id = $2 AND version = $3", [amount, id, w.version])
}`
    )
    expect((await findToctouMatch(ts, casGood.sf, casGood.fn, isCtrl))?.guardMode).toBe("OptimisticVersion")

    const drizzleCase = await parseFn(
      "c6",
      `export async function c6(db: any, wallets: any, id: string, amount: number, eq: any, and: any, gte: any, sql: any) {
  const [w] = await db.select().from(wallets).where(eq(wallets.id, id))
  if (!w || w.balance < amount) throw new Error("low")
  await db.update(wallets).set({ balance: sql\`\${wallets.balance} - \${amount}\` }).where(and(eq(wallets.id, id), gte(wallets.balance, amount)))
}`
    )
    expect((await findToctouMatch(ts, drizzleCase.sf, drizzleCase.fn, isCtrl))?.guardMode).toBe("AtomicConditional")

    const mismatchArg = await parseFn(
      "c7",
      `export async function c7(db: any, id: string, amount: number, other: number) {
  const w = await db.query("SELECT balance FROM wallets WHERE id = $1", [id])
  if (w.balance < amount) throw new Error("low")
  await db.query("UPDATE wallets SET balance = balance - $1 WHERE id = $2 AND balance >= $3", [amount, id, other])
}`
    )
    expect((await findToctouMatch(ts, mismatchArg.sf, mismatchArg.fn, isCtrl))?.guardMode).toBe("Unguarded")

    const repoCode = `import type { PrismaClient } from "@prisma/client"
export async function loadWallet(prisma: PrismaClient, id: string) {
  return prisma.wallet.findUnique({ where: { id } })
}`
    const svcCode = `import type { PrismaClient } from "@prisma/client"
import { loadWallet } from "./repo"
export async function spendViaHelper(prisma: PrismaClient, id: string, amount: number) {
  const w = await loadWallet(prisma, id)
  if (!w || w.balance < amount) throw new Error("low")
  await prisma.wallet.update({ where: { id }, data: { balance: { decrement: amount } } })
}`
    const unmodCode = `import type { PrismaClient } from "@prisma/client"
export async function spendWithEval(prisma: PrismaClient, id: string, amount: number) {
  const w = await prisma.wallet.findUnique({ where: { id } })
  eval("1")
  if (!w || w.balance < amount) throw new Error("low")
  await prisma.wallet.update({ where: { id }, data: { balance: { decrement: amount } } })
}`
    const hookBadKey = `import type { Pool } from "pg"
export async function handleWebhookTypeSql(pool: Pool, event: { id: string; type: string }) {
  const ins = await pool.query("INSERT INTO processed_events (id) VALUES ($1) ON CONFLICT DO NOTHING", [event.type])
  if (ins.rowCount === 0) return
  await pool.query("UPDATE orders SET paid = true")
}
export async function handleWebhookCommentOnConflict(pool: Pool, event: { id: string }) {
  const ins = await pool.query("INSERT INTO processed_events (id) VALUES ($1) -- ON CONFLICT DO NOTHING", [event.id])
  if (ins.rowCount === 0) return
  await pool.query("UPDATE orders SET paid = true")
}
export async function handleWebhookTypePrisma(prisma: any, event: { id: string; type: string }) {
  const seen = await prisma.processedEvent.findUnique({ where: { id: event.type } })
  if (seen) return
  await prisma.processedEvent.create({ data: { id: event.type } })
  await prisma.order.create({ data: { status: "paid" } })
}`
    const out = await dbFrameworkPlugin.verify({
      codeFiles: [
        { path: "src/repo.ts", code: repoCode },
        { path: "src/svc.ts", code: svcCode },
        { path: "src/unmod.ts", code: unmodCode },
        { path: "src/hooks.ts", code: hookBadKey },
      ],
      tsxFiles: [],
      allProjectPaths: ["src/repo.ts", "src/svc.ts", "src/unmod.ts", "src/hooks.ts"],
      timeoutMs: 15_000,
    })
    expect(out.findings.some((f) => f.location.startsWith("src/svc.ts") && f.code === "db/toctou-double-spend" && f.severity === "error")).toBe(true)
    expect(out.findings.some((f) => f.location.startsWith("src/unmod.ts") && f.code === "db/toctou-double-spend" && f.severity === "inconclusive")).toBe(true)
    expect(out.proved.some((p) => p.ruleId === "db/toctou-double-spend")).toBe(false)
    expect(out.findings.filter((f) => f.location.startsWith("src/hooks.ts") && f.code === "db/webhook-non-idempotent").length).toBe(3)
  }, 45_000)
})
