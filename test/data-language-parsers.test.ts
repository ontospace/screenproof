// Prisma schemas and SQL text go through the Prisma engine and the PostgreSQL parser. Each failing case has a safe pair.
import { forEachChildAsync } from "../src/lang/ts/async"
import { beforeAll, describe, expect, test } from "bun:test"
import { dbFrameworkPlugin } from "../src/frameworks/db/plugin"
import { lowerSql, type SqlStatement } from "../src/frameworks/db/sql-ir"
import { dialectOf } from "../src/frameworks/db/sql-dialect"
import { createDataflowProgram } from "../src/verify/ts-dataflow"
import * as ts from "../src/lang/ts"
import { prismaFrameworkPlugin } from "../src/frameworks/prisma/plugin"
import { loadPrismaSchemaFromContext, lookupPrismaModel } from "../src/frameworks/prisma/schema"
import type { FrameworkPlugin } from "../src/frameworks/types"
import { loadSqlParser, parseSql } from "../src/lang/sql/parser"

const RUN_MS = 60_000
const TOCTOU = "db/toctou-double-spend"
const WEBHOOK = "db/webhook-non-idempotent"
const TENANT = "prisma/tenant-scope-missing"

const check = async (plugin: FrameworkPlugin, rule: string, files: Readonly<Record<string, string>>) => {
  const codeFiles = Object.entries(files).map(([path, code]) => ({ path, code }))
  return plugin.verify({ codeFiles, tsxFiles: [], allProjectPaths: Object.keys(files), enabledRuleIds: new Set([rule]), timeoutMs: 20_000 })
}
const findingIn = (out: Awaited<ReturnType<typeof check>>, file: string) => out.findings.find((finding) => finding.location.startsWith(file))

const statement = (sql: string): SqlStatement => {
  const lowering = lowerSql({ sql, dialect: "postgresql" })
  if (lowering.status !== "statement") throw new Error(JSON.stringify(lowering))
  return lowering.statement
}

const spend = (read: string, write: string, driver = "pg") => `import type { PoolClient } from "${driver}"
export async function debit(client: PoolClient, id: string, charge: number) {
  await client.query("BEGIN")
  const result = await client.query(${JSON.stringify(read)}, [id])
  const wallet = result.rows[0]
  if (wallet.balance < charge) return
  await client.query(${JSON.stringify(write)}, [charge, id])
  await client.query("COMMIT")
}`
const READ = "SELECT balance FROM wallet WHERE id = $1"
const WRITE = "UPDATE wallet SET balance = balance - $1 WHERE id = $2"

beforeAll(loadSqlParser)

describe("PostgreSQL text", () => {
  test("keywords and placeholders inside literals, identifiers and comments have no effect", () => {
    expect(statement(`SELECT id FROM notes WHERE body = 'FOR UPDATE ?' AND id = ? -- FOR UPDATE ?`)).toEqual({
      kind: "select",
      table: { name: "notes" },
      fields: [{ kind: "column", path: ["id"] }],
      where: {
        kind: "and",
        left: { kind: "compare", op: "=", left: { kind: "column", path: ["body"] }, right: { kind: "string", value: "FOR UPDATE ?" } },
        right: { kind: "compare", op: "=", left: { kind: "column", path: ["id"] }, right: { kind: "parameter", index: 0 } },
      },
      lock: false,
    })
    // Multi-byte text before a placeholder: scanner offsets count bytes.
    expect(statement("SELECT id FROM notes WHERE body='é' AND id=?")).toMatchObject({ where: { right: { right: { kind: "parameter", index: 0 } } } })
  })

  test("zero, false, large and unsafe constants keep their value", () => {
    expect(statement("UPDATE t SET a = 0, b = false, c = '', d = 3000000000, e = -3")).toMatchObject({
      assignments: new Map<string, unknown>([
        ["a", { kind: "integer", value: 0 }],
        ["b", { kind: "boolean", value: false }],
        ["c", { kind: "string", value: "" }],
        ["d", { kind: "integer", value: 3_000_000_000 }],
        ["e", { kind: "integer", value: -3 }],
      ]),
    })
    for (const value of ["1.5", "9007199254740993"]) expect(lowerSql({ sql: `UPDATE t SET a = ${value}`, dialect: "postgresql" }).status).toBe("unsupported")
  })

  test("clauses without a model are unsupported, and their writes stay visible", () => {
    for (const sql of [
      "SELECT a FROM t FOR UPDATE SKIP LOCKED",
      "SELECT a FROM t FOR UPDATE NOWAIT",
      "SELECT a FROM t FOR SHARE",
      "SELECT a FROM ONLY t",
      "SELECT a FROM t, u",
      "SELECT a FROM t LIMIT 1",
      "COMMIT AND CHAIN",
      "SAVEPOINT s",
      "BEGIN; COMMIT",
      "UPDATE t SET a = 1 FROM u",
      "INSERT INTO t (a) VALUES (1) ON CONFLICT ON CONSTRAINT k DO NOTHING",
      "INSERT INTO t (a) VALUES (1) ON CONFLICT (a) WHERE b DO NOTHING",
      "SELECT a FROM t WHERE a = $1::int",
    ])
      expect([sql, lowerSql({ sql, dialect: "postgresql" }).status]).toEqual([sql, "unsupported"])
    expect(lowerSql({ sql: "WITH spent AS (UPDATE t SET a = a - $1 RETURNING a) SELECT a FROM spent" })).toMatchObject({
      status: "unsupported",
      writes: [{ kind: "update", table: { name: "t" } }],
    })
  })

  test("a template substitution inside a literal or next to a digit is not a parameter", () => {
    expect(lowerSql({ sql: "SELECT a FROM t WHERE b = $1", holes: 1 }).status).toBe("statement")
    expect(lowerSql({ sql: "SELECT a FROM t WHERE b = '$1'", holes: 1 }).status).toBe("unparsed")
    expect(lowerSql({ sql: "SELECT a FROM t WHERE b = $10", holes: 1 }).status).toBe("unparsed")
    expect(parseSql("SELECT '").ok).toBe(false)
  })

  test(
    "only a real row lock proves a read-check-write; literals, CTEs and other dialects do not",
    async () => {
      const out = await check(dbFrameworkPlugin, TOCTOU, {
        "safe.ts": spend(`${READ} FOR UPDATE`, WRITE),
        "literal.ts": spend(`${READ} AND note <> 'FOR UPDATE'`, WRITE),
        "cte.ts": spend(`WITH held AS (${READ} FOR UPDATE) SELECT balance FROM held`, WRITE),
        "mysql.ts": spend("SELECT balance FROM `wallet` WHERE id = ? FOR UPDATE", "UPDATE `wallet` SET balance = balance - ? WHERE id = ?", "mysql2"),
        "question.ts": spend("SELECT balance FROM wallet WHERE id = ? FOR UPDATE", "UPDATE wallet SET balance = balance - ? WHERE id = ?", "mysql2"),
      })
      expect(out.proved.map((claim) => [claim.file, claim.level]).sort()).toEqual([
        ["question.ts", "smt-proved"],
        ["safe.ts", "smt-proved"],
      ])
      expect(findingIn(out, "literal.ts")).toMatchObject({ severity: "error", level: "smt-proved" })
      expect(findingIn(out, "cte.ts")).toMatchObject({ severity: "inconclusive" })
      expect(findingIn(out, "cte.ts")?.message).toContain("unsupported SQL SELECT withClause")
      expect(findingIn(out, "mysql.ts")).toMatchObject({ severity: "inconclusive" })
      expect(findingIn(out, "mysql.ts")?.message).toContain("PostgreSQL parser rejects the SQL text")
    },
    RUN_MS
  )

  test(
    "ON CONFLICT DO NOTHING makes a webhook idempotent; DO UPDATE and rejected text stay inconclusive",
    async () => {
      const hook = (insert: string) => `import type { PoolClient } from "pg"
export async function handleWebhook(client: PoolClient, event: { id: string; amount: number }) {
  await client.query("BEGIN")
  const seen = await client.query(${JSON.stringify(insert)}, [event.id])
  if (seen.rows.length === 0) { await client.query("ROLLBACK"); return }
  await client.query("UPDATE totals SET amount = amount + $1 WHERE id = 1", [event.amount])
  await client.query("COMMIT")
}`
      const out = await check(dbFrameworkPlugin, WEBHOOK, {
        "safe.ts": hook("INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT (event_id) DO NOTHING RETURNING event_id"),
        "update.ts": hook("INSERT INTO processed_events (event_id) VALUES ($1) ON CONFLICT (event_id) DO UPDATE SET event_id = $1 RETURNING event_id"),
        "mysql.ts": hook("INSERT IGNORE INTO processed_events (event_id) VALUES (?)"),
      })
      expect(out.proved.map((claim) => [claim.file, claim.level])).toEqual([["safe.ts", "smt-proved"]])
      expect(findingIn(out, "update.ts")).toMatchObject({ severity: "inconclusive" })
      expect(findingIn(out, "update.ts")?.message).toContain("unsupported SQL ON CONFLICT")
      expect(findingIn(out, "mysql.ts")).toMatchObject({ severity: "inconclusive" })
      expect(findingIn(out, "mysql.ts")?.message).toContain("PostgreSQL parser rejects the SQL text")
    },
    RUN_MS
  )
})

const DATASOURCE = `datasource db {
  provider = "postgresql"
  url      = env("DATABASE_URL")
}
`
const INVOICE = `model Invoice {
  id       String @id @default(cuid())
  tenantId String
  number   Int
  @@unique([tenantId, number], name: "byNumber", map: "invoice_number_key")
}
`
const service = (where: string) => `import type { PrismaClient } from "@prisma/client"
export async function rename(prisma: PrismaClient, tenantId: string, id: string, number: number) {
  await prisma.invoice.update({ where: ${where}, data: { number } })
}`
const BY_NUMBER = "{ byNumber: { tenantId, number } }"
const load = (files: Readonly<Record<string, string>>) =>
  loadPrismaSchemaFromContext({ codeFiles: Object.entries(files).map(([path, code]) => ({ path, code })), tsxFiles: [], allProjectPaths: Object.keys(files) })

describe("Prisma schemas", () => {
  test(
    "a multi-file schema gives tenant facts and a named composite key",
    async () => {
      const files = { "prisma/schema/base.prisma": DATASOURCE, "prisma/schema/models/invoice.prisma": INVOICE }
      const loaded = await load(files)
      if (loaded.status !== "valid") throw new Error(JSON.stringify(loaded))
      expect(loaded.schema.provider).toBe("postgresql")
      expect(lookupPrismaModel(loaded.schema, "invoice")).toMatchObject({
        uniqueFields: ["id"],
        generatedUniqueFields: ["id"],
        compositeUniques: [{ name: "byNumber", fields: ["tenantId", "number"] }],
        tenantFields: ["tenantId"],
      })
      const out = await check(prismaFrameworkPlugin, TENANT, { ...files, "safe.ts": service(BY_NUMBER), "unsafe.ts": service("{ id }") })
      expect(out.proved.map((claim) => [claim.file, claim.level])).toEqual([["safe.ts", "smt-proved"]])
      expect(out.findings).toEqual([expect.objectContaining({ code: TENANT, severity: "error", level: "smt-proved" })])
      expect(findingIn(out, "unsafe.ts")).toBeDefined()
    },
    RUN_MS
  )

  test("an invalid schema gives the validator message and position, never an empty model", async () => {
    const cases: readonly (readonly [string, string, string])[] = [
      [`${DATASOURCE}model Invoice { id String @id }\n`, "prisma/schema.prisma:5", "This line is invalid"],
      [DATASOURCE.replace("postgresql", "oracle") + INVOICE, "prisma/schema.prisma:2", "Datasource provider not known"],
      [`// é 😀\n${DATASOURCE}${INVOICE.replace("Int", "Missing")}`, "prisma/schema.prisma:9", "Missing"],
    ]
    for (const [schema, location, message] of cases) {
      const out = await check(prismaFrameworkPlugin, TENANT, { "prisma/schema.prisma": schema, "safe.ts": service(BY_NUMBER) })
      expect(out.proved).toEqual([])
      expect(out.findings).toEqual([expect.objectContaining({ code: TENANT, severity: "inconclusive", level: "unverified", location, message: expect.stringContaining(message) })])
      expect([...out.coveredRuleIds]).toEqual([TENANT])
    }
  })

  test("an invalid schema does not block the transaction rule, which reads no schema facts", async () => {
    const code = `import type { PrismaClient } from "@prisma/client"
export async function run(prisma: PrismaClient, id: string) {
  await prisma.$transaction(async (tx) => { await prisma.invoice.delete({ where: { id } }) })
}`
    const out = await check(prismaFrameworkPlugin, "prisma/tx-client-escape", { "schema.prisma": "model X {", "a.ts": code })
    expect(out.findings).toEqual([expect.objectContaining({ code: "prisma/tx-client-escape", severity: "error", level: "smt-proved" })])
  })

  test("separate schemas in one project stay separate, and only shared keys survive a name clash", async () => {
    const loaded = await load({
      "apps/a/prisma/schema.prisma": DATASOURCE + INVOICE,
      "apps/b/prisma/schema.prisma": DATASOURCE + INVOICE.replace(/ {2}@@unique.*\n/, ""),
      "apps/b/prisma/extra.prisma": "model Extra {\n  id Int @id\n}\n",
    })
    if (loaded.status !== "valid") throw new Error(JSON.stringify(loaded))
    expect(lookupPrismaModel(loaded.schema, "invoice")).toMatchObject({ uniqueFields: ["id"], compositeUniques: [], tenantFields: ["tenantId"] })
    expect(lookupPrismaModel(loaded.schema, "extra")?.fields).toEqual(["id"])
  })
})

const spendWith = (imports: string, type: string, read: string, write: string, begin: readonly string[] = ["BEGIN"]) =>
  spend(read, write)
    .replace('import type { PoolClient } from "pg"', imports)
    .replace("client: PoolClient", `client: ${type}`)
    .replace('await client.query("BEGIN")', begin.map((sql) => `await client.query(${JSON.stringify(sql)})`).join("\n  "))

describe("SQL dialect of the client", () => {
  const PG = 'import type { PoolClient } from "pg"'
  const MYSQL = 'import type { PoolConnection } from "mysql2/promise"'
  const SQLITE = 'import type { Database } from "better-sqlite3"'
  const GUARDED = "UPDATE wallet SET balance = balance - $1 WHERE id = $2 AND balance >= $1"

  test(
    "the same query keeps its verdict with pg and is inconclusive when another dialect can read it differently",
    async () => {
      const quotedRead = 'SELECT balance FROM wallet WHERE id = $1 AND "state" = 1 FOR UPDATE'
      const serializable = ["BEGIN", "SET TRANSACTION ISOLATION LEVEL SERIALIZABLE"]
      const pair = (name: string, read: string, write: string, begin?: readonly string[]) => ({
        [`${name}-pg.ts`]: spendWith(PG, "PoolClient", read, write, begin),
        [`${name}-mysql.ts`]: spendWith(MYSQL, "PoolConnection", read, write, begin),
        [`${name}-none.ts`]: spendWith(`${PG}\ndeclare const other: unknown`, "any", read, write, begin),
      })
      const out = await check(dbFrameworkPlugin, TOCTOU, {
        ...pair("quoted", quotedRead, WRITE),
        ...pair("text", `${READ} AND state = 'open' FOR UPDATE`, WRITE),
        ...pair("serializable", READ, WRITE, serializable),
        ...pair("plain", READ, GUARDED),
        "lock-mysql.ts": spendWith(MYSQL, "PoolConnection", `${READ} FOR UPDATE`, WRITE),
        "lock-none.ts": spendWith(`${PG}\ndeclare const other: unknown`, "any", `${READ} FOR UPDATE`, WRITE),
        "lock-sqlite.ts": spendWith(SQLITE, "Database", `${READ} FOR UPDATE`, WRITE),
        "race-pg.ts": spendWith(PG, "PoolClient", READ, WRITE),
        "race-mysql.ts": spendWith(MYSQL, "PoolConnection", READ, WRITE),
        "race-sqlite.ts": spendWith(SQLITE, "Database", READ, WRITE),
      })
      expect(out.proved.map((claim) => claim.file).sort()).toEqual([
        "lock-mysql.ts",
        "plain-mysql.ts",
        "plain-none.ts",
        "plain-pg.ts",
        "quoted-pg.ts",
        "serializable-pg.ts",
        "text-pg.ts",
      ])
      for (const file of ["race-pg.ts", "race-mysql.ts"]) expect([file, findingIn(out, file)]).toMatchObject([file, { severity: "error", level: "smt-proved" }])
      for (const [file, construct] of [
        ["quoted-mysql.ts", 'double-quoted token "state" can have another meaning in MySQL'],
        ["quoted-none.ts", 'double-quoted token "state" can have another meaning in the unresolved client dialect'],
        ["text-mysql.ts", "text literal can have another meaning in MySQL"],
        ["text-none.ts", "text literal"],
        ["serializable-mysql.ts", "SET TRANSACTION isolation level can have another meaning in MySQL"],
        ["serializable-none.ts", "SET TRANSACTION isolation level"],
        ["lock-sqlite.ts", "row lock FOR UPDATE can have another meaning in SQLite"],
        ["lock-none.ts", "row lock FOR UPDATE"],
        ["race-sqlite.ts", "SQLite transactions are serializable"],
      ] as const) {
        expect([file, findingIn(out, file)?.severity]).toEqual([file, "inconclusive"])
        expect(findingIn(out, file)?.message).toContain(construct)
      }
    },
    RUN_MS
  )

  test(
    "a caught duplicate key aborts the webhook transaction in PostgreSQL only",
    async () => {
      const hook = `import type { PrismaClient } from "@prisma/client"
export async function handleWebhook(prisma: PrismaClient, event: { id: string; amount: number }) {
  await prisma.$transaction(async (tx) => {
    if (await tx.processedEvent.findUnique({ where: { eventId: event.id } })) return
    try { await tx.processedEvent.create({ data: { eventId: event.id } }) } catch { }
    await tx.totals.update({ where: { id: 1 }, data: { amount: { increment: event.amount } } })
  })
}`
      const model = "model ProcessedEvent {\n  eventId String @id\n}\nmodel Totals {\n  id Int @id\n  amount Int\n}\n"
      const run = async (provider?: string) =>
        check(dbFrameworkPlugin, WEBHOOK, {
          "hook.ts": hook,
          ...(provider !== undefined ? { "schema.prisma": `datasource db {\n  provider = "${provider}"\n}\n${model}` } : {}),
        })
      const [pg, mysql, none] = [await run("postgresql"), await run("mysql"), await run()]
      expect(pg.proved).toEqual([expect.objectContaining({ ruleId: WEBHOOK, level: "smt-proved" })])
      expect(mysql.proved).toEqual([])
      expect(mysql.findings).toEqual([expect.objectContaining({ code: WEBHOOK, severity: "error", level: "smt-proved" })])
      expect(none.findings).toEqual([expect.objectContaining({ severity: "inconclusive", message: expect.stringContaining("the client dialect is unresolved") })])
    },
    RUN_MS
  )

  test("each ambiguous construct is named, and the other dialects keep their own constructs", () => {
    const reason = (sql: string, dialect: "mysql" | "sqlite") => {
      const lowering = lowerSql({ sql, dialect })
      return lowering.status === "unsupported" && lowering.ambiguous === true ? lowering.reason : lowering.status
    }
    expect(reason("SELECT a FROM t WHERE a = b || c", "mysql")).toContain("operator ||")
    expect(reason("UPDATE t SET a = a - 1, b = a", "mysql")).toContain("SET item that reads an assigned column")
    expect(reason("UPDATE t SET a = a - 1, b = a", "sqlite")).toBe("statement")
    expect(reason("UPDATE t SET a = a - 1, b = b + 1", "mysql")).toBe("statement")
    expect(reason("SELECT a FROM t /*! FOR UPDATE */", "mysql")).toContain("executable comment")
    expect(reason("SELECT a FROM t WHERE b = 'x'", "sqlite")).toBe("statement")
    // The quoted text is inside a literal, so there is no quoted identifier.
    expect(reason(`SELECT a FROM t WHERE b = '"1" ||'`, "sqlite")).toBe("statement")
  })

  test("the dialect comes from the resolved binding, not from names", async () => {
    const files = [
      { path: "db.ts", code: 'import { createPool } from "mysql2/promise"\nimport { Pool as P } from "pg"\nexport const pg = createPool({})\nexport const mysql = new P()' },
      {
        path: "use.ts",
        code: `import { pg as a, mysql } from "./db"
import { drizzle } from "drizzle-orm/better-sqlite3"
import type { PrismaClient } from "@prisma/client"
const lite = drizzle("x")
class Repo { constructor(private readonly pool: typeof mysql) {} run() { return this.pool.query("3") } }
export async function f(prisma: PrismaClient, pg: unknown) {
  await a.query("0"); const c = await mysql.connect(); await c.query("1")
  await lite.transaction(async (tx) => { await tx.execute("2") })
  await prisma.$queryRaw\`4\`; await pg.query("5"); let d = mysql; await d.query("6")
}`,
      },
    ]
    const prog = await createDataflowProgram(ts, files)
    const out: Record<string, string> = {}
    const visit = async (node: ts.Node): Promise<void> => {
      const text = ts.isCallExpression(node) ? node.arguments[0] : ts.isTaggedTemplateExpression(node) ? node.template : undefined
      if (text !== undefined && ts.isStringLiteralLike(text) && /^\d$/.test(text.text)) out[text.text] = await dialectOf(prog, node)
      await forEachChildAsync(node, visit)
    }
    await visit(prog.getSourceFile("use.ts")!)
    expect(out).toEqual({ "0": "mysql", "1": "postgresql", "2": "sqlite", "3": "postgresql", "4": "unresolved", "5": "unresolved", "6": "unresolved" })
  })
})
