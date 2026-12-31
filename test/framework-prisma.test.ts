// lemmascript-exempt(test-harness): Tests Prisma schema parsing, AST extraction, batched Bayleaf verification, and PrismaKernel vacuity/soundness.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import ts from "typescript"
import { extractPrismaObligationsFromCodeFile, PRISMA_RULE_IDS } from "../src/frameworks/prisma/extract"
import { prismaFrameworkPlugin } from "../src/frameworks/prisma/plugin"
import { isTenantCompositeKey, loadPrismaSchemaFromContext, lookupPrismaModel, parsePrismaSchemaText } from "../src/frameworks/prisma/schema"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/prisma/PrismaKernel.dfy")
const SCHEMA_PATH = resolve(REPO_ROOT, "example-bugs/prisma/schema.prisma")
const TX_ESCAPE_PATH = resolve(REPO_ROOT, "example-bugs/prisma/TxClientEscape.ts")
const UNSCOPED_PATH = resolve(REPO_ROOT, "example-bugs/prisma/UnscopedTenantDelete.ts")

const hasRawSolverNoise = (text: string): boolean => /\bDafnyDt!|\bpoly!/.test(text)

const makeProject = (files: Readonly<Record<string, string>>) => ({
  rootDir: "/app",
  files: Object.keys(files),
  readFile: (relPath: string) => files[relPath],
})

describe("Prisma ORM framework plugin", () => {
  let registeredByTest = false
  beforeAll(() => {
    registeredByTest = getFrameworkPlugin(prismaFrameworkPlugin.id) === undefined
    if (registeredByTest) registerFrameworkPlugin(prismaFrameworkPlugin)
  })

  afterAll(() => {
    if (registeredByTest) unregisterFrameworkPlugin(prismaFrameworkPlugin.id)
  })

  test("PrismaKernel.dfy passes static Dafny vacuity guard", () => {
    const source = readFileSync(KERNEL_PATH, "utf8")
    const vacuity = checkDafnyVacuity(source)
    expect(vacuity.vacuous).toBe(false)
    expect(vacuity.reasons).toEqual([])
    expect(vacuity.assertionCount).toBeGreaterThanOrEqual(15)
  })

  test("cue returns false quickly on non-Prisma files and true for Prisma usage or schema.prisma", () => {
    const start = performance.now()
    const noCue = prismaFrameworkPlugin.cue({
      codeFiles: [{ path: "src/App.tsx", code: 'import { useState } from "react"\nexport const App = () => null' }],
      tsxFiles: [],
      allProjectPaths: ["src/App.tsx"],
    })
    expect(noCue).toBe(false)
    expect(performance.now() - start).toBeLessThan(10)

    expect(
      prismaFrameworkPlugin.cue({
        codeFiles: [{ path: "src/users.ts", code: 'import type { PrismaClient } from "@prisma/client"' }],
        tsxFiles: [],
        allProjectPaths: ["src/users.ts"],
      })
    ).toBe(true)

    expect(
      prismaFrameworkPlugin.cue({
        codeFiles: [],
        tsxFiles: [],
        allProjectPaths: ["prisma/schema.prisma"],
      })
    ).toBe(true)
  })

  test("schema parser extracts delegates, uniques, composites, tenant fields, sensitive fields, and multi-file schemas", () => {
    const single = parsePrismaSchemaText(readFileSync(SCHEMA_PATH, "utf8"), "example-bugs/prisma/schema.prisma")
    const user = lookupPrismaModel(single, "user")
    expect(user?.modelName).toBe("User")
    expect(user?.uniqueFields).toEqual(["email"])
    expect(user?.sensitiveFields).toEqual(["passwordHash", "refreshToken"])
    expect(user?.tenantFields).toEqual([])

    const invoice = lookupPrismaModel(single, "invoice")
    expect(invoice?.tenantFields).toEqual(["organizationId"])
    expect(invoice?.compositeUniques).toEqual([{ name: "organizationId_slug", fields: ["organizationId", "slug"] }])
    expect(invoice !== undefined && isTenantCompositeKey(invoice, "organizationId_slug")).toBe(true)

    const multi = loadPrismaSchemaFromContext({
      project: makeProject({
        "prisma/schema/user.prisma": 'model ApiKey { id String @id\n workspaceId String\n secret String\n @@unique([workspaceId, id], name: "byWorkspaceId") }',
        "prisma/schema/invoice.prisma": "model BillingEntry { id String @id\n tenantId String\n total Int }",
      }),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["prisma/schema/user.prisma", "prisma/schema/invoice.prisma"],
    })
    const apiKey = lookupPrismaModel(multi, "apiKey")
    expect(apiKey?.tenantFields).toEqual(["workspaceId"])
    expect(apiKey?.sensitiveFields).toEqual(["secret"])
    expect(apiKey !== undefined && isTenantCompositeKey(apiKey, "byWorkspaceId")).toBe(true)
    expect(lookupPrismaModel(multi, "billingEntry")?.tenantFields).toEqual(["tenantId"])
  })

  test("rule 1: prisma/tx-client-escape catches outer client aliases and arbitrary tx params, ignores unrelated nested functions", () => {
    const bad = [
      'import type { PrismaClient } from "@prisma/client"',
      "async function run(db: PrismaClient, id: string) {",
      "  await db.$transaction(async (trx) => {",
      "    await trx.order.create({ data: { id } })",
      "    await db.auditLog.create({ data: { id } })",
      "    const unrelated = () => { return db.event.create({ data: { id } }) }",
      "    void unrelated",
      "  })",
      "}",
      "class Repo {",
      "  constructor(private prisma: PrismaClient) {}",
      "  async save(id: string) {",
      "    await this.prisma.$transaction(async (t) => {",
      "      await t.order.update({ where: { id }, data: { status: 'ok' } })",
      "      await this.prisma.user.update({ where: { id }, data: { seen: true } })",
      "    })",
      "  }",
      "}",
    ].join("\n")
    const obs = extractPrismaObligationsFromCodeFile(ts, undefined, "tx-bad.ts", bad, undefined).filter((o) => o.ruleId === "prisma/tx-client-escape")
    const bugs = obs.filter((o) => !o.safe)
    expect(bugs.length).toBe(2)
    expect(bugs.some((b) => b.subject === "db.auditLog.create")).toBe(true)
    expect(bugs.some((b) => b.subject === "this.prisma.user.update")).toBe(true)

    const good = [
      'import type { PrismaClient } from "@prisma/client"',
      "async function runSafe(prisma: PrismaClient, id: string) {",
      "  await prisma.$transaction(async (tx) => {",
      "    await tx.order.create({ data: { id } })",
      "    await tx.auditLog.create({ data: { id } })",
      "  })",
      "}",
    ].join("\n")
    const goodObs = extractPrismaObligationsFromCodeFile(ts, undefined, "tx-good.ts", good, undefined).filter((o) => o.ruleId === "prisma/tx-client-escape")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("rule 2: prisma/tenant-scope-missing requires loaded schema, skips composite unique and admin/system comments", () => {
    const schema = parsePrismaSchemaText(readFileSync(SCHEMA_PATH, "utf8"))
    const code = [
      'import type { PrismaClient } from "@prisma/client"',
      "export async function badDelete(prisma: PrismaClient, id: string) {",
      "  await prisma.invoice.delete({ where: { id } })",
      "}",
      "export async function scopedDelete(prisma: PrismaClient, id: string, organizationId: string) {",
      "  await prisma.invoice.delete({ where: { id, organizationId } })",
      "}",
      "export async function compositeDelete(prisma: PrismaClient, organizationId: string, slug: string) {",
      "  await prisma.invoice.delete({ where: { organizationId_slug: { organizationId, slug } } })",
      "}",
      "// admin cleanup job",
      "export async function adminDelete(prisma: PrismaClient, id: string) {",
      "  await prisma.invoice.delete({ where: { id } })",
      "}",
      "export async function systemUpdate(prisma: PrismaClient, id: string) {",
      "  // system migration",
      "  await prisma.invoice.update({ where: { id }, data: { amountCents: 0 } })",
      "}",
      "export async function ignoreUpdate(prisma: PrismaClient, id: string) {",
      "  // screenproof-ignore",
      "  await prisma.invoice.update({ where: { id }, data: { amountCents: 0 } })",
      "}",
    ].join("\n")

    // Zero guessing when schema is missing.
    expect(extractPrismaObligationsFromCodeFile(ts, undefined, "inv.ts", code, undefined).filter((o) => o.ruleId === "prisma/tenant-scope-missing")).toEqual([])

    const withSchema = extractPrismaObligationsFromCodeFile(ts, undefined, "inv.ts", code, schema).filter((o) => o.ruleId === "prisma/tenant-scope-missing")
    expect(withSchema.filter((o) => !o.safe).length).toBe(1)
    expect(withSchema.some((o) => o.safe && o.tenantScopeMode === "TenantScopedField")).toBe(true)
    expect(withSchema.some((o) => o.safe && o.tenantScopeMode === "CompositeUniqueWithTenant")).toBe(true)
  })

  test("rule 3: prisma/find-then-create-race flags unguarded race and skips upsert, $transaction, and P2002 handling", () => {
    const code = [
      'import type { PrismaClient } from "@prisma/client"',
      "export async function race(prisma: PrismaClient, email: string) {",
      "  const existing = await prisma.user.findUnique({ where: { email } })",
      "  if (!existing) {",
      "    return prisma.user.create({ data: { email } })",
      "  }",
      "  return existing",
      "}",
      "export async function safeUpsert(prisma: PrismaClient, email: string) {",
      "  return prisma.user.upsert({ where: { email }, create: { email }, update: {} })",
      "}",
      "export async function safeTx(prisma: PrismaClient, email: string) {",
      "  return prisma.$transaction(async (tx) => {",
      "    const existing = await tx.user.findUnique({ where: { email } })",
      "    if (!existing) return tx.user.create({ data: { email } })",
      "    return existing",
      "  })",
      "}",
      "export async function safeP2002(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findFirst({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (err: any) { if (err?.code === "P2002") return prisma.user.findUnique({ where: { email } }); throw err }',
      "}",
    ].join("\n")

    const obs = extractPrismaObligationsFromCodeFile(ts, undefined, "race.ts", code, undefined).filter((o) => o.ruleId === "prisma/find-then-create-race")
    expect(obs.filter((o) => !o.safe).length).toBe(1)
    expect(obs.some((o) => o.safe && o.createMode === "AtomicUpsert")).toBe(true)
    expect(obs.some((o) => o.safe && o.createMode === "SerializableTransaction")).toBe(true)
    expect(obs.some((o) => o.safe && o.createMode === "UniqueConstraintRetry")).toBe(true)
  })

  test("rule 4: prisma/sensitive-field-leak requires loaded schema and allows select, omit, or destructured return", () => {
    const schema = parsePrismaSchemaText(readFileSync(SCHEMA_PATH, "utf8"))
    const code = [
      'import type { PrismaClient } from "@prisma/client"',
      "export async function badDirect(prisma: PrismaClient, id: string) {",
      "  return prisma.user.findUnique({ where: { id } })",
      "}",
      "export async function badVar(prisma: PrismaClient, id: string) {",
      "  const user = await prisma.user.findFirst({ where: { id } })",
      "  return user",
      "}",
      "export async function goodSelect(prisma: PrismaClient, id: string) {",
      "  return prisma.user.findUnique({ where: { id }, select: { id: true, email: true } })",
      "}",
      "export async function goodOmit(prisma: PrismaClient, id: string) {",
      "  return prisma.user.findUnique({ where: { id }, omit: { passwordHash: true, refreshToken: true } })",
      "}",
      "export async function goodDestructure(prisma: PrismaClient, id: string) {",
      "  const { passwordHash: _p, refreshToken: _r, ...safe } = await prisma.user.findUniqueOrThrow({ where: { id } })",
      "  return safe",
      "}",
    ].join("\n")

    // Zero guessing when schema is missing.
    expect(extractPrismaObligationsFromCodeFile(ts, undefined, "users.ts", code, undefined).filter((o) => o.ruleId === "prisma/sensitive-field-leak")).toEqual([])

    const obs = extractPrismaObligationsFromCodeFile(ts, undefined, "users.ts", code, schema).filter((o) => o.ruleId === "prisma/sensitive-field-leak")
    expect(obs.filter((o) => !o.safe).length).toBe(2)
    expect(obs.some((o) => o.safe && o.projectionMode === "SelectExcludesSensitive")).toBe(true)
    expect(obs.some((o) => o.safe && o.projectionMode === "OmitExcludesSensitive")).toBe(true)
    expect(obs.some((o) => o.safe && o.projectionMode === "MappedSafeReturn")).toBe(true)
  })

  test("plugin verifies example-bugs/prisma/* in one batched Bayleaf call covering all 4 rules with clean counterexamples", async () => {
    const schemaText = readFileSync(SCHEMA_PATH, "utf8")
    const txCode = readFileSync(TX_ESCAPE_PATH, "utf8")
    const unscopedCode = readFileSync(UNSCOPED_PATH, "utf8")
    const out = await prismaFrameworkPlugin.verify({
      project: makeProject({
        "example-bugs/prisma/schema.prisma": schemaText,
        "example-bugs/prisma/TxClientEscape.ts": txCode,
        "example-bugs/prisma/UnscopedTenantDelete.ts": unscopedCode,
      }),
      codeFiles: [
        { path: "example-bugs/prisma/TxClientEscape.ts", code: txCode },
        { path: "example-bugs/prisma/UnscopedTenantDelete.ts", code: unscopedCode },
      ],
      tsxFiles: [],
      allProjectPaths: ["example-bugs/prisma/schema.prisma", "example-bugs/prisma/TxClientEscape.ts", "example-bugs/prisma/UnscopedTenantDelete.ts"],
      timeoutMs: 15_000,
    })

    for (const ruleId of PRISMA_RULE_IDS) {
      expect(out.coveredRuleIds.has(ruleId)).toBe(true)
      const finding = out.findings.find((f) => f.code === ruleId)
      expect(finding).toBeDefined()
      expect(["smt-proved", "static-ir-proved"]).toContain(finding!.level ?? "")
      expect(hasRawSolverNoise(finding?.message ?? "")).toBe(false)
      expect(hasRawSolverNoise(finding?.counterexample ?? "")).toBe(false)
    }
    expect(out.findings.find((f) => f.code === "prisma/sensitive-field-leak")?.severity).toBe("warning")
  }, 45_000)

  test("plugin proves clean Prisma fixtures safe via Bayleaf with zero false positives", async () => {
    const schemaText = readFileSync(SCHEMA_PATH, "utf8")
    const cleanCode = [
      'import type { PrismaClient } from "@prisma/client"',
      "export async function createAndBill(prisma: PrismaClient, organizationId: string, userId: string, slug: string) {",
      "  await prisma.$transaction(async (tx) => {",
      "    await tx.invoice.create({ data: { organizationId, userId, slug, amountCents: 100 } })",
      "    await tx.invoice.update({ where: { organizationId_slug: { organizationId, slug } }, data: { amountCents: 200 } })",
      "  })",
      "}",
      "export async function safeEnsureUser(prisma: PrismaClient, email: string, name: string, passwordHash: string) {",
      "  return prisma.user.upsert({",
      "    where: { email },",
      "    create: { email, name, passwordHash },",
      "    update: { name },",
      "    select: { id: true, email: true, name: true },",
      "  })",
      "}",
      "export async function safeGetUser(prisma: PrismaClient, id: string) {",
      "  return prisma.user.findUnique({ where: { id }, select: { id: true, email: true, name: true } })",
      "}",
      "export async function safeDeleteInvoice(prisma: PrismaClient, id: string, organizationId: string) {",
      "  await prisma.invoice.deleteMany({ where: { id, organizationId } })",
      "}",
    ].join("\n")

    const out = await prismaFrameworkPlugin.verify({
      project: makeProject({ "prisma/schema.prisma": schemaText, "src/clean-prisma.ts": cleanCode }),
      codeFiles: [{ path: "src/clean-prisma.ts", code: cleanCode }],
      tsxFiles: [],
      allProjectPaths: ["prisma/schema.prisma", "src/clean-prisma.ts"],
      timeoutMs: 15_000,
    })

    expect(out.findings).toEqual([])
    expect(out.proved.length).toBeGreaterThanOrEqual(4)
    expect(out.proved.every((p) => p.level === "smt-proved")).toBe(true)
  }, 45_000)

  const nativeBayleaf = findBayleafBinary()
  const describeNative = nativeBayleaf !== undefined ? describe : describe.skip

  describeNative("native Bayleaf PrismaKernel proof and mutation refutation", () => {
    test("prisma/PrismaKernel verifies with 0 errors in native Bayleaf", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const res = await proveDafnyWithBayleaf(source, {
        fileName: "PrismaKernel.dfy",
        ruleId: "screenproof/framework-spec/prisma/PrismaKernel",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("verified")
      expect(res.backendUsed).toBe("native")
      expect(res.assertionCount).toBeGreaterThan(0)
      expect(res.receipt).toBeDefined()
    }, 45_000)

    test("prisma/PrismaKernel refutes mutant ignoring outer client escape", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "case OuterClient => TxDbState(s.committedRows, s.pendingTxRows, s.escapedRows + 1)"
      const replacement = "case OuterClient => TxDbState(s.committedRows, s.pendingTxRows + 1, s.escapedRows)"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "PrismaKernel_mutant.dfy",
        ruleId: "screenproof/framework-spec/prisma/PrismaKernel/mutant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)
  })
})
