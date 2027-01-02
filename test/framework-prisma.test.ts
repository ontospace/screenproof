// Tests Prisma schema parsing, AST extraction, batched Bayleaf verification, and PrismaKernel vacuity/soundness.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { buildPrismaRaceSmt2, verifyPrismaObligationsWithBayleaf } from "../src/frameworks/prisma/compose"
import { extractPrismaObligationsFromCodeFile, PRISMA_RULE_IDS } from "../src/frameworks/prisma/extract"
import type { PrismaRaceIr } from "../src/frameworks/prisma/extract-helpers"
import { runZ3Smt2 } from "../src/verify/smt"
import { prismaFrameworkPlugin } from "../src/frameworks/prisma/plugin"
import { isTenantCompositeKey, loadPrismaSchemaFromContext, lookupPrismaModel, parsePrismaSchemaText } from "../src/frameworks/prisma/schema"
import { getFrameworkPlugin, registerFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks/registry"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const REPO_ROOT = resolve(import.meta.dir, "..")
const KERNEL_PATH = resolve(REPO_ROOT, "specs/frameworks/prisma/PrismaKernel.dfy")
const SCHEMA_PATH = resolve(REPO_ROOT, "examples/prisma/schema.prisma")
const TX_ESCAPE_PATH = resolve(REPO_ROOT, "examples/prisma/TxClientEscape.ts")
const UNSCOPED_PATH = resolve(REPO_ROOT, "examples/prisma/UnscopedTenantDelete.ts")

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

  test("cue returns false quickly on non-Prisma files and true for Prisma usage or schema.prisma", async () => {
    const start = performance.now()
    const noCue = await prismaFrameworkPlugin.cue({
      codeFiles: [{ path: "src/App.tsx", code: 'import { useState } from "react"\nexport const App = () => null' }],
      tsxFiles: [],
      allProjectPaths: ["src/App.tsx"],
    })
    expect(noCue).toBe(false)
    expect(performance.now() - start).toBeLessThan(10)

    expect(
      await prismaFrameworkPlugin.cue({
        codeFiles: [{ path: "src/users.ts", code: 'import type { PrismaClient } from "@prisma/client"' }],
        tsxFiles: [],
        allProjectPaths: ["src/users.ts"],
      })
    ).toBe(true)

    expect(
      await prismaFrameworkPlugin.cue({
        codeFiles: [],
        tsxFiles: [],
        allProjectPaths: ["prisma/schema.prisma"],
      })
    ).toBe(true)
  })

  test("schema parser extracts delegates, uniques, composites, tenant fields, sensitive fields, and multi-file schemas", async () => {
    const single = await parsePrismaSchemaText(readFileSync(SCHEMA_PATH, "utf8"), "examples/prisma/schema.prisma")
    const user = lookupPrismaModel(single, "user")
    expect(user?.modelName).toBe("User")
    expect(user?.uniqueFields).toEqual(["id", "email"])
    expect(user?.sensitiveFields).toEqual(["passwordHash", "refreshToken"])
    expect(user?.tenantFields).toEqual([])

    const invoice = lookupPrismaModel(single, "invoice")
    expect(invoice?.tenantFields).toEqual(["organizationId"])
    expect(invoice?.compositeUniques).toEqual([{ name: "organizationId_slug", fields: ["organizationId", "slug"] }])
    expect(invoice !== undefined && isTenantCompositeKey(invoice, "organizationId_slug")).toBe(true)

    const loaded = await loadPrismaSchemaFromContext({
      project: makeProject({
        "prisma/schema/user.prisma": 'model ApiKey {\n id String @id\n workspaceId String\n secret String\n @@unique([workspaceId, id], name: "byWorkspaceId")\n}\n',
        "prisma/schema/invoice.prisma": "model BillingEntry {\n id String @id\n tenantId String\n total Int\n}\n",
      }),
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["prisma/schema/user.prisma", "prisma/schema/invoice.prisma"],
    })
    if (loaded.status !== "valid") throw new Error(`schema is ${loaded.status}`)
    const multi = loaded.schema
    const apiKey = lookupPrismaModel(multi, "apiKey")
    expect(apiKey?.tenantFields).toEqual(["workspaceId"])
    expect(apiKey?.sensitiveFields).toEqual(["secret"])
    expect(apiKey !== undefined && isTenantCompositeKey(apiKey, "byWorkspaceId")).toBe(true)
    expect(lookupPrismaModel(multi, "billingEntry")?.tenantFields).toEqual(["tenantId"])
  })

  test("rule 1: prisma/tx-client-escape catches outer client aliases and arbitrary tx params, ignores unrelated nested functions", async () => {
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
    const obs = (await extractPrismaObligationsFromCodeFile(ts, undefined, "tx-bad.ts", bad, undefined)).filter((o) => o.ruleId === "prisma/tx-client-escape")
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
    const goodObs = (await extractPrismaObligationsFromCodeFile(ts, undefined, "tx-good.ts", good, undefined)).filter((o) => o.ruleId === "prisma/tx-client-escape")
    expect(goodObs.filter((o) => !o.safe)).toEqual([])
    expect(goodObs.filter((o) => o.safe).length).toBe(1)
  })

  test("rule 2: prisma/tenant-scope-missing requires loaded schema, skips composite unique and admin/system comments", async () => {
    const schema = await parsePrismaSchemaText(readFileSync(SCHEMA_PATH, "utf8"))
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
    expect((await extractPrismaObligationsFromCodeFile(ts, undefined, "inv.ts", code, undefined)).filter((o) => o.ruleId === "prisma/tenant-scope-missing")).toEqual([])

    const withSchema = (await extractPrismaObligationsFromCodeFile(ts, undefined, "inv.ts", code, schema)).filter((o) => o.ruleId === "prisma/tenant-scope-missing")
    expect(withSchema.filter((o) => !o.safe).length).toBe(3)
    expect(withSchema.some((o) => o.safe && o.tenantScopeMode === "TenantScopedField")).toBe(true)
    expect(withSchema.some((o) => o.safe && o.tenantScopeMode === "CompositeUniqueWithTenant")).toBe(true)
  })

  test("regression (P0-4, P1-3): tenant filter value checks, spread where inconclusive, and comment/spread/destructure bypasses", async () => {
    const schema = await parsePrismaSchemaText(readFileSync(SCHEMA_PATH, "utf8"))
    const code = [
      'import type { PrismaClient } from "@prisma/client"',
      "export async function undefTenant(prisma: PrismaClient, id: string) {",
      "  await prisma.invoice.update({ where: { id, organizationId: undefined }, data: { amountCents: 1 } })",
      "}",
      "export async function nullTenant(prisma: PrismaClient, id: string) {",
      "  await prisma.invoice.update({ where: { id, organizationId: null }, data: { amountCents: 1 } })",
      "}",
      "export async function notTenant(prisma: PrismaClient, id: string, organizationId: string) {",
      "  await prisma.invoice.update({ where: { id, organizationId: { not: organizationId } as any }, data: { amountCents: 1 } })",
      "}",
      "export async function notInTenant(prisma: PrismaClient, id: string, organizationId: string) {",
      "  await prisma.invoice.update({ where: { id, organizationId: { notIn: [organizationId] } }, data: { amountCents: 1 } })",
      "}",
      "export async function untrustedInTenant(prisma: PrismaClient, id: string, orgIds: string[]) {",
      "  await prisma.invoice.update({ where: { id, organizationId: { in: orgIds } }, data: { amountCents: 1 } })",
      "}",
      "export async function spreadWhere(prisma: PrismaClient, id: string, extra: Record<string, unknown>) {",
      "  await prisma.invoice.update({ where: { id, ...extra }, data: { amountCents: 1 } })",
      "}",
      "export async function leakSpread(prisma: PrismaClient, id: string) {",
      "  const user = await prisma.user.findUnique({ where: { id } })",
      "  return { ...user }",
      "}",
      "export async function leakReadd(prisma: PrismaClient, id: string) {",
      "  const user = await prisma.user.findUnique({ where: { id } })",
      "  const { passwordHash, refreshToken, ...rest } = user!",
      "  return { ...rest, passwordHash }",
      "}",
      "export async function fakeP2002(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email }, select: { id: true, email: true } })",
      "    if (!existing) return await prisma.user.create({ data: { email }, select: { id: true, email: true } })",
      "    return existing",
      "  } catch (e) {",
      "    // TODO: handle P2002 later",
      "    throw e",
      "  }",
      "}",
    ].join("\n")
    const obs = await extractPrismaObligationsFromCodeFile(ts, undefined, "bypass.ts", code, schema)
    const tenantObs = obs.filter((o) => o.ruleId === "prisma/tenant-scope-missing")
    expect(tenantObs.filter((o) => !o.safe && o.inconclusive !== true).length).toBe(4)
    expect(tenantObs.filter((o) => o.inconclusive === true).map((o) => o.incomplete)).toEqual(["unsupported Prisma equality filter in", "dynamic Prisma object extra"])
    const leakObs = obs.filter((o) => o.ruleId === "prisma/sensitive-field-leak")
    expect(leakObs.filter((o) => !o.safe).length).toBe(2)
    const raceObs = obs.filter((o) => o.ruleId === "prisma/find-then-create-race")
    expect(raceObs.length).toBe(1)
    expect(raceObs[0]?.safe).toBe(false)
    expect(raceObs[0]?.createMode).toBe("UnguardedFindThenCreate")
  })

  test("rule 3: prisma/find-then-create-race flags bare $transaction and skips upsert, Serializable $transaction, and P2002 handling", async () => {
    const code = [
      'import { Prisma, type PrismaClient } from "@prisma/client"',
      "const SERIAL_TX = { isolationLevel: 'Serializable' } as const",
      "export async function race(prisma: PrismaClient, email: string) {",
      "  const existing = await prisma.user.findUnique({ where: { email } })",
      "  if (!existing) {",
      "    return prisma.user.create({ data: { email } })",
      "  }",
      "  return existing",
      "}",
      "export async function bareTxRace(prisma: PrismaClient, email: string) {",
      "  return prisma.$transaction(async (tx) => {",
      "    const existing = await tx.user.findUnique({ where: { email } })",
      "    if (!existing) return tx.user.create({ data: { email } })",
      "    return existing",
      "  })",
      "}",
      "export async function safeUpsert(prisma: PrismaClient, email: string) {",
      "  return prisma.user.upsert({ where: { email }, create: { email }, update: {} })",
      "}",
      "export async function safeTx(prisma: PrismaClient, email: string) {",
      "  return prisma.$transaction(async (tx) => {",
      "    const existing = await tx.user.findUnique({ where: { email } })",
      "    if (!existing) return tx.user.create({ data: { email } })",
      "    return existing",
      "  }, { isolationLevel: Prisma.TransactionIsolationLevel.Serializable })",
      "}",
      "export async function safeConstTx(prisma: PrismaClient, email: string) {",
      "  return prisma.$transaction(async (tx) => {",
      "    const existing = await tx.user.findUnique({ where: { email } })",
      "    if (!existing) return tx.user.create({ data: { email } })",
      "    return existing",
      "  }, SERIAL_TX)",
      "}",
      "export async function safeP2002(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findFirst({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (err: any) { if (err?.code === "P2002") return prisma.user.findUnique({ where: { email } }); throw err }',
      "}",
    ].join("\n")

    const obs = (await extractPrismaObligationsFromCodeFile(ts, undefined, "race.ts", code, undefined)).filter((o) => o.ruleId === "prisma/find-then-create-race")
    expect(obs.filter((o) => !o.safe).length).toBe(2)
    expect(obs.some((o) => o.safe && o.createMode === "AtomicUpsert")).toBe(true)
    expect(obs.filter((o) => o.safe && o.createMode === "SerializableTransaction").length).toBe(2)
    expect(obs.some((o) => o.safe && o.createMode === "UniqueConstraintRetry")).toBe(true)
  })

  test("rule 4: prisma/sensitive-field-leak requires loaded schema and allows select, omit, or destructured return", async () => {
    const schema = await parsePrismaSchemaText(readFileSync(SCHEMA_PATH, "utf8"))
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
    expect((await extractPrismaObligationsFromCodeFile(ts, undefined, "users.ts", code, undefined)).filter((o) => o.ruleId === "prisma/sensitive-field-leak")).toEqual([])

    const obs = (await extractPrismaObligationsFromCodeFile(ts, undefined, "users.ts", code, schema)).filter((o) => o.ruleId === "prisma/sensitive-field-leak")
    expect(obs.filter((o) => !o.safe).length).toBe(2)
    expect(obs.some((o) => o.safe && o.projectionMode === "SelectExcludesSensitive")).toBe(true)
    expect(obs.some((o) => o.safe && o.projectionMode === "OmitExcludesSensitive")).toBe(true)
    expect(obs.some((o) => o.safe && o.projectionMode === "MappedSafeReturn")).toBe(true)
  })

  test("plugin verifies examples/prisma/* in one batched Bayleaf call covering all 4 rules with clean counterexamples", async () => {
    const schemaText = readFileSync(SCHEMA_PATH, "utf8")
    const txCode = readFileSync(TX_ESCAPE_PATH, "utf8")
    const unscopedCode = readFileSync(UNSCOPED_PATH, "utf8")
    const out = await prismaFrameworkPlugin.verify({
      project: makeProject({
        "examples/prisma/schema.prisma": schemaText,
        "examples/prisma/TxClientEscape.ts": txCode,
        "examples/prisma/UnscopedTenantDelete.ts": unscopedCode,
      }),
      codeFiles: [
        { path: "examples/prisma/TxClientEscape.ts", code: txCode },
        { path: "examples/prisma/UnscopedTenantDelete.ts", code: unscopedCode },
      ],
      tsxFiles: [],
      allProjectPaths: ["examples/prisma/schema.prisma", "examples/prisma/TxClientEscape.ts", "examples/prisma/UnscopedTenantDelete.ts"],
      timeoutMs: 15_000,
    })

    for (const ruleId of PRISMA_RULE_IDS) {
      expect(out.coveredRuleIds.has(ruleId)).toBe(true)
      const finding = out.findings.find((f) => f.code === ruleId)
      expect(finding).toBeDefined()
      expect(finding!.level).toBe("smt-proved")
      expect(hasRawSolverNoise(finding?.message ?? "")).toBe(false)
      expect(hasRawSolverNoise(finding?.counterexample ?? "")).toBe(false)
    }
    expect(out.findings.find((f) => f.code === "prisma/find-then-create-race")?.counterexample).toContain("Solver witness (interleaved findUnique+create):")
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
    expect(out.proved.find((p) => p.ruleId === "prisma/find-then-create-race")?.detail).toContain("unsat")
    expect(out.proved.find((p) => p.ruleId === "prisma/find-then-create-race")?.detail).toContain("interleaving model for")
  }, 45_000)

  test("regression (P0-4): undefined tenant filter in full verify produces finding, never proved safe", async () => {
    const schemaText = readFileSync(SCHEMA_PATH, "utf8")
    const code = [
      'import type { PrismaClient } from "@prisma/client"',
      "export async function bad(prisma: PrismaClient, id: string) {",
      "  await prisma.invoice.update({ where: { id, organizationId: undefined }, data: { amountCents: 1 } })",
      "}",
      "export async function spread(prisma: PrismaClient, id: string, extra: Record<string, unknown>) {",
      "  await prisma.invoice.update({ where: { id, ...extra }, data: { amountCents: 1 } })",
      "}",
    ].join("\n")
    const out = await prismaFrameworkPlugin.verify({
      project: makeProject({ "prisma/schema.prisma": schemaText, "src/bad-tenant.ts": code }),
      codeFiles: [{ path: "src/bad-tenant.ts", code }],
      tsxFiles: [],
      allProjectPaths: ["prisma/schema.prisma", "src/bad-tenant.ts"],
      timeoutMs: 15_000,
    })
    expect(out.proved.filter((p) => p.ruleId === "prisma/tenant-scope-missing")).toEqual([])
    expect(out.findings.some((f) => f.code === "prisma/tenant-scope-missing" && f.severity === "error")).toBe(true)
    expect(out.findings.some((f) => f.code === "prisma/tenant-scope-missing" && f.severity === "inconclusive")).toBe(true)
  }, 45_000)

  test("regression (R4 P0-1, P1-1): race SMT2 mutation flips and P2002 catch guard requires .code === P2002 with recovery", async () => {
    const baseSerIr: PrismaRaceIr = {
      model: "user",
      findMethod: "findUnique",
      findVar: "existing",
      findWhereKeys: ["email"],
      createDataKeys: ["email"],
      isUpsert: false,
      inTransaction: true,
      txIsolation: "Serializable",
      findUsesTxClient: true,
      createUsesTxClient: true,
      guardChecksAbsent: true,
      catchInfo: { present: false, checksCodeEq: false, recoveryAction: "none", fallsThroughToRethrow: false },
    }
    const readCommittedIr: PrismaRaceIr = { ...baseSerIr, txIsolation: "ReadCommitted" }
    const escapedCreateIr: PrismaRaceIr = { ...baseSerIr, createUsesTxClient: false }
    const p2002RetryIr: PrismaRaceIr = {
      ...baseSerIr,
      inTransaction: false,
      txIsolation: "none",
      findUsesTxClient: false,
      createUsesTxClient: false,
      catchInfo: { present: true, catchParam: "err", checksCodeEq: true, comparedCode: "P2002", recoveryAction: "return", fallsThroughToRethrow: false },
    }
    const p2025Ir: PrismaRaceIr = { ...p2002RetryIr, catchInfo: { ...p2002RetryIr.catchInfo, comparedCode: "P2025" } }
    const rethrowIr: PrismaRaceIr = { ...p2002RetryIr, catchInfo: { ...p2002RetryIr.catchInfo, recoveryAction: "rethrow" } }

    expect(buildPrismaRaceSmt2(baseSerIr)).toContain("(assert (= isoLevel 4))")
    expect(buildPrismaRaceSmt2(readCommittedIr)).toContain("(assert (= isoLevel 2))")
    expect(buildPrismaRaceSmt2(p2002RetryIr)).toContain("(assert (= catchErrCode 2002))")
    expect(buildPrismaRaceSmt2(p2025Ir)).toContain("(assert (= catchErrCode 2025))")
    expect(buildPrismaRaceSmt2(rethrowIr)).toContain("(assert (= catchAction 1))")

    const [rSer, rRc, rEsc, rP2002, rP2025, rRethrow] = await Promise.all([
      runZ3Smt2(buildPrismaRaceSmt2(baseSerIr), { logic: "QF_LIA", ruleId: "test/prisma-ser" }),
      runZ3Smt2(buildPrismaRaceSmt2(readCommittedIr), { logic: "QF_LIA", ruleId: "test/prisma-rc" }),
      runZ3Smt2(buildPrismaRaceSmt2(escapedCreateIr), { logic: "QF_LIA", ruleId: "test/prisma-esc" }),
      runZ3Smt2(buildPrismaRaceSmt2(p2002RetryIr), { logic: "QF_LIA", ruleId: "test/prisma-p2002" }),
      runZ3Smt2(buildPrismaRaceSmt2(p2025Ir), { logic: "QF_LIA", ruleId: "test/prisma-p2025" }),
      runZ3Smt2(buildPrismaRaceSmt2(rethrowIr), { logic: "QF_LIA", ruleId: "test/prisma-rethrow" }),
    ])
    expect(rSer.status).toBe("unsat")
    expect(rRc.status).toBe("sat")
    expect(rEsc.status).toBe("sat")
    expect(rP2002.status).toBe("unsat")
    expect(rP2025.status).toBe("sat")
    expect(rRethrow.status).toBe("sat")

    const missingIr = await verifyPrismaObligationsWithBayleaf([
      { ruleId: "prisma/find-then-create-race", file: "syn.ts", line: 1, subject: "prisma.user.create", safe: true, createMode: "UniqueConstraintRetry", message: "synthetic" },
    ])
    expect(missingIr.proved).toEqual([])
    expect(missingIr.findings[0]?.severity).toBe("inconclusive")
    expect(missingIr.findings[0]?.level).toBe("unverified")

    const code = [
      'import type { PrismaClient } from "@prisma/client"',
      "export async function logLiteralOnly(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (e) { console.log("TODO: handle P2002 later"); throw e }',
      "}",
      "export async function rethrowOnP2002(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (e: any) { if (e?.code === "P2002") throw e }',
      "}",
      "export async function wrongCode(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (e: any) { if (e?.code === "P2025") return prisma.user.findUnique({ where: { email } }); throw e }',
      "}",
      "export async function logOnlyBranch(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (e: any) { if (e?.code === "P2002") { console.log("dup") } throw e }',
      "}",
      "export async function negatedGuardRecover(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (e: any) { if (e?.code !== "P2002") throw e; return prisma.user.findUnique({ where: { email } }) }',
      "}",
    ].join("\n")
    const out = await prismaFrameworkPlugin.verify({
      codeFiles: [{ path: "src/p2002-cases.ts", code }],
      tsxFiles: [],
      allProjectPaths: ["src/p2002-cases.ts"],
      timeoutMs: 15_000,
    })
    expect(out.findings.filter((f) => f.code === "prisma/find-then-create-race").length).toBe(4)
    expect(out.proved.filter((p) => p.ruleId === "prisma/find-then-create-race").length).toBe(1)
  }, 45_000)

  test("final pass: P2002 rejects const-false conjunct, fallthrough retry, and incompatible find/create keys in Z3", async () => {
    const baseIr: PrismaRaceIr = {
      model: "invoice",
      findMethod: "findUnique",
      findWhereKeys: ["organizationId_slug"],
      createDataKeys: ["organizationId", "slug", "amountCents"],
      isUpsert: false,
      inTransaction: false,
      txIsolation: "none",
      findUsesTxClient: false,
      createUsesTxClient: false,
      guardChecksAbsent: true,
      catchInfo: { present: true, catchParam: "e", checksCodeEq: true, comparedCode: "P2002", recoveryAction: "return", fallsThroughToRethrow: false },
    }
    const mismatchIr: PrismaRaceIr = { ...baseIr, createDataKeys: ["organizationId", "title"] }
    const emptyKeysIr: PrismaRaceIr = { ...baseIr, findWhereKeys: [] }
    expect(buildPrismaRaceSmt2(baseIr)).toContain("(assert (= keysMatch")
    const [rCompat, rMismatch, rEmpty] = await Promise.all([
      runZ3Smt2(buildPrismaRaceSmt2(baseIr), { logic: "QF_LIA", ruleId: "test/prisma-key-compat" }),
      runZ3Smt2(buildPrismaRaceSmt2(mismatchIr), { logic: "QF_LIA", ruleId: "test/prisma-key-mismatch" }),
      runZ3Smt2(buildPrismaRaceSmt2(emptyKeysIr), { logic: "QF_LIA", ruleId: "test/prisma-key-empty" }),
    ])
    expect(rCompat.status).toBe("unsat")
    expect(rMismatch.status).toBe("sat")
    expect(rEmpty.status).toBe("sat")

    const code = [
      'import type { PrismaClient } from "@prisma/client"',
      "const ENABLE_RETRY = false",
      "export async function constFalseConjunct(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (e: any) { if (ENABLE_RETRY && e?.code === "P2002") return prisma.user.findUnique({ where: { email } }); throw e }',
      "}",
      "export async function retryFallsThroughToThrow(prisma: PrismaClient, email: string) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (e: any) { if (e?.code === "P2002") { await prisma.user.findUnique({ where: { email } }) } throw e }',
      "}",
      "export async function condReturnNoElse(prisma: PrismaClient, email: string, ok: boolean) {",
      "  try {",
      "    const existing = await prisma.user.findUnique({ where: { email } })",
      "    if (!existing) return await prisma.user.create({ data: { email } })",
      "    return existing",
      '  } catch (e: any) { if (e?.code === "P2002") { if (ok) return prisma.user.findUnique({ where: { email } }) } throw e }',
      "}",
    ].join("\n")
    const out = await prismaFrameworkPlugin.verify({
      codeFiles: [{ path: "src/p2002-final.ts", code }],
      tsxFiles: [],
      allProjectPaths: ["src/p2002-final.ts"],
      timeoutMs: 15_000,
    })
    expect(out.findings.filter((f) => f.code === "prisma/find-then-create-race").length).toBe(3)
    expect(out.proved.filter((p) => p.ruleId === "prisma/find-then-create-race")).toEqual([])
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

    test("prisma/PrismaKernel refutes mutant routing outer client write to txOverlay", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "case TxWrite(OuterClient, r) =>\n        TxOverlayState(s.outerDb[r.id := r], s.txOverlay, s.txDeleted)"
      const replacement = "case TxWrite(OuterClient, r) =>\n        TxOverlayState(s.outerDb, s.txOverlay[r.id := r], s.txDeleted - {r.id})"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "PrismaKernel_mutant_overlay.dfy",
        ruleId: "screenproof/framework-spec/prisma/PrismaKernel/mutant-overlay",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("prisma/PrismaKernel refutes mutant dropping tenant predicate in MatchesWhere", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target = "case TenantScoped(t) => r.tenantId == t"
      const replacement = "case TenantScoped(_) => true"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "PrismaKernel_mutant_tenant.dfy",
        ruleId: "screenproof/framework-spec/prisma/PrismaKernel/mutant-tenant",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)

    test("prisma/PrismaKernel refutes mutant skipping P2002 retry handling", async () => {
      const source = readFileSync(KERNEL_PATH, "utf8")
      const target =
        "case CreateWithP2002Retry =>\n        if ws.pc != CFoundNull then s\n        else if s.targetKey in s.uniqueKeys then\n          // P2002 caught and retried by reading the winning row.\n          SetCreateWorker(s, isW1, CreateWorkerState(CDone, s.uniqueKeys[s.targetKey], false))"
      const replacement =
        "case CreateWithP2002Retry =>\n        if ws.pc != CFoundNull then s\n        else if s.targetKey in s.uniqueKeys then\n          UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys, s.nextRowId, s.insertCount, s.duplicateCount + 1, s.unhandledP2002Count + 1, s.w1, s.w2)"
      expect(source.split(target).length - 1).toBe(1)
      const mutated = source.replace(target, replacement)
      const res = await proveDafnyWithBayleaf(mutated, {
        fileName: "PrismaKernel_mutant_p2002.dfy",
        ruleId: "screenproof/framework-spec/prisma/PrismaKernel/mutant-p2002",
        backend: "native",
        bayleafPath: nativeBayleaf,
        timeoutMs: 30_000,
      })
      expect(res.status).toBe("sat")
      expect(res.backendUsed).toBe("native")
    }, 45_000)
  })

  describe("Prisma P2-13 regressions (set-literal lowering, line numbers, opaque destructuring)", () => {
    const schema34 = [
      "datasource db {",
      '  provider = "postgresql"',
      "}",
      "model Account {",
      "  id Int @id",
      "  password String",
      ...Array.from({ length: 32 }, (_, i) => `  col${i} String`),
      "}",
    ].join("\n")

    test("34-field model collapses constant fields into a set literal and finishes fast", async () => {
      const leaky = [
        'import { PrismaClient } from "@prisma/client"',
        "const db = new PrismaClient()",
        "export async function loadAccount(id: number) {",
        "  const row = await db.account.findFirst({ where: { id } })",
        "  return { row }",
        "}",
      ].join("\n")
      const safe = [
        'import { PrismaClient } from "@prisma/client"',
        "const db = new PrismaClient()",
        "export async function loadAccount(id: number) {",
        "  const row = await db.account.findFirst({ where: { id }, omit: { password: true } })",
        "  return { row }",
        "}",
      ].join("\n")
      const t0 = performance.now()
      const leakyOut = await prismaFrameworkPlugin.verify({
        codeFiles: [{ path: "src/leaky.ts", code: leaky }],
        tsxFiles: [],
        allProjectPaths: ["prisma/schema.prisma", "src/leaky.ts"],
        project: { rootDir: "/virtual", files: ["prisma/schema.prisma", "src/leaky.ts"], readFile: (p) => (p.endsWith(".prisma") ? schema34 : leaky) },
        enabledRuleIds: new Set(["prisma/sensitive-field-leak"]),
        bayleafBackend: "native",
      })
      const elapsed = performance.now() - t0
      expect(elapsed).toBeLessThan(20_000)
      expect(leakyOut.findings).toMatchObject([{ code: "prisma/sensitive-field-leak", severity: "warning", level: "smt-proved" }])
      expect(leakyOut.findings[0]?.counterexample).toContain("password")

      const safeOut = await prismaFrameworkPlugin.verify({
        codeFiles: [{ path: "src/safe.ts", code: safe }],
        tsxFiles: [],
        allProjectPaths: ["prisma/schema.prisma", "src/safe.ts"],
        project: { rootDir: "/virtual", files: ["prisma/schema.prisma", "src/safe.ts"], readFile: (p) => (p.endsWith(".prisma") ? schema34 : safe) },
        enabledRuleIds: new Set(["prisma/sensitive-field-leak"]),
        bayleafBackend: "native",
      })
      expect(safeOut.findings).toEqual([])
      expect(safeOut.proved).toMatchObject([{ ruleId: "prisma/sensitive-field-leak", level: "smt-proved" }])
    }, 45_000)

    test("unsupported ForStatement reports 1-based line number rather than char offset", async () => {
      const code = [
        'import { PrismaClient } from "@prisma/client"',
        "const db = new PrismaClient()",
        "export async function runSeed() {",
        "  const existing = await db.account.findFirst({ where: { id: 1 } })",
        "  if (existing) return",
        "  // padding comment to ensure character offset far exceeds line number",
        "  for (let i = 0; i < 3; i++) {",
        "    await db.account.findFirst({ where: { id: i } })",
        "  }",
        "}",
      ].join("\n")
      const out = await prismaFrameworkPlugin.verify({
        codeFiles: [{ path: "src/seed.ts", code }],
        tsxFiles: [],
        allProjectPaths: ["prisma/schema.prisma", "src/seed.ts"],
        project: { rootDir: "/virtual", files: ["prisma/schema.prisma", "src/seed.ts"], readFile: (p) => (p.endsWith(".prisma") ? schema34 : code) },
        enabledRuleIds: new Set(["prisma/sensitive-field-leak"]),
        bayleafBackend: "native",
      })
      const inc = out.findings.find((f) => f.severity === "inconclusive" && f.message.includes("ForStatement"))
      expect(inc?.message).toContain("ForStatement at line 7")
      expect(inc?.message).not.toMatch(/at \d{3,}/)
    }, 30_000)

    test("object destructuring of an opaque helper preserves clean proof on unrelated guarded lookup", async () => {
      const code = [
        'import { PrismaClient } from "@prisma/client"',
        "declare function createPair(): Promise<{ user: { id: number }; team: { id: number } }>",
        "const db = new PrismaClient()",
        "export async function initAccount() {",
        "  const existing = await db.account.findFirst({ where: { id: 1 } })",
        "  if (existing) return",
        "  const { user, team } = await createPair()",
        "  return { userId: user.id, teamId: team.id }",
        "}",
      ].join("\n")
      const out = await prismaFrameworkPlugin.verify({
        codeFiles: [{ path: "src/init.ts", code }],
        tsxFiles: [],
        allProjectPaths: ["prisma/schema.prisma", "src/init.ts"],
        project: { rootDir: "/virtual", files: ["prisma/schema.prisma", "src/init.ts"], readFile: (p) => (p.endsWith(".prisma") ? schema34 : code) },
        enabledRuleIds: new Set(["prisma/sensitive-field-leak"]),
        bayleafBackend: "native",
      })
      expect(out.findings.some((f) => f.message.includes("unsupported destructuring"))).toBe(false)
    }, 30_000)
  })
})
