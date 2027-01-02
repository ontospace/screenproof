// Built-in Database & Workflows framework plugin wrapping AST extraction and batched Bayleaf kernel verification.
import { emptyVerifyOutput, inScope, makePluginComposeOpts } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasDbImportCue, type DbObligation } from "./extract"
import { bindPrismaProvider } from "./sql-dialect"

const isDbFileInScope = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean => inScope(f.path, onlyFiles) && hasDbImportCue(f.code)

export const DB_CATALOG_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "db/transaction-leak",
    pack: "framework/db",
    category: "correctness",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Open manual transactions and queries on released clients",
    remediation: "Roll back manual transactions inside catch/finally on every error path, or prefer callback-scoped db.transaction().",
  },
  {
    id: "db/toctou-double-spend",
    pack: "framework/db",
    category: "security",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Check-then-act balance/quota/stock update outside transaction or atomic WHERE guard",
    remediation: "Wrap the read-check-write inside db.transaction() with FOR UPDATE / serializable isolation, or use an atomic conditional WHERE balance >= amount update.",
  },
  {
    id: "db/webhook-non-idempotent",
    pack: "framework/db",
    category: "correctness",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Webhook or job consumer performs stateful write without idempotency/event ID tracking",
    remediation: "Check and record the event or job ID in a unique-constrained log table (or ON CONFLICT DO NOTHING) before applying stateful effects.",
  },
  {
    id: "db/lock-unreleased",
    pack: "framework/db",
    category: "correctness",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Lock ownership can survive a function exit",
    remediation: "Release the acquired lock inside a finally block so thrown errors cannot leave it held.",
  },
]

const hasDbCue = async (ctx: FrameworkVerifyContext): Promise<boolean> => ctx.codeFiles.some((f) => isDbFileInScope(f, ctx.onlyFiles))

const withImports = (f: FrameworkSourceFile): { readonly path: string; readonly code: string; readonly imports?: ReadonlyMap<string, string> } => {
  const imports = (f as FrameworkSourceFile & { readonly imports?: ReadonlyMap<string, string> }).imports
  return imports !== undefined ? { path: f.path, code: f.code, imports } : { path: f.path, code: f.code }
}

const collectDbObligations = async (
  ctx: FrameworkVerifyContext,
  ts: typeof import("../../lang/ts"),
  extractCode: typeof import("./extract").extractDbObligationsFromCodeFile,
  createProgram: typeof import("../../verify/ts-dataflow").createDataflowProgram,
  prismaProvider: string | undefined
): Promise<DbObligation[]> => {
  const out: DbObligation[] = []
  const inScope = ctx.codeFiles.filter((file) => isDbFileInScope(file, ctx.onlyFiles))
  if (inScope.length === 0) return out
  const prog = await createProgram(ts, ctx.codeFiles.map(withImports))
  bindPrismaProvider(prog, prismaProvider)
  for (const f of inScope) {
    out.push(...(await extractCode(ts, ctx.astCache, f.path, f.code, f.sourceFile, prog)))
  }
  return out
}

/** The datasource provider of a valid schema, or undefined when no schema decides it. */
const prismaProviderOf = async (ctx: FrameworkVerifyContext): Promise<string | undefined> => {
  if (!ctx.codeFiles.some((file) => isDbFileInScope(file, ctx.onlyFiles) && file.code.includes("@prisma/client"))) return undefined
  const { loadPrismaSchemaFromContext } = await import("../prisma/schema")
  const load = await loadPrismaSchemaFromContext(ctx)
  return load.status === "valid" ? load.schema.provider : undefined
}

const verifyDb = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyVerifyOutput()
  const { extractDbObligationsFromCodeFile } = await import("./extract")
  const { loadSqlParser } = await import("../../lang/sql/parser")
  const { createDataflowProgram } = await import("../../verify/ts-dataflow")
  if (ctx.codeFiles.some((file) => isDbFileInScope(file, ctx.onlyFiles))) await loadSqlParser()
  const obligations = (await collectDbObligations(ctx, ts, extractDbObligationsFromCodeFile, createDataflowProgram, await prismaProviderOf(ctx))).filter(
    (ob) => ctx.enabledRuleIds?.has(ob.ruleId) ?? true
  )
  if (obligations.length === 0) return emptyVerifyOutput()
  if (ctx.skipSmt === true)
    return {
      findings: obligations.map((ob) => ({
        code: ob.ruleId,
        severity: "inconclusive" as const,
        level: "unverified" as const,
        location: `${ob.file}:${ob.line}`,
        message: `Solver disabled for "${ob.subject}".`,
      })),
      proved: [],
      coveredRuleIds: new Set(obligations.map((ob) => ob.ruleId)),
      trustBoundary: [],
    }
  const { verifyDbObligationsWithBayleaf } = await import("./compose")
  const batch = await verifyDbObligationsWithBayleaf(obligations, makePluginComposeOpts(ctx, ctx.cache ?? createVcCache()))
  return { findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] }
}

export const dbFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "db",
  displayName: "Database & Workflows",
  phase: "extract",
  packages: ["drizzle-orm", "@prisma/client", "prisma", "pg", "mysql2", "ioredis", "stripe", "bullmq"],
  kernels: [{ id: "db/TransactionKernel", moduleName: "DbTransactionKernel", specPath: "specs/frameworks/db/TransactionKernel.dfy" }],
  rules: DB_CATALOG_RULES,
  cue: hasDbCue,
  verify: verifyDb,
}
