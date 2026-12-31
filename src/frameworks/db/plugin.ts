// lemmascript-exempt(io-adapter): Built-in Database & Workflows framework plugin wrapping AST extraction and batched Bayleaf kernel verification.
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasDbImportCue, type DbObligation } from "./extract"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const isDbFileInScope = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean => inScope(f.path, onlyFiles) && hasDbImportCue(f.code)

export const DB_CATALOG_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "db/transaction-leak",
    pack: "framework/db",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Manual database transaction leaks on throw or queries after terminal commit/rollback",
    remediation: "Roll back manual transactions inside catch/finally on every error path, or prefer callback-scoped db.transaction().",
  },
  {
    id: "db/toctou-double-spend",
    pack: "framework/db",
    category: "security",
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
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Distributed lock acquired without release in a finally block",
    remediation: "Release the acquired lock inside a finally block so thrown errors cannot leave it held.",
  },
]

const hasDbCue = (ctx: FrameworkVerifyContext): boolean => ctx.codeFiles.some((f) => isDbFileInScope(f, ctx.onlyFiles))

const collectDbObligations = (
  ctx: FrameworkVerifyContext,
  ts: typeof import("typescript"),
  extractCode: typeof import("./extract").extractDbObligationsFromCodeFile
): DbObligation[] => {
  const out: DbObligation[] = []
  for (const f of ctx.codeFiles.filter((file) => isDbFileInScope(file, ctx.onlyFiles))) {
    out.push(...extractCode(ts, ctx.astCache, f.path, f.code, f.sourceFile))
  }
  return out
}

const makeComposeOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./compose").DbComposeOptions => ({
  cache,
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
})

const emptyOutput = (): FrameworkVerifyOutput => ({ findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] })

const verifyDb = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyOutput()
  const { extractDbObligationsFromCodeFile } = await import("./extract")
  const obligations = collectDbObligations(ctx, ts, extractDbObligationsFromCodeFile)
  if (obligations.length === 0) return emptyOutput()
  const { verifyDbObligationsWithBayleaf } = await import("./compose")
  const batch = await verifyDbObligationsWithBayleaf(obligations, makeComposeOpts(ctx, ctx.cache ?? createVcCache()))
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
