// lemmascript-exempt(io-adapter): Built-in Prisma ORM framework plugin wrapping schema parsing, AST extraction, and batched Bayleaf verification.
import type { FrameworkCatalogRule, FrameworkPlugin, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasPrismaFileCue, type PrismaObligation } from "./extract"
import { isPrismaSchemaPath, loadPrismaSchemaFromContext, type PrismaSchemaInfo } from "./schema"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const isPrismaCodeInScope = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean =>
  inScope(f.path, onlyFiles) && !isPrismaSchemaPath(f.path) && hasPrismaFileCue(f.code)

export const PRISMA_CATALOG_RULES: readonly FrameworkCatalogRule[] = [
  [
    "prisma/tx-client-escape",
    "framework/prisma",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Prisma operation inside $transaction escapes to outer client",
    "Use the callback-scoped transaction client parameter (e.g. tx) for every database read and write inside prisma.$transaction(async (tx) => ...).",
  ],
  [
    "prisma/tenant-scope-missing",
    "framework/prisma",
    "security",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Prisma mutation on tenant-scoped model omits tenant predicate in where",
    "Include the model's tenant column (e.g. tenantId, organizationId) or a composite unique key containing it in the where clause.",
  ],
  [
    "prisma/find-then-create-race",
    "framework/prisma",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Unguarded Prisma findUnique/findFirst followed by create races under concurrency",
    "Replace find-then-create with prisma.<model>.upsert(), wrap in $transaction, or handle unique-constraint error P2002 in try/catch.",
  ],
  [
    "prisma/sensitive-field-leak",
    "framework/prisma",
    "security",
    "warning",
    "smt-proved",
    ["ast", "bayleaf"],
    "Direct return of Prisma model exposes sensitive fields",
    "Exclude sensitive fields (e.g. passwordHash, refreshToken, apiKey) using select, omit, or explicit object destructuring/mapping before returning.",
  ],
]

const hasSchemaCue = (ctx: FrameworkVerifyContext): boolean => ctx.allProjectPaths.some((p) => isPrismaSchemaPath(p))

const hasPrismaCue = (ctx: FrameworkVerifyContext): boolean => hasSchemaCue(ctx) || ctx.codeFiles.some((f) => isPrismaCodeInScope(f, ctx.onlyFiles))

const collectPrismaObligations = (
  ctx: FrameworkVerifyContext,
  ts: typeof import("typescript"),
  schema: PrismaSchemaInfo | undefined,
  extractCode: typeof import("./extract").extractPrismaObligationsFromCodeFile
): PrismaObligation[] => {
  const out: PrismaObligation[] = []
  for (const f of ctx.codeFiles.filter((file) => isPrismaCodeInScope(file, ctx.onlyFiles))) {
    out.push(...extractCode(ts, ctx.astCache, f.path, f.code, schema, f.sourceFile))
  }
  return out
}

const optComposeFields = (ctx: FrameworkVerifyContext): Partial<Pick<import("./compose").PrismaComposeOptions, "backend" | "signal" | "timeoutMs">> => ({
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
})

const makeComposeOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./compose").PrismaComposeOptions => ({
  cache,
  ...optComposeFields(ctx),
})

const emptyOutput = (): FrameworkVerifyOutput => ({ findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] })

const verifyPrisma = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyOutput()
  const schema = loadPrismaSchemaFromContext(ctx)
  const { extractPrismaObligationsFromCodeFile } = await import("./extract")
  const obligations = collectPrismaObligations(ctx, ts, schema, extractPrismaObligationsFromCodeFile)
  if (obligations.length === 0) return emptyOutput()
  const { verifyPrismaObligationsWithBayleaf } = await import("./compose")
  const batch = await verifyPrismaObligationsWithBayleaf(obligations, makeComposeOpts(ctx, ctx.cache ?? createVcCache()))
  return { findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] }
}

export const prismaFrameworkPlugin: FrameworkPlugin = {
  id: "prisma",
  displayName: "Prisma",
  phase: "extract",
  packages: ["@prisma/client", "prisma"],
  kernels: [{ id: "prisma/PrismaKernel", moduleName: "PrismaKernel", specPath: "specs/frameworks/prisma/PrismaKernel.dfy" }],
  rules: PRISMA_CATALOG_RULES,
  cue: hasPrismaCue,
  verify: verifyPrisma,
}
