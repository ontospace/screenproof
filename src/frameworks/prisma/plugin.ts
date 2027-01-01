// Built-in Prisma ORM framework plugin wrapping schema parsing, AST extraction, and batched Bayleaf verification.
import { emptyVerifyOutput, inScope, makePluginComposeOpts } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasPrismaFileCue, type PrismaObligation } from "./extract"
import { isPrismaSchemaPath, loadPrismaSchemaFromContext, type PrismaSchemaInfo } from "./schema"

const isPrismaCodeInScope = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean =>
  inScope(f.path, onlyFiles) && !isPrismaSchemaPath(f.path) && hasPrismaFileCue(f.code)

export const PRISMA_CATALOG_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "prisma/tx-client-escape",
    pack: "framework/prisma",
    category: "correctness",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Prisma operation inside $transaction escapes to outer client",
    remediation: "Use the callback-scoped transaction client parameter (e.g. tx) for every database read and write inside prisma.$transaction(async (tx) => ...).",
  },
  {
    id: "prisma/tenant-scope-missing",
    pack: "framework/prisma",
    category: "security",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Prisma mutation on tenant-scoped model omits tenant predicate in where",
    remediation: "Include the model's tenant column (e.g. tenantId, organizationId) or a composite unique key containing it in the where clause.",
  },
  {
    id: "prisma/find-then-create-race",
    pack: "framework/prisma",
    category: "correctness",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Unguarded Prisma findUnique/findFirst followed by create races under concurrency",
    remediation: "Replace find-then-create with prisma.<model>.upsert(), wrap in $transaction, or handle unique-constraint error P2002 in try/catch.",
  },
  {
    id: "prisma/sensitive-field-leak",
    pack: "framework/prisma",
    category: "security",
    preset: "recommended",
    severity: "warning",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Direct return of Prisma model exposes sensitive fields",
    remediation: "Exclude sensitive fields (e.g. passwordHash, refreshToken, apiKey) using select, omit, or explicit object destructuring/mapping before returning.",
  },
]

const hasSchemaCue = (ctx: FrameworkVerifyContext): boolean => ctx.allProjectPaths.some((p) => isPrismaSchemaPath(p))

const hasPrismaCue = (ctx: FrameworkVerifyContext): boolean => hasSchemaCue(ctx) || ctx.codeFiles.some((f) => isPrismaCodeInScope(f, ctx.onlyFiles))

const collectPrismaObligations = (
  ctx: FrameworkVerifyContext,
  ts: typeof import("typescript"),
  schema: PrismaSchemaInfo | undefined,
  extractCode: typeof import("./extract").extractPrismaObligationsFromCodeFile,
  createProgram: typeof import("../../verify/ts-dataflow").createDataflowProgram
): PrismaObligation[] => {
  const out: PrismaObligation[] = []
  const inScopeFiles = ctx.codeFiles.filter((file) => isPrismaCodeInScope(file, ctx.onlyFiles))
  if (inScopeFiles.length === 0) return out
  const prog = createProgram(
    ts,
    ctx.codeFiles.map((f) => ({ path: f.path, code: f.code }))
  )
  for (const f of inScopeFiles) {
    out.push(...extractCode(ts, ctx.astCache, f.path, f.code, schema, f.sourceFile, prog))
  }
  return out
}

const verifyPrisma = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyVerifyOutput()
  const schema = loadPrismaSchemaFromContext(ctx)
  const { extractPrismaObligationsFromCodeFile } = await import("./extract")
  const { createDataflowProgram } = await import("../../verify/ts-dataflow")
  const obligations = collectPrismaObligations(ctx, ts, schema, extractPrismaObligationsFromCodeFile, createDataflowProgram).filter(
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
  const { verifyPrismaObligationsWithBayleaf } = await import("./compose")
  const batch = await verifyPrismaObligationsWithBayleaf(obligations, makePluginComposeOpts(ctx, ctx.cache ?? createVcCache()))
  return { findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] }
}

export const prismaFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "prisma",
  displayName: "Prisma",
  phase: "extract",
  packages: ["@prisma/client", "prisma"],
  kernels: [{ id: "prisma/PrismaKernel", moduleName: "PrismaKernel", specPath: "specs/frameworks/prisma/PrismaKernel.dfy" }],
  rules: PRISMA_CATALOG_RULES,
  cue: hasPrismaCue,
  verify: verifyPrisma,
}
