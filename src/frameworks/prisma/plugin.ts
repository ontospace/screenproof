// Built-in Prisma ORM framework plugin wrapping schema parsing, AST extraction, and batched Bayleaf verification.
import { emptyVerifyOutput, inScope, makePluginComposeOpts } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasPrismaFileCue, type PrismaObligation } from "./extract"
import type { PrismaSchemaError } from "../../lang/prisma/engine"
import type { ReceiptFinding } from "../../receipt"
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

const hasPrismaCue = async (ctx: FrameworkVerifyContext): Promise<boolean> => hasSchemaCue(ctx) || ctx.codeFiles.some((f) => isPrismaCodeInScope(f, ctx.onlyFiles))

const withImports = (f: FrameworkSourceFile): { readonly path: string; readonly code: string; readonly imports?: ReadonlyMap<string, string> } => {
  const imports = (f as FrameworkSourceFile & { readonly imports?: ReadonlyMap<string, string> }).imports
  return imports !== undefined ? { path: f.path, code: f.code, imports } : { path: f.path, code: f.code }
}

const collectPrismaObligations = async (
  ctx: FrameworkVerifyContext,
  ts: typeof import("../../lang/ts"),
  schema: PrismaSchemaInfo | undefined,
  extractCode: typeof import("./extract").extractPrismaObligationsFromCodeFile,
  createProgram: typeof import("../../verify/ts-dataflow").createDataflowProgram
): Promise<PrismaObligation[]> => {
  const out: PrismaObligation[] = []
  const inScopeFiles = ctx.codeFiles.filter((file) => isPrismaCodeInScope(file, ctx.onlyFiles))
  if (inScopeFiles.length === 0) return out
  const prog = await createProgram(ts, ctx.codeFiles.map(withImports))
  for (const f of inScopeFiles) {
    out.push(...(await extractCode(ts, ctx.astCache, f.path, f.code, schema, f.sourceFile, prog)))
  }
  return out
}

/** Rules whose obligations depend on schema facts. Without a valid schema they have no verdict. */
const SCHEMA_RULE_IDS = ["prisma/tenant-scope-missing", "prisma/find-then-create-race", "prisma/sensitive-field-leak"]

const invalidSchemaFindings = (errors: readonly PrismaSchemaError[], ruleIds: readonly string[]): readonly ReceiptFinding[] =>
  errors.flatMap(({ path, line, message }) =>
    ruleIds.map((code) => ({
      code,
      severity: "inconclusive" as const,
      level: "unverified" as const,
      location: `${path}:${line}`,
      message: `The Prisma validator rejects this schema: ${message}`,
    }))
  )

const verifyPrisma = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  if (!ctx.codeFiles.some((file) => isPrismaCodeInScope(file, ctx.onlyFiles))) return emptyVerifyOutput()
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyVerifyOutput()
  const load = await loadPrismaSchemaFromContext(ctx)
  const enabled = (ruleId: string): boolean => ctx.enabledRuleIds?.has(ruleId) ?? true
  const blocked = load.status === "invalid" ? SCHEMA_RULE_IDS.filter(enabled) : []
  const schemaFindings = load.status === "invalid" ? invalidSchemaFindings(load.errors, blocked) : []
  const withSchema = (out: FrameworkVerifyOutput): FrameworkVerifyOutput => ({
    ...out,
    findings: [...schemaFindings, ...out.findings],
    coveredRuleIds: new Set([...blocked, ...out.coveredRuleIds]),
  })
  const { extractPrismaObligationsFromCodeFile } = await import("./extract")
  const { createDataflowProgram } = await import("../../verify/ts-dataflow")
  const schema = load.status === "valid" ? load.schema : undefined
  const obligations = (await collectPrismaObligations(ctx, ts, schema, extractPrismaObligationsFromCodeFile, createDataflowProgram)).filter(
    (ob) => enabled(ob.ruleId) && !blocked.includes(ob.ruleId)
  )
  if (obligations.length === 0) return withSchema(emptyVerifyOutput())
  if (ctx.skipSmt === true)
    return withSchema({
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
    })
  const { verifyPrismaObligationsWithBayleaf } = await import("./compose")
  const batch = await verifyPrismaObligationsWithBayleaf(obligations, makePluginComposeOpts(ctx, ctx.cache ?? createVcCache()))
  return withSchema({ findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] })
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
