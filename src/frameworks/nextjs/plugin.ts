// Built-in Next.js Server framework plugin wrapping AST extraction and batched Bayleaf kernel verification.
import { emptyVerifyOutput, inScope, makePluginComposeOpts, readAuthFunctions } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasNextjsCue, type NextjsObligation } from "./extract"

const fileHasCue = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean => inScope(f.path, onlyFiles) && hasNextjsCue(f.path, f.code)

export const NEXTJS_CATALOG_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "nextjs/server-action-auth",
    pack: "framework/nextjs",
    category: "security",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Server Action mutates persistent state without auth check before write",
    remediation: 'Verify the caller\'s session/auth (e.g. auth(), getSession(), requireUser()) before every DB mutation in a "use server" action.',
  },
  {
    id: "nextjs/cache-tenant-isolation",
    pack: "framework/nextjs",
    category: "security",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Cached function reads tenant-scoped data without tenant key",
    remediation: "Pass tenantId/userId as a function parameter or include it in the unstable_cache keyParts array.",
  },
  {
    id: "nextjs/redirect-swallowed",
    pack: "framework/nextjs",
    category: "correctness",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Next.js control-flow helper swallowed by try/catch",
    remediation: "Move redirect()/notFound()/forbidden()/unauthorized() outside try/catch or call unstable_rethrow(err) / rethrow in catch.",
  },
  {
    id: "nextjs/route-handler-auth",
    pack: "framework/nextjs",
    category: "security",
    preset: "recommended",
    severity: "warning",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Mutating Route Handler lacks in-handler auth verification",
    remediation: "Verify auth inside POST/PUT/PATCH/DELETE route.ts handlers instead of relying solely on middleware.ts.",
  },
]

const uniqueSourceFiles = (ctx: FrameworkVerifyContext): readonly FrameworkSourceFile[] => {
  const seen = new Set<string>()
  const out: FrameworkSourceFile[] = []
  for (const f of [...ctx.codeFiles, ...ctx.tsxFiles]) {
    if (seen.has(f.path)) continue
    seen.add(f.path)
    out.push(f)
  }
  return out
}

const hasAnyNextjsCue = (ctx: FrameworkVerifyContext): boolean => uniqueSourceFiles(ctx).some((f) => fileHasCue(f, ctx.onlyFiles))

const collectObligations = (ctx: FrameworkVerifyContext, ts: typeof import("typescript"), extract: typeof import("./extract").extractNextjsObligations): NextjsObligation[] => {
  const authFunctions = readAuthFunctions(ctx)
  const authOpts = authFunctions !== undefined ? { authFunctions } : undefined
  return uniqueSourceFiles(ctx)
    .filter((f) => fileHasCue(f, ctx.onlyFiles))
    .flatMap((f) => extract(ts, ctx.astCache, f.path, f.code, f.sourceFile, authOpts))
}

const verifyNextjs = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const [{ loadTypeScript }, { createVcCache }, { extractNextjsObligations }, { verifyNextjsObligationsWithBayleaf }] = await Promise.all([
    import("../../verify/ast-utils"),
    import("../../verify/cache"),
    import("./extract"),
    import("./compose"),
  ])
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyVerifyOutput()
  const obligations = collectObligations(ctx, ts, extractNextjsObligations)
  if (obligations.length === 0) return emptyVerifyOutput()
  const batch = await verifyNextjsObligationsWithBayleaf(obligations, makePluginComposeOpts(ctx, ctx.cache ?? createVcCache()))
  return { findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] }
}

export const nextjsFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "nextjs",
  displayName: "Next.js Server",
  phase: "extract",
  packages: ["next"],
  kernels: [{ id: "nextjs/ServerKernel", moduleName: "NextjsServerKernel", specPath: "specs/frameworks/nextjs/ServerKernel.dfy" }],
  rules: NEXTJS_CATALOG_RULES,
  cue: hasAnyNextjsCue,
  verify: verifyNextjs,
}
