// Built-in Next.js Server framework plugin wrapping AST extraction and batched Bayleaf kernel verification.
import { flatMapAsync } from "../../lang/ts/async"
import { emptyVerifyOutput, inScope, makePluginComposeOpts, readAuthFunctions } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasNextjsCue, NEXTJS_IMPORT_CUE, type NextjsObligation } from "./extract"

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

const hasAnyNextjsCue = async (ctx: FrameworkVerifyContext): Promise<boolean> => {
  const files = uniqueSourceFiles(ctx)
  return (
    files.some((file) => hasNextjsCue(file.path, file.code)) &&
    files.some((file) => fileHasCue(file, ctx.onlyFiles) || (inScope(file.path, ctx.onlyFiles) && NEXTJS_IMPORT_CUE.test(file.code)))
  )
}

const combineSignalSites = (obligations: readonly NextjsObligation[]): NextjsObligation[] => {
  const signals = new Map<string, NextjsObligation>()
  const results: NextjsObligation[] = []
  for (const ob of obligations) {
    if (ob.signalFlow === undefined) {
      results.push(ob)
      continue
    }
    const id = ob.signalFlow.site
    const prior = signals.get(id)
    if (prior?.signalFlow === undefined) {
      signals.set(id, ob)
      continue
    }
    const preferred = ob.counterexample === undefined ? prior : ob
    const reasons = [...new Set([...prior.signalFlow.flow.reasons, ...ob.signalFlow.flow.reasons])]
    const paths = [...prior.signalFlow.flow.paths, ...ob.signalFlow.flow.paths]
    signals.set(id, {
      ...preferred,
      safe: prior.safe && ob.safe,
      signalFlow: { site: id, flow: { paths, reasons } },
      ...(reasons.length === 0 ? {} : { incompleteReason: reasons.join("; ") }),
    })
  }
  return [...results, ...signals.values()]
}

const withImports = (f: FrameworkSourceFile): { readonly path: string; readonly code: string; readonly imports?: ReadonlyMap<string, string> } =>
  f.imports !== undefined ? { path: f.path, code: f.code, imports: f.imports } : { path: f.path, code: f.code }

const collectObligations = async (
  ctx: FrameworkVerifyContext,
  ts: typeof import("../../lang/ts"),
  extract: typeof import("./extract").extractNextjsObligations,
  createProgram: typeof import("../../verify/ts-dataflow").createDataflowProgram
): Promise<NextjsObligation[]> => {
  const allFiles = uniqueSourceFiles(ctx)
  const candidates = allFiles.filter((f) => fileHasCue(f, ctx.onlyFiles) || (inScope(f.path, ctx.onlyFiles) && NEXTJS_IMPORT_CUE.test(f.code)))
  if (candidates.length === 0) return []
  const authFunctions = readAuthFunctions(ctx)
  const projectFiles = [...allFiles, ...(ctx.externalWorkspaceFiles ?? [])].map(withImports)
  const authOpts = { ...(authFunctions !== undefined ? { authFunctions } : {}), projectFiles }
  const sharedProg = await createProgram(ts, projectFiles)
  const extracted = (await flatMapAsync(candidates, async (f) => await extract(ts, ctx.astCache, f.path, f.code, f.sourceFile, authOpts, sharedProg))).filter(
    (ob) => ctx.enabledRuleIds === undefined || ctx.enabledRuleIds.has(ob.ruleId)
  )
  return combineSignalSites(extracted)
}

const verifyNextjs = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const [{ loadTypeScript }, { createVcCache }, { extractNextjsObligations }, { verifyNextjsObligationsWithBayleaf }, { createDataflowProgram }] = await Promise.all([
    import("../../verify/ast-utils"),
    import("../../verify/cache"),
    import("./extract"),
    import("./compose"),
    import("../../verify/ts-dataflow"),
  ])
  const ts = await loadTypeScript()
  if (ts === undefined || !(await hasAnyNextjsCue(ctx))) return emptyVerifyOutput()
  const obligations = await collectObligations(ctx, ts, extractNextjsObligations, createDataflowProgram)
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
