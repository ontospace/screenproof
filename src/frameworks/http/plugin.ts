// Built-in HTTP Server framework plugin wrapping Express/Fastify/Hono/Koa/tRPC AST checks, Z3 QF_S guard synthesis, and Bayleaf verification.
import { emptyVerifyOutput, inScope, makePluginComposeOpts, readAuthFunctions } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasHttpImportCue, type HttpAstObligation } from "./extract"
import type { HttpGuardObligation } from "./guards"

const ROUTE_CUE = /\b(?:get|head|options|post|put|patch|delete|all|use|route|openapi|mutation|addHook|trpcServer)\s*\(/
const isHttpCandidate = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean =>
  inScope(f.path, onlyFiles) && (hasHttpImportCue(f.code) || ROUTE_CUE.test(f.code))

export const HTTP_CATALOG_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "http/double-response",
    pack: "framework/http",
    category: "correctness",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Handler may invoke response-terminating write twice on one path",
    remediation: "Return immediately after sending an error or redirect response (e.g., `return res.status(400).json(...)`).",
  },
  {
    id: "http/unauthenticated-mutation",
    pack: "framework/http",
    category: "security",
    preset: "recommended",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Mutating HTTP route writes data without auth middleware or check",
    remediation: "Protect POST/PUT/PATCH/DELETE routes and tRPC mutations with auth middleware or a dominating in-handler session check.",
  },
  {
    id: "http/ssrf-url-bypass",
    pack: "framework/http",
    category: "security",
    preset: "recommended",
    severity: "error",
    proofLevel: "static-ir-proved",
    needs: ["ast"],
    title: "Weak string URL allowlist allows SSRF host bypass",
    remediation: "Parse with `new URL(input)` and enforce exact `parsed.origin === ALLOWED_ORIGIN` before calling fetch/axios/got.",
  },
  {
    id: "http/path-traversal-bypass",
    pack: "framework/http",
    category: "security",
    preset: "recommended",
    severity: "error",
    proofLevel: "static-ir-proved",
    needs: ["ast"],
    title: "Weak path prefix or traversal check allows directory escape",
    remediation: "Resolve with `path.resolve(baseDir, input)` and check `resolved.startsWith(baseDir + path.sep)`.",
  },
]

const hasHttpCue = async (ctx: FrameworkVerifyContext): Promise<boolean> =>
  ctx.codeFiles.some((f) => hasHttpImportCue(f.code)) && ctx.codeFiles.some((f) => isHttpCandidate(f, ctx.onlyFiles))

const makeGuardOpts = (
  ctx: FrameworkVerifyContext,
  cache: import("../../verify/cache").VcCache,
  projectFiles: readonly { readonly path: string; readonly code: string; readonly imports?: ReadonlyMap<string, string> }[]
): import("./guards").HttpGuardOptions => ({
  cache,
  projectFiles,
  ...(ctx.enabledRuleIds !== undefined ? { enabledRuleIds: ctx.enabledRuleIds } : {}),
  ...(ctx.skipSmt !== undefined ? { skipSmt: ctx.skipSmt } : {}),
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
})

const extractFileObligations = async (
  ts: typeof import("../../lang/ts"),
  f: FrameworkSourceFile,
  ctx: FrameworkVerifyContext,
  cache: import("../../verify/cache").VcCache,
  projectFiles: readonly { readonly path: string; readonly code: string; readonly imports?: ReadonlyMap<string, string> }[]
): Promise<readonly (HttpAstObligation | HttpGuardObligation)[]> => {
  const [{ getCachedAst }, { extractHttpAstObligations }, { extractHttpGuardObligations }] = await Promise.all([
    import("../../verify/ast-utils"),
    import("./extract"),
    import("./guards"),
  ])
  const sf = f.sourceFile ?? (await getCachedAst(ts, ctx.astCache, f.path, f.code))
  const authFunctions = readAuthFunctions(ctx)
  const astObs = await extractHttpAstObligations(ts, sf, f.path, { ...(authFunctions !== undefined ? { authFunctions } : {}), projectFiles })
  const guardObs = hasHttpImportCue(f.code) ? await extractHttpGuardObligations(ts, sf, f.path, makeGuardOpts(ctx, cache, projectFiles)) : []
  return [...astObs, ...guardObs].filter((ob) => ctx.enabledRuleIds === undefined || ctx.enabledRuleIds.has(ob.ruleId))
}

const verifyHttp = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const [{ loadTypeScript }, { createVcCache }, { verifyHttpObligationsWithBayleaf }] = await Promise.all([
    import("../../verify/ast-utils"),
    import("../../verify/cache"),
    import("./compose"),
  ])
  const ts = await loadTypeScript()
  if (ts === undefined || !(await hasHttpCue(ctx))) return emptyVerifyOutput()
  const cache = ctx.cache ?? createVcCache()
  const projectFiles = [...ctx.codeFiles, ...(ctx.externalWorkspaceFiles ?? [])].map((f) => ({
    path: f.path,
    code: f.code,
    ...(f.imports !== undefined ? { imports: f.imports } : {}),
  }))
  const targets = ctx.codeFiles.filter((f) => isHttpCandidate(f, ctx.onlyFiles))
  const perFile = await Promise.all(targets.map(async (f) => extractFileObligations(ts, f, ctx, cache, projectFiles)))
  const obligations = perFile.flat()
  if (obligations.length === 0) return emptyVerifyOutput()
  const batch = await verifyHttpObligationsWithBayleaf(obligations, makePluginComposeOpts(ctx, cache))
  return { findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] }
}

export const httpFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "http",
  displayName: "HTTP Server (Express/Hono/Fastify/tRPC)",
  phase: "extract",
  packages: ["express", "fastify", "hono", "koa", "@koa/router", "koa-router", "@trpc/server"],
  kernels: [{ id: "http/MiddlewareAuthKernel", moduleName: "HttpMiddlewareAuthKernel", specPath: "specs/frameworks/http/MiddlewareAuthKernel.dfy" }],
  rules: HTTP_CATALOG_RULES,
  cue: hasHttpCue,
  verify: verifyHttp,
}
