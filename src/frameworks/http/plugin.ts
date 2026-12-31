// lemmascript-exempt(io-adapter): Built-in HTTP Server framework plugin wrapping Express/Fastify/Hono/Koa/tRPC AST checks, Z3 QF_S guard synthesis, and Bayleaf verification.
import type { FrameworkCatalogRule, FrameworkPlugin, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { hasHttpImportCue, type HttpAstObligation } from "./extract"
import type { HttpGuardObligation } from "./guards"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const isHttpFile = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean => inScope(f.path, onlyFiles) && hasHttpImportCue(f.code)

export const HTTP_CATALOG_RULES: readonly FrameworkCatalogRule[] = [
  [
    "http/double-response",
    "framework/http",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Handler may invoke response-terminating write twice on one path",
    "Return immediately after sending an error or redirect response (e.g., `return res.status(400).json(...)`).",
  ],
  [
    "http/unauthenticated-mutation",
    "framework/http",
    "security",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Mutating HTTP route writes data without auth middleware or check",
    "Protect POST/PUT/PATCH/DELETE routes and tRPC mutations with auth middleware or a dominating in-handler session check.",
  ],
  [
    "http/ssrf-url-bypass",
    "framework/http",
    "security",
    "error",
    "smt-proved",
    ["ast", "smt", "bayleaf"],
    "Weak string URL allowlist allows SSRF host bypass",
    "Parse with `new URL(input)` and enforce exact `parsed.origin === ALLOWED_ORIGIN` before calling fetch/axios/got.",
  ],
  [
    "http/path-traversal-bypass",
    "framework/http",
    "security",
    "error",
    "smt-proved",
    ["ast", "smt", "bayleaf"],
    "Weak path prefix or traversal check allows directory escape",
    "Resolve with `path.resolve(baseDir, input)` and check `resolved.startsWith(baseDir + path.sep)`.",
  ],
]

const hasHttpCue = (ctx: FrameworkVerifyContext): boolean => ctx.codeFiles.some((f) => isHttpFile(f, ctx.onlyFiles))

const EMPTY_OUTPUT = (): FrameworkVerifyOutput => ({ findings: [], proved: [], coveredRuleIds: new Set<string>(), trustBoundary: [] })

const makeComposeOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./compose").HttpComposeOptions => ({
  cache,
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
})

const makeGuardOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./guards").HttpGuardOptions => ({
  cache,
  ...(ctx.skipSmt !== undefined ? { skipSmt: ctx.skipSmt } : {}),
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
})

const extractFileObligations = async (
  ts: typeof import("typescript"),
  f: FrameworkSourceFile,
  ctx: FrameworkVerifyContext,
  cache: import("../../verify/cache").VcCache
): Promise<readonly (HttpAstObligation | HttpGuardObligation)[]> => {
  const [{ getCachedAst }, { extractHttpAstObligations }, { extractHttpGuardObligations }] = await Promise.all([
    import("../../verify/ast-utils"),
    import("./extract"),
    import("./guards"),
  ])
  const sf = f.sourceFile ?? getCachedAst(ts, ctx.astCache, f.path, f.code)
  const astObs = extractHttpAstObligations(ts, sf, f.path)
  const guardObs = await extractHttpGuardObligations(ts, sf, f.path, makeGuardOpts(ctx, cache))
  return [...astObs, ...guardObs]
}

const verifyHttp = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const [{ loadTypeScript }, { createVcCache }, { verifyHttpObligationsWithBayleaf }] = await Promise.all([
    import("../../verify/ast-utils"),
    import("../../verify/cache"),
    import("./compose"),
  ])
  const ts = await loadTypeScript()
  if (ts === undefined) return EMPTY_OUTPUT()
  const cache = ctx.cache ?? createVcCache()
  const targets = ctx.codeFiles.filter((f) => isHttpFile(f, ctx.onlyFiles))
  const perFile = await Promise.all(targets.map((f) => extractFileObligations(ts, f, ctx, cache)))
  const obligations = perFile.flat()
  if (obligations.length === 0) return EMPTY_OUTPUT()
  const batch = await verifyHttpObligationsWithBayleaf(obligations, makeComposeOpts(ctx, cache))
  return { findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] }
}

export const httpFrameworkPlugin: FrameworkPlugin = {
  id: "http",
  displayName: "HTTP Server (Express/Hono/Fastify/tRPC)",
  phase: "extract",
  packages: ["express", "fastify", "hono", "koa", "@trpc/server"],
  kernels: [{ id: "http/MiddlewareAuthKernel", moduleName: "HttpMiddlewareAuthKernel", specPath: "specs/frameworks/http/MiddlewareAuthKernel.dfy" }],
  rules: HTTP_CATALOG_RULES,
  cue: hasHttpCue,
  verify: verifyHttp,
}
