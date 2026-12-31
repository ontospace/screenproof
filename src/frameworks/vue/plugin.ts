// lemmascript-exempt(io-adapter): Built-in Vue 3 framework plugin wrapping SFC extraction, AST checks, and batched Bayleaf kernel verification.
import type { FrameworkCatalogRule, FrameworkPlugin, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import type { VueObligation } from "./extract"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const VUE_IMPORT_RE = /["'](?:(?:vue|pinia)["']|@vue\/)/
const isVueImportText = (code: string): boolean => VUE_IMPORT_RE.test(code)
const isVueFile = (rel: string): boolean => rel.endsWith(".vue")

export const VUE_CATALOG_RULES: readonly FrameworkCatalogRule[] = [
  [
    "vue/reactive-destructure-loss",
    "framework/vue",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Destructuring reactive() or Pinia store drops proxy tracking",
    "Wrap the reactive object with toRefs() or the Pinia store with storeToRefs() before destructuring.",
  ],
  [
    "vue/watch-effect-async-tracking-loss",
    "framework/vue",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Post-await reactive read in watchEffect or lifecycle hook after await",
    "Read tracked reactive dependencies and register lifecycle/cleanup hooks synchronously before the first await.",
  ],
  [
    "vue/watch-async-stale-race",
    "framework/vue",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Async watch/watchEffect writes reactive state after await without cancellation",
    "Use onCleanup(), onWatcherCleanup(), or an AbortSignal guard to cancel stale async writes.",
  ],
  [
    "vue/watch-cycle-divergence",
    "framework/vue",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Watcher dependency cycle mutates tracked state without converging guard",
    "Break the cycle with a computed() derivation or guard every cycle-closing write with a converging condition.",
  ],
  [
    "vue/computed-impure-write",
    "framework/vue",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "computed() getter mutates reactive state",
    "Keep computed() getters pure and move reactive mutations into watch() or event handlers.",
  ],
]

const hasVueCue = (ctx: FrameworkVerifyContext): boolean =>
  ctx.allProjectPaths.some((p) => inScope(p, ctx.onlyFiles) && isVueFile(p)) || ctx.codeFiles.some((f) => inScope(f.path, ctx.onlyFiles) && isVueImportText(f.code))

const collectFromSfcFiles = (
  ctx: FrameworkVerifyContext,
  ts: typeof import("typescript"),
  extractSfc: typeof import("./extract").extractVueObligationsFromSfc
): VueObligation[] => {
  const out: VueObligation[] = []
  for (const rel of ctx.allProjectPaths.filter((p) => inScope(p, ctx.onlyFiles) && isVueFile(p))) {
    const content = ctx.project?.readFile(rel)
    if (content !== undefined) out.push(...extractSfc(ts, ctx.astCache, rel, content))
  }
  return out
}

const collectFromCodeFiles = (
  ctx: FrameworkVerifyContext,
  ts: typeof import("typescript"),
  extractCode: typeof import("./extract").extractVueObligationsFromCodeFile
): VueObligation[] => {
  const out: VueObligation[] = []
  for (const f of ctx.codeFiles.filter((file: FrameworkSourceFile) => inScope(file.path, ctx.onlyFiles) && isVueImportText(file.code))) {
    out.push(...extractCode(ts, ctx.astCache, f.path, f.code, f.sourceFile))
  }
  return out
}

const makeComposeOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./compose").VueComposeOptions => ({
  cache,
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
})

const verifyVue = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  if (ts === undefined) return { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] }
  const { extractVueObligationsFromCodeFile, extractVueObligationsFromSfc } = await import("./extract")
  const obligations = [...collectFromSfcFiles(ctx, ts, extractVueObligationsFromSfc), ...collectFromCodeFiles(ctx, ts, extractVueObligationsFromCodeFile)]
  if (obligations.length === 0) return { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] }
  const { verifyVueObligationsWithBayleaf } = await import("./compose")
  const batch = await verifyVueObligationsWithBayleaf(obligations, makeComposeOpts(ctx, ctx.cache ?? createVcCache()))
  return { findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] }
}

export const vueFrameworkPlugin: FrameworkPlugin = {
  id: "vue",
  displayName: "Vue 3",
  phase: "extract",
  packages: ["vue", "pinia"],
  kernels: [{ id: "vue/ReactivityKernel", moduleName: "VueReactivityKernel", specPath: "specs/frameworks/vue/ReactivityKernel.dfy" }],
  rules: VUE_CATALOG_RULES,
  cue: hasVueCue,
  verify: verifyVue,
}
