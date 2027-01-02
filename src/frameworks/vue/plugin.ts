// Built-in Vue 3 framework plugin wrapping SFC extraction, AST checks, and batched Bayleaf kernel verification.
import { emptyVerifyOutput, inScope, makePluginComposeOpts } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import type { VueObligation } from "./extract"

const VUE_IMPORT_RE = /["'](?:(?:vue|pinia)["']|@vue\/)/
const isVueImportText = (code: string): boolean => VUE_IMPORT_RE.test(code)
const isVueFile = (rel: string): boolean => rel.endsWith(".vue")

export const VUE_CATALOG_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "vue/reactive-destructure-loss",
    pack: "framework/vue",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Destructuring reactive() or Pinia store drops proxy tracking",
    remediation: "Wrap the reactive object with toRefs() or the Pinia store with storeToRefs() before destructuring.",
  },
  {
    id: "vue/watch-effect-async-tracking-loss",
    pack: "framework/vue",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Post-await reactive read in watchEffect or lifecycle hook after await",
    remediation: "Read tracked reactive dependencies and register lifecycle/cleanup hooks synchronously before the first await.",
  },
  {
    id: "vue/watch-async-stale-race",
    pack: "framework/vue",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Async watch/watchEffect writes reactive state after await without cancellation",
    remediation: "Use onCleanup(), onWatcherCleanup(), or an AbortSignal guard to cancel stale async writes.",
  },
  {
    id: "vue/watch-cycle-divergence",
    pack: "framework/vue",
    category: "correctness",
    severity: "error",
    proofLevel: "model-checked",
    needs: ["ast"],
    title: "Watcher dependency cycle mutates tracked state without converging guard",
    remediation: "Break the cycle with a computed() derivation or guard every cycle-closing write with a converging condition.",
  },
  {
    id: "vue/computed-impure-write",
    pack: "framework/vue",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "computed() getter mutates reactive state",
    remediation: "Keep computed() getters pure and move reactive mutations into watch() or event handlers.",
  },
]

const hasVueCue = async (ctx: FrameworkVerifyContext): Promise<boolean> =>
  ctx.allProjectPaths.some((p) => inScope(p, ctx.onlyFiles) && isVueFile(p)) || ctx.codeFiles.some((f) => inScope(f.path, ctx.onlyFiles) && isVueImportText(f.code))

const collectFromSfcFiles = async (
  ctx: FrameworkVerifyContext,
  ts: typeof import("../../lang/ts"),
  extractSfc: typeof import("./extract").extractVueObligationsFromSfc
): Promise<VueObligation[]> => {
  const out: VueObligation[] = []
  const byPath = new Map(ctx.codeFiles.filter((f) => isVueFile(f.path)).map((f) => [f.path, f.code]))
  for (const rel of new Set([...ctx.allProjectPaths, ...byPath.keys()])) {
    if (!inScope(rel, ctx.onlyFiles) || !isVueFile(rel)) continue
    const content = byPath.get(rel) ?? ctx.project?.readFile(rel)
    if (content !== undefined) out.push(...(await extractSfc(ts, ctx.astCache, rel, content, ctx.project?.rootDir)))
  }
  return out
}

const collectFromCodeFiles = async (
  ctx: FrameworkVerifyContext,
  ts: typeof import("../../lang/ts"),
  extractCode: typeof import("./extract").extractVueObligationsFromCodeFile
): Promise<VueObligation[]> => {
  const out: VueObligation[] = []
  for (const f of ctx.codeFiles.filter((file: FrameworkSourceFile) => inScope(file.path, ctx.onlyFiles) && !isVueFile(file.path) && isVueImportText(file.code))) {
    out.push(...(await extractCode(ts, ctx.astCache, f.path, f.code, f.sourceFile)))
  }
  return out
}

const verifyVue = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyVerifyOutput()
  const { extractVueObligationsFromCodeFile, extractVueObligationsFromSfc } = await import("./extract")
  const obligations = [...(await collectFromSfcFiles(ctx, ts, extractVueObligationsFromSfc)), ...(await collectFromCodeFiles(ctx, ts, extractVueObligationsFromCodeFile))]
  if (obligations.length === 0) return emptyVerifyOutput()
  const { verifyVueObligationsWithBayleaf } = await import("./compose")
  const batch = await verifyVueObligationsWithBayleaf(
    obligations.filter((ob) => ctx.enabledRuleIds?.has(ob.ruleId) ?? true),
    { ...makePluginComposeOpts(ctx, ctx.cache ?? createVcCache()), ...(ctx.skipSmt !== undefined ? { skipSmt: ctx.skipSmt } : {}) }
  )
  return { findings: batch.findings, proved: batch.proved, coveredRuleIds: batch.coveredRuleIds, trustBoundary: [] }
}

export const vueFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "vue",
  displayName: "Vue 3",
  phase: "extract",
  packages: ["vue", "pinia"],
  kernels: [{ id: "vue/ReactivityKernel", moduleName: "VueReactivityKernel", specPath: "specs/frameworks/vue/ReactivityKernel.dfy" }],
  rules: VUE_CATALOG_RULES,
  cue: hasVueCue,
  verify: verifyVue,
}
