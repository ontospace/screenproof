import { loadTypeScript } from "../../verify/ast-utils"
import { projectPaths } from "../../verify/ts-dataflow/project-paths"
import { isSelected } from "../../kernel/analysis"
import { reactTreeRules } from "../rule-definitions"
// Built-in React framework plugin wrapping all 5 React Dafny kernels and deep React tree verification.
import type { ReceiptFinding } from "../../receipt"
import { optCounterexample } from "../compose-helpers"
import { inScope } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput, InternalFrameworkVerifyContext } from "../types"

const selected = (ctx: FrameworkVerifyContext, id: string) => !ctx.enabledRuleIds || isSelected(id, ctx.enabledRuleIds)
const hasSources = async (ctx: FrameworkVerifyContext) => (ctx.codeFiles.length > 0 || ctx.tsxFiles.length > 0) && reactTreeRules.some((r) => selected(ctx, r.id))

const readCachedAst = (astCache: import("../../verify/ast-utils").SharedAstCache | undefined, path: string): import("../../lang/ts").SourceFile | undefined =>
  astCache instanceof Map ? astCache.get(path) : undefined

const attachCachedSourceFile = (
  f: FrameworkSourceFile,
  astCache: import("../../verify/ast-utils").SharedAstCache | undefined
): { readonly path: string; readonly code: string; readonly imports?: ReadonlyMap<string, string>; readonly sourceFile?: import("../../lang/ts").SourceFile } => {
  const cached = f.sourceFile ?? readCachedAst(astCache, f.path)
  return {
    path: f.path,
    code: f.code,
    ...(f.imports !== undefined ? { imports: f.imports } : {}),
    ...(cached !== undefined ? { sourceFile: cached } : {}),
  }
}

const makeReactDeepOpts = (ctx: InternalFrameworkVerifyContext) => ({
  ...(ctx.onlyFiles ? { onlyFiles: ctx.onlyFiles } : {}),
  ...(ctx.enabledRuleIds ? { enabledRuleIds: ctx.enabledRuleIds } : {}),
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
  ...(ctx.astCache !== undefined ? { astCache: ctx.astCache } : {}),
  ...(ctx.cache !== undefined ? { cache: ctx.cache } : {}),
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.reactTreeGroup !== undefined ? { reactTreeGroup: ctx.reactTreeGroup } : {}),
})

const verifyReact = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { verifyReactTreeDeep } = await import("../../verify/deep/react-tree/index")
  // Resolve all local aliases, re-exports and child bindings in one graph.
  // A helper or a component with no hook of its own can affect a parent.
  const modules = new Map([...ctx.codeFiles, ...ctx.tsxFiles].map((f) => [f.path, f]))
  const parsed = [...modules.values()].map((f) => attachCachedSourceFile(f, ctx.astCache))
  const ts = await loadTypeScript()
  const needsPaths = ctx.project !== undefined && ts !== undefined && parsed.some((f) => f.imports === undefined)
  const files = needsPaths ? await projectPaths(ts, parsed, ctx.project!.readFile, ctx.astCache) : parsed
  const rep = await verifyReactTreeDeep(files, makeReactDeepOpts(ctx))
  const findings: ReceiptFinding[] = rep.findings
    .filter((f) => selected(ctx, "deep/react/" + f.code) && inScope(f.file, ctx.onlyFiles))
    .map((f) => ({
      severity: f.severity,
      code: `deep/react/${f.code}`,
      location: `${f.file}:${f.line}`,
      message: f.message,
      level: f.level,
      ...optCounterexample(f.counterexample),
    }))
  const proved = rep.proved.filter((p) => p.ruleId !== undefined && selected(ctx, p.ruleId) && (!ctx.onlyFiles || (p.file !== undefined && ctx.onlyFiles.has(p.file))))
  const coveredRuleIds = new Set([...findings.map((f) => f.code), ...proved.flatMap((p) => (p.ruleId ? [p.ruleId] : []))])
  if (!ctx.onlyFiles) for (const checked of rep.checked) if (checked.count > 0 && selected(ctx, checked.ruleId)) coveredRuleIds.add(checked.ruleId)
  // Individual sites may discharge while another entry in the same
  // program is incomplete. Carry the aggregate gap through plugin receipts.
  const trustBoundary = [...rep.trustBoundary]
  for (const check of rep.checked) {
    if (!check.incomplete || !selected(ctx, check.ruleId)) continue
    trustBoundary.push({
      surface: check.ruleId + " render coverage",
      reason: check.reasons?.join(" ") || "At least one render entry was incomplete.",
      mitigation: "Review the incomplete render entries. Each proof covers only its reported subject.",
    })
  }
  return { findings, proved, coveredRuleIds, trustBoundary }
}

export const reactFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "react",
  displayName: "React 18/19",
  phase: "deep",
  packages: ["react", "react-dom"],
  kernels: [
    { id: "react/UpdateQueue", moduleName: "ReactUpdateQueue" },
    { id: "react/RenderCommit", moduleName: "ReactRenderCommit" },
    { id: "react/ExternalStore", moduleName: "ReactExternalStore" },
    { id: "react/TransitionsSuspense", moduleName: "ReactTransitionsSuspense" },
    { id: "react/ReconcileHydration", moduleName: "ReactReconcileHydration" },
  ],
  rules: reactTreeRules,
  cue: hasSources,
  verify: verifyReact,
}
