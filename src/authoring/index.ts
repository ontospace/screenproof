// Node/Bun authoring API. The runtime and portable checker remain browser safe.
import { createVcCache } from "../verify/cache"
export { createVcCache, type VcCache } from "../verify/cache"
import { runRules, type EngineProviders } from "../kernel/runner"
import type { ProjectSnapshot, ScreenproofConfig, ScreenproofPlugin } from "../kernel/types"
import type { VerificationReceipt } from "../receipt"
import { createVerifyProviders, type VerifyProvidersOptions } from "../verify/core"
import { readSource } from "../lang/sources"

export { readSource }
export type { ProjectSource, PrismaSchema, SourceIssue, SourceModels, SourceOf, SourceReader, SourceRequest, SourceResult, UnavailableSource } from "../lang/sources"
export { languageOf, languages, type LanguageDefinition, type LanguageId } from "../lang/registry"
export type { FileQuery, ListFiles, ReadSource } from "../kernel/project-sources"
/** Read stylesheet text from another place, such as a style block. */
export { parseStylesheets } from "../extract/css/syntax"
export { componentValues, cssText, cssWords, isIdent, isSymbol, matchingEnd, splitCss, trimCss, type CssToken } from "../lang/css/tokens"
export type { CssSelector, Declaration, StyleRule, Stylesheets } from "../lang/css/model"

export { defineConfig, definePlugin, defineRule } from "../kernel/define"
export type { RuleContext, RuleDiagnostic, ScreenproofPlugin, ScreenproofRule, ScreenproofConfig, ProjectSnapshot, EngineNeed, OptionSchema } from "../kernel/types"
export { runRules, type EngineProviders }
export type { ProofLevel, EngineReceipt, VerificationReceipt, ReceiptFinding, ReceiptClaim, TrustBoundaryItem } from "../receipt"
export { defineSourceRule, type SourceContext, type Site, type SourceRuleInput, type SourceEngine } from "./source-rule"
export { createSourceProject, type SourceCall, type FunctionFlow, type SourceProject } from "./source"
export { createBindingResolver, type ImportBinding } from "./bindings"
export { propertyValue, lowerInteger } from "./values"
export * from "./terms"
export { integerRecordEquivalence } from "./relation"
export { replayObligation } from "./replay"
export * from "../verify/ts-dataflow/index"
export * from "../verify/symbolic-cfg"
export { createPluginAst, createPluginAstSync, type PluginAstFile } from "../plugins/ast"
export { lowerTypeScriptToHir, type HirModule, type HirExpr } from "../verify/hir"
export { createVerifyProviders, type VerifyProvidersOptions }
export { proveDafnyWithBayleaf, type BayleafRunResult, type BayleafRunOptions } from "../verify/bayleaf"
export { runZ3Smt2, type SmtRunOptions, type SmtRunResult } from "../verify/smt"
export { loadFrameworkKernel, proveAgainstFrameworkKernel, type ComposeKernelOptions, type ComposeKernelResult } from "../verify/kernel-compose"
export { verifyTimedAutomaton, type TimedAutomaton, type TimingProperty } from "../check/timing/index"
export { exploreModel, type ModelState, type TransitionSystem, type Exploration, type Step } from "../kernel/explore"
export { checkDafnyVacuity, checkSmtVacuity } from "../verify/vacuity"
export * as layout from "../check/layout/index"
export * as check from "../check/index"

export interface PluginRunOptions extends VerifyProvidersOptions {
  readonly config?: Omit<ScreenproofConfig, "plugins">
  readonly providers?: EngineProviders
  readonly target?: string
  readonly analysis?: Partial<import("../kernel/analysis").AnalysisInput>
}

/** Run only the supplied plugins, using the same rules and providers as the CLI.
 * A record is an in-memory project. No fixture code or config file is imported. */
export const runPlugin = async (
  plugin: ScreenproofPlugin | readonly ScreenproofPlugin[],
  input: ProjectSnapshot | Readonly<Record<string, string>>,
  options: PluginRunOptions = {}
): Promise<VerificationReceipt> => {
  const project: ProjectSnapshot =
    typeof input.readFile === "function"
      ? (input as ProjectSnapshot)
      : {
          rootDir: ".",
          files: Object.keys(input),
          readFile: (path) => (Object.hasOwn(input, path) ? (input as Readonly<Record<string, string>>)[path] : undefined),
        }
  const cache = options.cache ?? options.analysis?.cache ?? createVcCache(options.cacheDir === undefined ? {} : { diskDir: options.cacheDir })
  const analysis = {
    cache,
    ...(options.astCache ? { astCache: options.astCache } : {}),
    ...(options.signal ? { signal: options.signal } : {}),
    ...(options.bayleafBackend ? { bayleafBackend: options.bayleafBackend } : {}),
    ...options.analysis,
  }
  return runRules({
    project,
    analysis,
    ...(analysis.signal ? { signal: analysis.signal } : {}),
    target: options.target ?? project.rootDir,
    config: options.config ?? { extends: ["all"] },
    builtInPlugins: Array.isArray(plugin) ? plugin : [plugin as ScreenproofPlugin],
    providers: options.providers ?? { source: readSource, ...createVerifyProviders({ ...options, cache }) },
  })
}

export {
  defineAnalysisPlugin,
  runAnalyses,
  mergeAnalyses,
  emptyAnalysis,
  type Analysis,
  type AnalysisDefinition,
  type AnalysisInput,
  type AnalysisReport,
  type AnalysisRule,
  type AnalysisPhase,
} from "../kernel/analysis"

export {
  standardPlugins,
  standardCatalog,
  standardPlugin,
  getStandardPlugins,
  reactPlugin,
  effectPlugin,
  typescriptPlugin,
  corePlugin,
  webPlugin,
  nodePlugin,
} from "../standard/index"
export { asAnalysisPlugin } from "../standard/frameworks"

export { decideKernel, type KernelDecision, type KernelQuery } from "../verify/kernel-decision"

export { defineSourceFramework, type SourceGroup, type SourceFrameworkDefinition } from "../frameworks/source"
export { runSourceBatch, type SourceBatch, type LowerSources } from "../kernel/source-batch"
export type { RuleCatalogEntry } from "../standard/metadata"
