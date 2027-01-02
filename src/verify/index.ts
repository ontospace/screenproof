// Curated public barrel for @ontoapp/screenproof/verify (Node 22 and Bun 1.4 verification engines and provers).
export { createVerifyProviders, proveUiMachineSource } from "./core"
export type { ProveUiMachineOptions, ProveUiMachineResult, VerifyProvidersOptions } from "./core"
export { findBayleafBinary, formatCounterexample, getBayleafVersion, loadBayleafWasm, proveDafnyWithBayleaf } from "./bayleaf"
export type { BayleafBackend, BayleafMemberOutcome, BayleafRunOptions, BayleafRunResult } from "./bayleaf"
export { computeVcCacheKey, createVcCache } from "./cache"
export type { VcCache, VcCacheEntry, VcCacheKey, VcCacheOptions } from "./cache"
export { emitDafnyFromHir } from "./emitter"
export type { EmitDafnyOptions, EmitDafnyResult } from "./emitter"
export { isHirLoweringSupported, lowerTypeScriptToHir } from "./hir"
export type { HirComponentSkeleton, HirExpr, HirFunction, HirMachineInfo, HirModule, HirParam, HirType, HirTypeDecl } from "./hir"
export { solveLinearSpec } from "./linear"
export type { LinearSolverBackend, SolveLinearOptions, SolveLinearResult } from "./linear"
export { findZ3Binary, getZ3Version, runZ3Smt2 } from "./smt"
export type { SmtRunOptions, SmtRunResult } from "./smt"
export { buildSmtPreconditionProbe, checkDafnyVacuity, checkSmtPreconditionsSatisfiable, checkSmtVacuity } from "./vacuity"
export type { VacuityReport } from "./vacuity"

export { verifyAgentUiSource } from "./agent-ui/index"
export { verifyCrossOrigin } from "./cross-origin/index"
export { verifyHydration } from "./hydration/index"
export { verifyStorageLensMigration } from "./lens/index"
export { verifyOcapConfinement } from "./ocap/index"
export { verifyProtoClobber } from "./proto-clobber/index"
export type { ReactRuleCheck, ReactComponentAnalysisOptions, ReactTreeAnalysisOptions } from "./react/index"
export {
  verifyReactComponent,
  verifyReactTree,
  verifyReactEffectScenario,
  stringifyReactResponseScenario,
  parseReactResponseScenario,
  verifyReactResponseScenario,
  ReactProvider,
} from "./react/index"
export type { ReactInput, ReactResponseScenario, ResponseScenarioResult, ReactEffectScenario, ReactDelivery, EffectScenarioResult } from "./react/index"
export { verifyRenderCostBudget, verifyRenderCostSource } from "./render-cost/index"
export { verifySanitizerDominance } from "./sanitizer/index"
export { extractSignalGraph, verifySignalSource } from "./signals/index"
export { verifyTaintHygiene } from "./taint/index"
export { auditBundleSecurity, auditJsxDirectory } from "./jsx-audit"
export { auditBuiltBundle } from "./bundle"
export { diffBehavioralSnapshots, diffGitBehavior } from "./diff"
export { checkDifferentialExecution } from "./differential"
export { isTearAvailable, loadTearAdapter, runTearDstScenario } from "./tear"
export { checkInvariantStrength, checkLemmaScriptSubset, isTautologicalInvariantSource, isUiMachineSource, readCompanionProof, synthesizePreservationHarness } from "./harness"
export { verifyMachineFile, verifyProject } from "./runner"
export type { MachineVerificationResult, VerifyProjectOptions } from "./runner"
export { KERNEL_MODULE_NAMES, loadFrameworkKernel, proveAgainstFrameworkKernel } from "./kernel-compose"
export type { BuiltinKernelId, ComposeKernelOptions, ComposeKernelResult, KernelId } from "./kernel-compose"

export {
  BUILTIN_FRAMEWORK_PLUGINS,
  getAllFrameworkCatalogRules,
  getAllFrameworkKernelSpecs,
  getFrameworkPlugin,
  getFrameworkPlugins,
  registerFrameworkPlugin,
  runFrameworkPlugins,
  unregisterFrameworkPlugin,
} from "../frameworks/index"
export type {
  FrameworkKernelSpec,
  FrameworkPhase,
  FrameworkPlugin,
  FrameworkRuleSpec,
  FrameworkSourceFile,
  FrameworkVerifyContext,
  FrameworkVerifyOutput,
} from "../frameworks/index"

export { cegarRuleId, confirmWitnessInBrowser, refineFindingsWithBrowser } from "./deep/cegar"
export type { CegarBatchOptions, CegarBatchResult, CegarConfirmOptions, CegarMeasurements, CegarStatus, CegarVerdict, CegarViewport, CegarWitness } from "./deep/cegar"
export { verifyConcurrencyDeep } from "./deep/concurrency/index"
export type { DeepConcurrencyFinding, DeepConcurrencyOptions, DeepConcurrencyReport } from "./deep/concurrency/index"
export { auditPageJank, verifyJankDeep } from "./deep/jank/index"
export type { JankDeepFinding, JankDeepOptions, JankDeepReport, JankOracleFinding, JankOracleOptions, JankOracleReport, RawJankSnapshot } from "./deep/jank/index"
export { verifyReactTreeDeep } from "./deep/react-tree/index"
export type { ReactTreeDeepFinding, ReactTreeDeepOptions, ReactTreeDeepReport, ReactTreeSourceFile } from "./deep/react-tree/index"
export { verifySecurityDeep } from "./deep/security/index"
export type { SecurityDeepFinding, SecurityDeepOptions, SecurityDeepReport, SecurityDeepSource } from "./deep/security/index"
export { matchSystemsCues, verifySystemsDeep } from "./deep/systems/index"
export type { SystemsDeepFinding, SystemsDeepInput, SystemsDeepReport, SystemsEngineCues } from "./deep/systems/index"
export { createTsrsTypeOracle } from "./tsrs-oracle"
export type { TsrsTypeOracle } from "./tsrs-oracle"
export { replayBranchInputs, type BranchInput, type BranchCase, type BranchTrace, type RecursiveCallTrace } from "./auto-proof/float-replay"
export { AUTO_PROOF_RULE_IDS, runAutoProofs } from "./auto-proof/index"
export type { AutoProofFile, AutoProofOptions, AutoProofResult, AutoProofRuleId, BranchEvidence, BranchImport, BranchScenario, BranchScenarioResult } from "./auto-proof/index"
export {
  checkContractMutations,
  emitTsModuleDafny,
  hasContractDirective,
  lowerTsModule,
  parseContracts,
  verifyTsFilesWithBayleaf,
  verifyTsModuleWithBayleaf,
} from "./ts-dafny/index"
export type { ContractDirective, ContractFinding, MutationCheckResult, TsDafnyVerifyOptions, TsDafnyVerifyResult } from "./ts-dafny/index"
