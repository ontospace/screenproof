// lemmascript-exempt(io-adapter): Barrel for @ontoapp/screenproof/verify (Node 22 and Bun 1.4 verification engines and provers).
export * from "./core"
export { verifyAgentUiSource } from "./agent-ui/index"
export { verifyCrossOrigin } from "./cross-origin/index"
export { verifyHydration } from "./hydration/index"
export { verifyStorageLensMigration } from "./lens/index"
export { verifyOcapConfinement } from "./ocap/index"
export { verifyProtoClobber } from "./proto-clobber/index"
export { verifyReactComponent, verifyReactTree } from "./react/index"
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
  FrameworkCatalogRule,
  FrameworkKernelSpec,
  FrameworkPhase,
  FrameworkPlugin,
  FrameworkSourceFile,
  FrameworkVerifyContext,
  FrameworkVerifyOutput,
} from "../frameworks/index"
export { verifyEffectSpecWithBayleaf } from "../frameworks/effect/compose"
export type { EffectBayleafReport, EffectComposeOptions } from "../frameworks/effect/compose"
export { detectExpoOfflineSyncInput, extractExpoDeepLinks, verifyExpoNavigationWithBayleaf, verifyExpoOfflineSyncWithBayleaf } from "../frameworks/expo/compose"
export type { ExpoComposeOptions, ExpoDeepLinkSpec, ExpoKernelComposeResult, ExpoNavGraphInput, ExpoOfflineSyncInput } from "../frameworks/expo/compose"
export { exactContractToKernelInput, verifyExactContractWithBayleaf, verifyExactMachineWithBayleaf, verifyExactProductWithBayleaf } from "../frameworks/exact/compose"
export type { ExactComposeOptions, ExactKernelComposeResult, ExactMachineKernelInput, ExactTransitionInput } from "../frameworks/exact/compose"
export * from "./deep/index"
