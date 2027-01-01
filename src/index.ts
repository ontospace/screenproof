// Root browser-safe barrel exporting runtime helpers, plugin kernel, predicates, and receipts.
export { CertifyingCheckError, createCrossTabSync, withCertifyingCheck } from "./certifying"
export type { CrossTabSync } from "./certifying"
export { defineConfig, definePlugin, defineRule, hasFramework, presets, resolveConfigRules, validateRuleOptions } from "./kernel/define"
export type { ResolvedRulePlan } from "./kernel/define"
export { runRules } from "./kernel/runner"
export type { EngineProviders } from "./kernel/runner"
export type {
  EngineCheckResult,
  EngineNeed,
  FrameworkPluginConfigEntry,
  FrameworkRuleSpec,
  OptionPropertySchema,
  OptionSchema,
  PresetName,
  ProjectCapabilities,
  ProjectMode,
  ProjectSnapshot,
  RuleCategory,
  RuleContext,
  RuleDiagnostic,
  RuleSetting,
  RuleSeverity,
  ScreenproofConfig,
  ScreenproofOverride,
  ScreenproofPlugin,
  ScreenproofRule,
  SmtCheckOptions,
} from "./kernel/types"
export { InvariantViolationError, bindUiMachine } from "./machine"
export type { BindUiMachineOptions, BoundUiMachine, MessageLogEntry, TransitionResult, UiMachineModule } from "./machine"
export type { GradualLevel } from "./machine-rules"
export { createPluginAst, createPluginAstSync } from "./plugins/ast"
export type { PluginAstCall, PluginAstExport, PluginAstFile, PluginAstFunction, PluginAstImport, PluginAstJsxElement, PluginAstOptions } from "./plugins/ast"
export { allUniqueStrings, implies, inRange, isNonEmptyText, isSortedAsc, isSubsetStrings, mutuallyExclusive } from "./predicates"
export { DEFAULT_UI_TRUST_BOUNDARY, computeDigest, createReceipt, formatReceiptMarkdown, formatReceiptText, verifyEngineReceipt } from "./receipt"
export type { EngineKind, EngineReceipt, ProofBound, ProofLevel, ReceiptClaim, ReceiptEngine, ReceiptFinding, TrustBoundaryItem, VerificationReceipt } from "./receipt"
export type { SurfaceControlBox, SurfaceDriver, SurfaceFocusSnapshot, SurfaceGeometrySnapshot, UiFrameworkAdapter } from "./surface"
