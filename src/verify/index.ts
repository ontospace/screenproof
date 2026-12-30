// lemmascript-exempt(io-adapter): Prototype module kept or replaced in Waves 2-5.
export { auditBundleSecurity, auditJsxDirectory } from "./jsx-audit"
export type { AuditIssue, BuiltAsset, BundleSecurityReport, JsxAuditOptions, JsxAuditReport } from "./jsx-audit"
export {
  checkInvariantStrength,
  checkLemmaScriptSubset,
  isTautologicalInvariantSource,
  isUiMachineSource,
  readCompanionProof,
  synthesizePreservationHarness,
} from "./harness"
export type { InvariantStrengthReport, SubsetCheckResult, SynthesizedHarness } from "./harness"
export { verifyMachineFile, verifyProject } from "./runner"
export type { MachineVerificationResult, VerifyProjectOptions } from "./runner"
