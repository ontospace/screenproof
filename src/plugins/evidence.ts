import type { RuleDiagnostic } from "../kernel/types"

export const modelSeverity = (severity: "error" | "warning" | "inconclusive"): RuleDiagnostic["severity"] => (severity === "warning" ? "warn" : severity)
