// Custom sanitizer spec verification and CSP Trusted Types alignment helpers.
import { verifySanitizer, type SanitizerReport, type SanitizerSpec } from "../../check/sanitizer/index"
import { cspValues, headerPolicies, type CspPolicy } from "../../check/headers/csp"

export interface CspSanitizerFinding {
  readonly code: "custom-sanitizer-unsafe" | "csp-trusted-types-wildcard" | "missing-require-trusted-types" | "csp-trusted-types-mismatch"
  readonly severity: "error" | "warn" | "inconclusive"
  readonly location: string
  readonly message: string
}

/** Verify declared custom sanitizer specs and register safe ones in `trustedSanitizers`. */
export const verifyCustomSanitizers = (specs: readonly SanitizerSpec[], trustedSanitizers: Set<string>, customSanitizerReports: SanitizerReport[]): CspSanitizerFinding[] => {
  const findings: CspSanitizerFinding[] = []
  for (const spec of specs) {
    const rep = verifySanitizer(spec)
    customSanitizerReports.push(rep)
    if (rep.ok) {
      trustedSanitizers.add(spec.name)
    } else {
      if (rep.inconclusive)
        findings.push({ code: "custom-sanitizer-unsafe", severity: "inconclusive", location: `sanitizer:${spec.name}`, message: rep.reason ?? "Incomplete rewrite check." })
      for (const f of rep.findings) {
        findings.push({
          code: "custom-sanitizer-unsafe",
          severity: "error",
          location: `sanitizer:${spec.name}`,
          message: f.message,
        })
      }
    }
  }
  return findings
}

/** Check HTTP Content-Security-Policy headers for Trusted Types alignment with created policies. */
export const checkCspTrustedTypes = (cspHeaders: readonly string[], createdPolicies: readonly string[]): CspSanitizerFinding[] =>
  checkTrustedTypesPolicies(cspHeaders.flatMap(headerPolicies), createdPolicies)

/** Check parsed policies, which can also come from meta elements. */
export const checkTrustedTypesPolicies = (policies: readonly CspPolicy[], createdPolicies: readonly string[]): CspSanitizerFinding[] => {
  const findings: CspSanitizerFinding[] = []
  let hasRequire = false
  // Enforcing policies apply together. A missing list is unrestricted,
  // while an empty list permits no names.
  const lists: Set<string>[] = []
  let wildcard = false
  for (const policy of policies) {
    if (cspValues(policy, "require-trusted-types-for")?.includes("'script'")) hasRequire = true
    const tt = policy.get("trusted-types")
    if (tt === undefined) continue
    const names = new Set(tt)
    if (names.has("*")) wildcard = true
    else lists.push(names)
  }
  if (wildcard && lists.length === 0)
    findings.push({ code: "csp-trusted-types-wildcard", severity: "error", location: "csp:trusted-types", message: "The effective Trusted Types policy permits any policy name." })
  if (!hasRequire) {
    findings.push({
      code: "missing-require-trusted-types",
      severity: "error",
      location: "csp:require-trusted-types-for",
      message: "CSP header omits `require-trusted-types-for 'script'`.",
    })
  }
  for (const p of createdPolicies) {
    if (p !== "<dynamic>" && lists.some((names) => !names.has(p))) {
      findings.push({
        code: "csp-trusted-types-mismatch",
        severity: "error",
        location: `csp:trusted-types:${p}`,
        message: `Created Trusted Types policy "${p}" is not listed in CSP trusted-types directive.`,
      })
    }
  }
  return findings
}
