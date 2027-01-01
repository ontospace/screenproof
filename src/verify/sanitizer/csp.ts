// Custom sanitizer spec verification and CSP Trusted Types alignment helpers.
import { verifySanitizer, type SanitizerReport, type SanitizerSpec } from "../../check/sanitizer/index"
import { parseCspDirective } from "./helpers"

export interface CspSanitizerFinding {
  readonly code: "custom-sanitizer-unsafe" | "csp-trusted-types-wildcard" | "missing-require-trusted-types" | "csp-trusted-types-mismatch"
  readonly severity: "error" | "warn"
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
export const checkCspTrustedTypes = (cspHeaders: readonly string[], createdPolicies: readonly string[]): CspSanitizerFinding[] => {
  const findings: CspSanitizerFinding[] = []
  let hasRequire = false
  const allowedPolicies = new Set<string>()
  for (const csp of cspHeaders) {
    const req = parseCspDirective(csp, "require-trusted-types-for")
    if (req !== undefined && req.toLowerCase().includes("'script'")) hasRequire = true
    const tt = parseCspDirective(csp, "trusted-types")
    if (tt !== undefined) {
      for (const tok of tt.split(/\s+/).filter((t) => t.length > 0)) {
        if (tok === "*") {
          findings.push({
            code: "csp-trusted-types-wildcard",
            severity: "error",
            location: "csp:trusted-types",
            message: "CSP trusted-types directive uses wildcard '*', defeating policy allowlisting.",
          })
        }
        allowedPolicies.add(tok)
      }
    }
  }
  if (!hasRequire) {
    findings.push({
      code: "missing-require-trusted-types",
      severity: "error",
      location: "csp:require-trusted-types-for",
      message: "CSP header omits `require-trusted-types-for 'script'`.",
    })
  }
  for (const p of createdPolicies) {
    if (p !== "<dynamic>" && allowedPolicies.size > 0 && !allowedPolicies.has(p) && !allowedPolicies.has("*")) {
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
