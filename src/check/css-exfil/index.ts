// P26 CSS exfiltration surface checker for sensitive selector matching and external url()/@import/@font-face stripping.
import { readCssRequests, type CssRange, type CssRequest, type CssRequests } from "../../lang/css/requests"
import type { ProofLevel } from "../../receipt"

export interface CssExfilPolicy {
  /** Attribute names holding secret/PII/CSRF/token values that must never be selector-matchable alongside untrusted CSS. */
  readonly sensitiveAttributes?: readonly string[]
  /** Whether untrusted/user CSS is present on the same document/scope. */
  readonly hasUntrustedCss: boolean
  /** DOM attributes exposed on elements in scope (for proving non-exposure when user CSS is allowed). */
  readonly exposedDomAttributes?: readonly string[]
  /** Allow fragment-only local `url(#id)` references. */
  readonly allowLocalFragmentUrls?: boolean
  /** Allow safe raster `data:image/(png|jpeg|webp|gif);base64,...` URLs (never SVG). */
  readonly allowSafeDataImages?: boolean
}

export type CssExfilFindingCode =
  | "sensitive-attribute-exposed"
  | "sensitive-attribute-selector"
  | "external-url-fetch"
  | "external-import"
  | "external-font-face"
  | "external-image-set"
  | "obfuscated-css-url"
  | "unresolved-css"

export interface CssExfilFinding {
  readonly code: CssExfilFindingCode
  /** `inconclusive` marks CSS whose requests cannot be determined. It is never a pass. */
  readonly severity: "error" | "warn" | "inconclusive"
  readonly message: string
  readonly snippet: string
  /** The one-based line in the checked CSS. A finding about the document has no line. */
  readonly line?: number
}

export interface CssExfilReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly CssExfilFinding[]
  readonly sanitizedCss: string
  readonly strippedCount: number
}

const DEFAULT_SENSITIVE_ATTRS: readonly string[] = [
  "value",
  "nonce",
  "data-token",
  "data-csrf",
  "data-secret",
  "data-pii",
  "data-api-key",
  "data-session",
  "data-auth",
  "data-email",
  "data-ssn",
  "data-password",
]

const SENSITIVE_NAME_RE = /(?:secret|token|csrf|nonce|password|api[-_]?key|ssn|pii|session|auth)/i

const isSafeUrl = (raw: string, policy: CssExfilPolicy): boolean => {
  const target = raw.trim()
  if (target.length === 0) return true
  if (policy.allowLocalFragmentUrls !== false && target.startsWith("#")) return true
  return policy.allowSafeDataImages === true && /^data:image\/(?:png|jpeg|jpg|webp|gif);base64,[a-z0-9+/=]+$/i.test(target)
}

const isSensitiveAttr = (attrName: string, sensitiveSet: ReadonlySet<string>): boolean => {
  const lower = attrName.trim().toLowerCase()
  return sensitiveSet.has(lower) || SENSITIVE_NAME_RE.test(lower)
}

interface Cut extends CssRange {
  readonly replacement: string
}

/** Remove source ranges. A range inside a larger removed range has no separate effect. */
const removeRanges = (css: string, cuts: readonly Cut[]): string => {
  let text = ""
  let at = 0
  for (const { start, end, replacement } of [...cuts].sort((a, b) => a.start - b.start || b.end - a.end)) {
    if (start < at) continue
    text += css.slice(at, start) + replacement
    at = end
  }
  return text + css.slice(at)
}

/**
 * Verify P26 CSS exfiltration surface invariants and strip external fetches
 * (`url()`, `src()`, `@import`, `@font-face` external `src`, `image-set()`) from dynamic CSS.
 * The parser supplies each selector, string and URL, so text in strings and comments is not a request.
 */
export const verifyCssExfilSurface = (css: string, policy: CssExfilPolicy): CssExfilReport => {
  const findings: CssExfilFinding[] = []
  const cuts: Cut[] = []
  const sensitive = new Set((policy.sensitiveAttributes ?? DEFAULT_SENSITIVE_ATTRS).map((attribute) => attribute.toLowerCase()))
  const report = (code: CssExfilFindingCode, at: CssRange, message: string, severity: CssExfilFinding["severity"] = "error"): void => {
    findings.push({ code, severity, message, snippet: css.slice(at.start, at.end).trim().slice(0, 120), line: at.line })
  }
  const cut = (at: CssRange, replacement = ""): void => void cuts.push({ ...at, replacement })

  if (policy.hasUntrustedCss)
    for (const attribute of policy.exposedDomAttributes ?? [])
      if (isSensitiveAttr(attribute, sensitive))
        findings.push({
          code: "sensitive-attribute-exposed",
          severity: "error",
          message: `Sensitive attribute "${attribute}" is exposed in the DOM alongside untrusted/user CSS.`,
          snippet: `[${attribute}]`,
        })

  const finish = (sanitizedCss: string): CssExfilReport => ({
    ok: findings.length === 0,
    proofLevel: findings.some(({ severity }) => severity === "inconclusive") ? "unverified" : "static-ir-proved",
    findings,
    sanitizedCss,
    strippedCount: cuts.length,
  })

  let surface: CssRequests
  try {
    surface = readCssRequests(css)
  } catch (error) {
    const whole = { start: 0, end: css.length, line: 1 }
    report("unresolved-css", whole, `The CSS parser cannot read the stylesheet: ${error instanceof Error ? error.message : String(error)}.`, "inconclusive")
    cut(whole)
    return finish("")
  }

  for (const attribute of surface.attributes)
    if (isSensitiveAttr(attribute.name, sensitive))
      report("sensitive-attribute-selector", attribute, `CSS selector matches sensitive attribute "${attribute.name}" (potential CSS value exfiltration oracle).`)

  for (const at of surface.imports) {
    report("external-import", at, "Dynamic CSS contains an @import directive capable of external fetch/exfiltration.")
    cut(at)
  }

  const unsafe = ({ targets }: CssRequest): string | undefined => targets.find((target) => !isSafeUrl(target, policy))
  const hidden = (request: CssRequest): void => {
    if (request.escaped) report("obfuscated-css-url", request, "CSS uses escape sequences to obfuscate a url() function.")
  }
  for (const font of surface.fonts) {
    font.requests.forEach(hidden)
    const external = font.requests.some((request) => unsafe(request) !== undefined)
    if (!external && !font.requests.some(({ dynamic }) => dynamic)) continue
    if (external)
      report(
        "external-font-face",
        font,
        `Dynamic CSS contains @font-face loading an external font URL.${font.limited ? " Its unicode-range makes the request an oracle for the characters in the page." : ""}`
      )
    else report("unresolved-css", font, "The source of an @font-face rule depends on a substitution function.", "inconclusive")
    cut(font)
  }

  for (const request of surface.requests) {
    hidden(request)
    const target = unsafe(request)
    if (target !== undefined) {
      if (request.notation.endsWith("image-set")) report("external-image-set", request, "Dynamic CSS contains image-set() referencing an external URL.")
      else report("external-url-fetch", request, `Dynamic CSS contains external ${request.notation}(${target.trim()}) fetch.`)
    } else if (request.dynamic) report("unresolved-css", request, `The URL of ${request.notation}() depends on a substitution function.`, "inconclusive")
    else continue
    cut(request, "none")
  }

  for (const at of surface.unread) {
    report("unresolved-css", at, "The CSS parser cannot read this text, which can contain a selector or a request.", "inconclusive")
    cut(at)
  }
  return finish(removeRanges(css, cuts).trim())
}
