// lemmascript-exempt(io-adapter): P26 CSS exfiltration surface checker for sensitive selector matching and external url()/@import/@font-face stripping.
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

export interface CssExfilFinding {
  readonly code: CssExfilFindingCode
  readonly severity: "error" | "warn"
  readonly message: string
  readonly snippet: string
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

/** Decode CSS backslash hex escapes (e.g. `\75 rl(` -> `url(`) to block obfuscated exfiltration. */
const decodeCssEscapes = (css: string): string =>
  css
    .replace(/\\([0-9a-fA-F]{1,6})\s?/g, (_, hex: string) => {
      const code = Number.parseInt(hex, 16)
      if (!Number.isFinite(code) || code <= 0 || code > 0x10ffff) return ""
      return String.fromCodePoint(code)
    })
    .replace(/\\([^0-9a-fA-F\n])/g, "$1")

const isSafeUrl = (rawTarget: string, policy: CssExfilPolicy): boolean => {
  const target = rawTarget
    .trim()
    .replace(/^['"]|['"]$/g, "")
    .trim()
  if (target.length === 0) return true
  if (policy.allowLocalFragmentUrls !== false && target.startsWith("#")) return true
  if (policy.allowSafeDataImages === true && /^data:image\/(?:png|jpeg|jpg|webp|gif);base64,[a-z0-9+/=]+$/i.test(target)) {
    return true
  }
  return false
}

const isSensitiveAttr = (attrName: string, sensitiveSet: ReadonlySet<string>): boolean => {
  const lower = attrName.trim().toLowerCase()
  return sensitiveSet.has(lower) || SENSITIVE_NAME_RE.test(lower)
}

/**
 * Verify P26 CSS exfiltration surface invariants and strip external fetches
 * (`url()`, `@import`, `@font-face` external `src`, `image-set()`) from dynamic CSS.
 */
export const verifyCssExfilSurface = (css: string, policy: CssExfilPolicy): CssExfilReport => {
  const findings: CssExfilFinding[] = []
  const sensitiveSet = new Set((policy.sensitiveAttributes ?? DEFAULT_SENSITIVE_ATTRS).map((a) => a.toLowerCase()))

  // 1. Check DOM attribute exposure when untrusted CSS is allowed
  if (policy.hasUntrustedCss) {
    for (const attr of policy.exposedDomAttributes ?? []) {
      if (isSensitiveAttr(attr, sensitiveSet)) {
        findings.push({
          code: "sensitive-attribute-exposed",
          severity: "error",
          message: `Sensitive attribute "${attr}" is exposed in the DOM alongside untrusted/user CSS.`,
          snippet: `[${attr}]`,
        })
      }
    }
  }

  // Detect CSS escape obfuscation targeting url()
  const countUrlCalls = (input: string): number => (input.match(/\burl\s*\(/gi) ?? []).length
  const decodedCss = decodeCssEscapes(css)
  if (countUrlCalls(decodedCss) > countUrlCalls(css)) {
    findings.push({
      code: "obfuscated-css-url",
      severity: "error",
      message: "CSS uses hex escape sequences to obfuscate a url() function.",
      snippet: css.slice(0, 80),
    })
  }

  let working = decodedCss
  // Remove comments so hidden selectors/imports cannot hide behind comment splitting
  working = working.replace(/\/\*[\s\S]*?\*\//g, "")

  // 2. Scan attribute selectors (including inside :has(), :is(), :where(), :not())
  const attrSelectorRe = /\[\s*([a-zA-Z_][a-zA-Z0-9_:-]*)\s*(?:[~|^$*]?=\s*(?:"[^"]*"|'[^']*'|[^\]]*))?\]/g
  let attrMatch = attrSelectorRe.exec(working)
  while (attrMatch !== null) {
    const attrName = attrMatch[1] ?? ""
    if (isSensitiveAttr(attrName, sensitiveSet)) {
      findings.push({
        code: "sensitive-attribute-selector",
        severity: "error",
        message: `CSS selector matches sensitive attribute "${attrName}" (potential CSS value exfiltration oracle).`,
        snippet: attrMatch[0],
      })
    }
    attrMatch = attrSelectorRe.exec(working)
  }

  let strippedCount = 0

  // 3. Strip @import rules
  working = working.replace(/@import\s+[^;]+;?/gi, (match) => {
    strippedCount += 1
    findings.push({
      code: "external-import",
      severity: "error",
      message: "Dynamic CSS contains an @import directive capable of external fetch/exfiltration.",
      snippet: match.trim(),
    })
    return ""
  })

  // 4. Strip external @font-face src urls
  working = working.replace(/@font-face\s*\{[^}]*\}/gi, (block) => {
    const urlRe = /url\(\s*([^)]*)\s*\)/gi
    let hasExternal = false
    let m = urlRe.exec(block)
    while (m !== null) {
      if (!isSafeUrl(m[1] ?? "", policy)) {
        hasExternal = true
        break
      }
      m = urlRe.exec(block)
    }
    if (hasExternal) {
      strippedCount += 1
      findings.push({
        code: "external-font-face",
        severity: "error",
        message: "Dynamic CSS contains @font-face loading an external font URL.",
        snippet: block.trim().slice(0, 120),
      })
      return ""
    }
    return block
  })

  // 5. Strip external image-set() entries
  working = working.replace(/(?:-webkit-)?image-set\(([^)]*(?:\([^)]*\)[^)]*)*)\)/gi, (match, inner: string) => {
    if (/url\s*\(/i.test(inner) || /['"]\s*(?:https?:|\/\/)/i.test(inner)) {
      strippedCount += 1
      findings.push({
        code: "external-image-set",
        severity: "error",
        message: "Dynamic CSS contains image-set() referencing an external URL.",
        snippet: match.trim(),
      })
      return "none"
    }
    return match
  })

  // 6. Strip remaining external url() calls
  working = working.replace(/url\(\s*([^)]*)\s*\)/gi, (match, target: string) => {
    if (isSafeUrl(target, policy)) return match
    strippedCount += 1
    findings.push({
      code: "external-url-fetch",
      severity: "error",
      message: `Dynamic CSS contains external url(${target.trim()}) fetch.`,
      snippet: match.trim(),
    })
    return "none"
  })

  return {
    ok: findings.every((f) => f.severity !== "error"),
    proofLevel: "static-ir-proved",
    findings,
    sanitizedCss: working.trim(),
    strippedCount,
  }
}
