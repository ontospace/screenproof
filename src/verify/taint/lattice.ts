// lemmascript-exempt(io-adapter): P19 PII/Secret taint lattice, classification rules, and audited declassifier helpers.

/** Security lattice label for P19 taint-to-sink analysis. */
export type TaintLabel =
  | { readonly kind: "public" }
  | { readonly kind: "internal" }
  | { readonly kind: "pii"; readonly tag: string }
  | { readonly kind: "auth-token" }
  | { readonly kind: "secret" }

/** Sink categories checked by P19 taint hygiene. */
export type TaintSinkKind = "url" | "storage" | "console" | "error-reporting" | "analytics" | "pre-submit-network"

/** Immutable set of taint labels propagated along data-flow edges. */
export type TaintSet = readonly TaintLabel[]

export const PUBLIC_TAINT: TaintSet = []

const LABEL_RANK: Readonly<Record<TaintLabel["kind"], number>> = {
  public: 0,
  internal: 1,
  pii: 2,
  "auth-token": 3,
  secret: 4,
}

/** Stable string key for deduplicating taint labels. */
export const taintKey = (label: TaintLabel): string => (label.kind === "pii" ? `pii:${label.tag.toLowerCase()}` : label.kind)

/** Human-readable representation of a taint set. */
export const formatTaintSet = (labels: TaintSet): string => {
  if (labels.length === 0) return "Public"
  return labels
    .map((l) => (l.kind === "pii" ? `PII(${l.tag})` : l.kind === "auth-token" ? "AuthToken" : l.kind === "secret" ? "Secret" : l.kind === "internal" ? "Internal" : "Public"))
    .join(" | ")
}

/** Return the lattice rank of a label. */
export const taintRank = (label: TaintLabel): number => LABEL_RANK[label.kind]

/** Return the highest-sensitivity label rank in a set. */
export const maxTaintRank = (labels: TaintSet): number => {
  let max = 0
  for (const label of labels) {
    const r = LABEL_RANK[label.kind]
    if (r > max) max = r
  }
  return max
}

/** Join two taint sets into a deduplicated union sorted by descending rank. */
export const joinTaint = (a: TaintSet, b: TaintSet): TaintSet => {
  if (a.length === 0) return b
  if (b.length === 0) return a
  const seen = new Map<string, TaintLabel>()
  for (const item of a) seen.set(taintKey(item), item)
  for (const item of b) seen.set(taintKey(item), item)
  return [...seen.values()].sort((x, y) => LABEL_RANK[y.kind] - LABEL_RANK[x.kind] || taintKey(x).localeCompare(taintKey(y)))
}

/** Structural equality for two taint sets. */
export const taintSetsEqual = (a: TaintSet, b: TaintSet): boolean => {
  if (a.length !== b.length) return false
  const keysA = new Set(a.map(taintKey))
  for (const item of b) {
    if (!keysA.has(taintKey(item))) return false
  }
  return true
}

/** Return true if the taint set contains PII, AuthToken, or Secret. */
export const isSensitiveTaint = (labels: TaintSet): boolean => maxTaintRank(labels) >= LABEL_RANK.pii

/** Maximum allowed taint rank per sink category. */
export const DEFAULT_SINK_MAX_RANK: Readonly<Record<TaintSinkKind, number>> = {
  url: LABEL_RANK.internal,
  storage: LABEL_RANK.internal,
  console: LABEL_RANK.internal,
  "error-reporting": LABEL_RANK.internal,
  analytics: LABEL_RANK.internal,
  "pre-submit-network": LABEL_RANK.internal,
}

/** Classify an identifier or property name into an initial taint label if it matches sensitive naming patterns. */
export const classifyIdentifierName = (name: string): TaintLabel | undefined => {
  if (/^(?:is|has|can|should|show|hide|toggle)[A-Z_]/.test(name)) return undefined
  if (
    /(?:Label|Count|Enabled|Disabled|Required|Valid|Invalid|Visible|Hidden|Placeholder|Hint|Error|Errors|Length|Size|Status|Msg|Message|Title|Icon|Checked|Focused|Touched|Dirty)$/.test(
      name
    )
  ) {
    return undefined
  }
  if (
    /(?:_label|_count|_enabled|_disabled|_required|_valid|_invalid|_visible|_hidden|_placeholder|_hint|_error|_errors|_length|_size|_status|_msg|_message|_title|_icon|_checked|_focused|_touched|_dirty)$/i.test(
      name
    )
  ) {
    return undefined
  }
  const lower = name.toLowerCase()
  if (/(?:^|_)(?:secret|apikey|api_key|privatekey|private_key|clientsecret|client_secret|password|passwd|pwd|cvv|cvc)(?:$|_)/.test(lower)) {
    return { kind: "secret" }
  }
  if (/secret|apikey|privatekey|password|passwd|creditcard|cardnumber/.test(lower)) {
    return { kind: "secret" }
  }
  if (/authtoken|auth_token|accesstoken|access_token|refreshtoken|refresh_token|idtoken|id_token|bearer|sessiontoken|session_token|jwt/.test(lower)) {
    return { kind: "auth-token" }
  }
  if (lower === "token" || lower === "authorization") {
    return { kind: "auth-token" }
  }
  if (/email/.test(lower)) return { kind: "pii", tag: "email" }
  if (/\bssn\b|socialsecurity|taxid|tax_id|nationalid/.test(lower)) return { kind: "pii", tag: "ssn" }
  if (/phone|mobile|tel(?:ephone)?/.test(lower)) return { kind: "pii", tag: "phone" }
  if (/dob|dateofbirth|birthdate|birthday/.test(lower)) return { kind: "pii", tag: "dob" }
  if (/address|passport|driverslicense|iban|bankaccount/.test(lower)) return { kind: "pii", tag: "identity" }
  if (lower === "pii") return { kind: "pii", tag: "generic" }
  return undefined
}

/** Parse an explicit `/* @taint ... *\/` annotation comment if present. */
export const parseTaintAnnotation = (text: string): TaintLabel | undefined => {
  const match = /@taint\s+(public|internal|auth-token|secret|pii(?::([a-zA-Z0-9_-]+))?)/i.exec(text)
  if (match === null) return undefined
  const raw = (match[1] ?? "").toLowerCase()
  if (raw === "public") return { kind: "public" }
  if (raw === "internal") return { kind: "internal" }
  if (raw === "auth-token") return { kind: "auth-token" }
  if (raw === "secret") return { kind: "secret" }
  if (raw.startsWith("pii")) return { kind: "pii", tag: match[2] ?? "generic" }
  return undefined
}

/** Audited declassifier configuration entry. */
export interface DeclassifierSpec {
  readonly name: string
  readonly auditRef: string
  readonly allows?: readonly TaintLabel["kind"][]
}

export const DEFAULT_DECLASSIFIERS: readonly DeclassifierSpec[] = [
  { name: "redactSecret", auditRef: "builtin:redact-secret", allows: ["secret", "auth-token", "pii", "internal"] },
  { name: "maskPii", auditRef: "builtin:mask-pii", allows: ["pii", "internal"] },
  { name: "hashForAnalytics", auditRef: "builtin:hash-analytics", allows: ["pii", "internal"] },
  { name: "declassifyForLog", auditRef: "builtin:declassify-log", allows: ["pii", "internal"] },
]

/** Check whether a call name matches an audited declassifier for the given taint set. */
export const matchDeclassifier = (callName: string, taint: TaintSet, declassifiers: readonly DeclassifierSpec[]): DeclassifierSpec | undefined => {
  for (const spec of declassifiers) {
    if (spec.auditRef.trim().length === 0) continue
    if (spec.name !== callName) continue
    if (spec.allows === undefined) return spec
    const allowed = new Set(spec.allows)
    if (taint.every((l) => allowed.has(l.kind))) return spec
  }
  return undefined
}
