import { dedupeExactFindings } from "./receipt-findings"
// ProofLevel taxonomy, opaque WeakMap-backed EngineReceipt tokens, and VerificationReceipt formatting.
import { receiptPassed } from "./machine-rules"

/** Exact assurance level recorded for every verified claim. */
export type ProofLevel =
  | "smt-proved"
  | "interval-proved"
  | "model-checked"
  | "bounded-model-checked"
  | "static-ir-proved"
  | "certifying-runtime"
  | "property-checked"
  | "runtime-monitored"
  | "oracle-checked"
  | "ast-pattern"
  /** Diagnostic only. No verification result exists for this target. */
  | "unverified"

/** Execution engine identifier recorded in a receipt. */
export type ReceiptEngine = "blood-browser" | "chromium" | "bayleaf" | "z3" | "native" | "headless"

/** Kind of internal engine allowed to mint capability receipts. */
export type EngineKind = "bayleaf" | "smt" | "interval" | "model-checker" | "browser" | "dfa"

/** Opaque capability receipt token minted only by trusted Screenproof engines. */
export interface EngineReceipt {
  readonly __engineReceipt: unique symbol
  readonly ruleId: string
  readonly engine: EngineKind
  readonly status: "unsat" | "sat" | "verified" | "proved" | "checked" | "inconclusive"
  readonly projection?: "holds" | "violated"
  readonly queryDigest: string
  readonly assertionCount: number
}

interface ReceiptMeta {
  readonly ruleId: string
  readonly engine: EngineKind
  readonly status: "unsat" | "sat" | "verified" | "proved" | "checked" | "inconclusive"
  readonly projection?: "holds" | "violated"
  readonly queryDigest: string
  readonly assertionCount: number
}

let issued = 0
const RECEIPT_STORE = new WeakMap<object, ReceiptMeta & { readonly issued: number }>()
export const receiptCursor = (): number => issued

const SHA256_K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
  0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
  0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
])

const rotr = (n: number, bits: number): number => (n >>> bits) | (n << (32 - bits))

/** Encode a JS string as UTF-8 bytes without relying on environment globals. */
const utf8Bytes = (text: string): Uint8Array => {
  const out: number[] = []
  for (let i = 0; i < text.length; i += 1) {
    let cp = text.charCodeAt(i)
    if (cp >= 0xd800 && cp <= 0xdbff && i + 1 < text.length) {
      const lo = text.charCodeAt(i + 1)
      if (lo >= 0xdc00 && lo <= 0xdfff) {
        cp = 0x10000 + ((cp - 0xd800) << 10) + (lo - 0xdc00)
        i += 1
      }
    }
    if (cp < 0x80) out.push(cp)
    else if (cp < 0x800) out.push(0xc0 | (cp >> 6), 0x80 | (cp & 0x3f))
    else if (cp < 0x10000) out.push(0xe0 | (cp >> 12), 0x80 | ((cp >> 6) & 0x3f), 0x80 | (cp & 0x3f))
    else out.push(0xf0 | (cp >> 18), 0x80 | ((cp >> 12) & 0x3f), 0x80 | ((cp >> 6) & 0x3f), 0x80 | (cp & 0x3f))
  }
  return Uint8Array.from(out)
}

/** Pure-TypeScript browser-safe synchronous SHA-256 hex digest (FIPS 180-4). */
const sha256Hex = (text: string): string => {
  const bytes = utf8Bytes(text)
  const bitLen = bytes.length * 8
  const paddedLen = Math.ceil((bytes.length + 9) / 64) * 64
  const padded = new Uint8Array(paddedLen)
  padded.set(bytes)
  padded[bytes.length] = 0x80
  const view = new DataView(padded.buffer)
  view.setUint32(paddedLen - 8, Math.floor(bitLen / 0x100000000), false)
  view.setUint32(paddedLen - 4, bitLen >>> 0, false)

  let h0 = 0x6a09e667
  let h1 = 0xbb67ae85
  let h2 = 0x3c6ef372
  let h3 = 0xa54ff53a
  let h4 = 0x510e527f
  let h5 = 0x9b05688c
  let h6 = 0x1f83d9ab
  let h7 = 0x5be0cd19
  const w = new Uint32Array(64)

  for (let offset = 0; offset < paddedLen; offset += 64) {
    for (let i = 0; i < 16; i += 1) w[i] = view.getUint32(offset + i * 4, false)
    for (let i = 16; i < 64; i += 1) {
      const w15 = w[i - 15] ?? 0
      const w2 = w[i - 2] ?? 0
      const s0 = rotr(w15, 7) ^ rotr(w15, 18) ^ (w15 >>> 3)
      const s1 = rotr(w2, 17) ^ rotr(w2, 19) ^ (w2 >>> 10)
      w[i] = ((w[i - 16] ?? 0) + s0 + (w[i - 7] ?? 0) + s1) >>> 0
    }
    let a = h0
    let b = h1
    let c = h2
    let d = h3
    let e = h4
    let f = h5
    let g = h6
    let h = h7
    for (let i = 0; i < 64; i += 1) {
      const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)
      const ch = (e & f) ^ (~e & g)
      const t1 = (h + S1 + ch + (SHA256_K[i] ?? 0) + (w[i] ?? 0)) >>> 0
      const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)
      const maj = (a & b) ^ (a & c) ^ (b & c)
      const t2 = (S0 + maj) >>> 0
      h = g
      g = f
      f = e
      e = (d + t1) >>> 0
      d = c
      c = b
      b = a
      a = (t1 + t2) >>> 0
    }
    h0 = (h0 + a) >>> 0
    h1 = (h1 + b) >>> 0
    h2 = (h2 + c) >>> 0
    h3 = (h3 + d) >>> 0
    h4 = (h4 + e) >>> 0
    h5 = (h5 + f) >>> 0
    h6 = (h6 + g) >>> 0
    h7 = (h7 + h) >>> 0
  }
  return [h0, h1, h2, h3, h4, h5, h6, h7].map((x) => x.toString(16).padStart(8, "0")).join("")
}

/** Compute a deterministic SHA-256 digest for receipt and cache keying (`sp1-` prefix preserved for compatibility). */
export const computeDigest = (text: string): string => `sp1-${sha256Hex(text)}`

const isEngineReceipt = (value: unknown): value is EngineReceipt => typeof value === "object" && value !== null && RECEIPT_STORE.has(value)

/** Mint a frozen `EngineReceipt` token bound to one rule and engine result. */
export const mintEngineReceipt = (meta: ReceiptMeta): EngineReceipt => {
  const raw = Object.freeze({
    ruleId: meta.ruleId,
    ...(meta.projection === undefined ? {} : { projection: meta.projection }),
    engine: meta.engine,
    status: meta.status,
    queryDigest: meta.queryDigest,
    assertionCount: meta.assertionCount,
  })
  RECEIPT_STORE.set(raw, { ...meta, issued: ++issued })
  if (!isEngineReceipt(raw)) throw new Error("Failed to mint EngineReceipt.")
  return raw
}

const classifyReceiptMetaFailure = (ruleId: string, expectedRuleId: string, engineAllowed: boolean, assertionCount: number, status: string): string => {
  //@ ensures ruleId != expectedRuleId ==> \result == "rule-mismatch"
  //@ ensures (ruleId == expectedRuleId && !engineAllowed) ==> \result == "disallowed-engine"
  //@ ensures (ruleId == expectedRuleId && engineAllowed && !(assertionCount >= 1)) ==> \result == "vacuous"
  //@ ensures (ruleId == expectedRuleId && engineAllowed && assertionCount >= 1 && status == "inconclusive") ==> \result == "inconclusive"
  //@ ensures (ruleId == expectedRuleId && engineAllowed && assertionCount >= 1 && status != "inconclusive") ==> \result == "ok"
  if (ruleId !== expectedRuleId) return "rule-mismatch"
  if (!engineAllowed) return "disallowed-engine"
  if (!(assertionCount >= 1)) return "vacuous"
  if (status === "inconclusive") return "inconclusive"
  return "ok"
}

/** Validate an `EngineReceipt` token against the unexported WeakMap, rule ID, and non-vacuous assertion count. */
export const verifyEngineReceipt = (
  receipt: unknown,
  expectedRuleId: string,
  allowedEngines: readonly EngineKind[],
  issuedAfter = 0
): { readonly ok: true; readonly meta: ReceiptMeta } | { readonly ok: false; readonly reason: string } => {
  if (typeof receipt !== "object" || receipt === null) return { ok: false, reason: "missing engine receipt" }
  const meta = RECEIPT_STORE.get(receipt)
  if (meta === undefined) return { ok: false, reason: "forged or untrusted engine receipt" }
  if (meta.issued <= issuedAfter) return { ok: false, reason: "receipt predates the current invocation" }
  if (!Number.isSafeInteger(meta.assertionCount)) return { ok: false, reason: "invalid assertion count" }
  const verdict = classifyReceiptMetaFailure(meta.ruleId, expectedRuleId, allowedEngines.includes(meta.engine), meta.assertionCount, meta.status)
  if (verdict === "rule-mismatch") return { ok: false, reason: `receipt rule mismatch (${meta.ruleId} !== ${expectedRuleId})` }
  if (verdict === "disallowed-engine") return { ok: false, reason: `engine ${meta.engine} cannot back this proof level` }
  if (verdict === "vacuous") return { ok: false, reason: "vacuous receipt with assertionCount < 1" }
  if (verdict === "inconclusive") return { ok: false, reason: "inconclusive engine status" }
  const { issued: _issued, ...evidence } = meta
  return { ok: true, meta: evidence }
}

/** One item verified by Screenproof. */
export type ProofBound = { readonly dimension: string; readonly min: number; readonly max: number } | { readonly dimension: string; readonly values: readonly number[] }

export const formatProofBounds = (item: ReceiptClaim): string =>
  (item.bounds ?? [])
    .map((b) => ("values" in b ? `${b.dimension} in {${b.values.join(", ")}}` : b.min === 0 ? `${b.dimension} ≤ ${b.max}` : `${b.min} ≤ ${b.dimension} ≤ ${b.max}`))
    .join(", ")

export interface ReceiptClaim {
  /** Domain restrictions carried from the engine, distinct from an interrupted search. */
  readonly bounds?: readonly ProofBound[]
  /** Evidence from a concrete solver invocation, where applicable. */
  readonly receipt?: EngineReceipt
  /** All checked obligations for a claim spanning more than one query. */
  readonly receipts?: readonly EngineReceipt[]
  /** The owning rule when the subject identifies a site or a model. */
  readonly ruleId?: string
  /** Structured source location for incremental verification and review. */
  readonly file?: string
  readonly line?: number
  readonly subject: string
  readonly property: string
  readonly level: ProofLevel
  readonly detail: string
}

/** One surface explicitly outside the formal proof boundary. */
export interface TrustBoundaryItem {
  readonly surface: string
  readonly reason: string
  readonly mitigation: string
}

/** One finding attached to a verification receipt. */
export interface ReceiptFinding {
  /** Evidence from a concrete solver invocation, where applicable. */
  readonly receipt?: EngineReceipt
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: string
  readonly location: string
  readonly column?: number
  readonly endLine?: number
  readonly endColumn?: number
  readonly message: string
  readonly remediation?: string
  readonly level?: ProofLevel
  readonly counterexample?: string
  readonly replayToken?: string
  readonly meta?: Readonly<Record<string, unknown>>
}

/** Versioned verification receipt combining proved claims and explicit trust boundaries. */
export interface VerificationReceipt {
  readonly schemaVersion: 1
  readonly target: string
  readonly passed: boolean
  readonly inconclusive: boolean
  readonly engine?: ReceiptEngine
  readonly digest: string
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly findings: readonly ReceiptFinding[]
}

/** Default trust-boundary disclosures applicable to TypeScript UIs. */
export const DEFAULT_UI_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "CSS layout and browser engine rendering",
    reason: "SMT solvers model declarative constraints rather than native Blink/Gecko/WebKit internals.",
    mitigation: "Combine LinearConstraint checks with @ontoapp/screenproof/browser (--engine chromium for strict parity).",
  },
  {
    surface: "External network and third-party scripts",
    reason: "Remote APIs and unbundled third-party scripts sit outside static analysis.",
    mitigation: "Use FaultTransport, capability manifests, and server-side authorization.",
  },
]

const cmpCodeUnits = (a: string, b: string): number => (a < b ? -1 : a > b ? 1 : 0)
const claimKey = (c: ReceiptClaim): string => JSON.stringify([c.subject, c.property, c.level, c.detail, c.ruleId, c.file, c.line, c.bounds])
const boundaryKey = (t: TrustBoundaryItem): string => JSON.stringify([t.surface, t.reason, t.mitigation])
const sortByKey = <T>(items: readonly T[], key: (item: T) => string): readonly T[] =>
  items
    .map((item) => [key(item), item] as const)
    .sort((a, b) => cmpCodeUnits(a[0], b[0]))
    .map(([, item]) => item)

/** Keep per-site results when independent inputs disagree. A claim for the
 * entire rule can only survive if all contributing phases have passed. */
export const scopedClaims = (claims: readonly ReceiptClaim[], findings: readonly ReceiptFinding[]): readonly ReceiptClaim[] => {
  if (findings.length === 0) return claims
  const blocked = new Set(findings.map((f) => f.code))
  return claims.filter((claim) => {
    const id = claim.ruleId ?? claim.subject
    return claim.subject !== id || (!blocked.has(id) && !blocked.has(id + "/invalid-options"))
  })
}

/** Build a `VerificationReceipt` with a proved pass/fail verdict and a digest independent of claim arrival order. */
export const createReceipt = (input: {
  readonly target: string
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary?: readonly TrustBoundaryItem[]
  readonly findings?: readonly ReceiptFinding[]
  readonly failedCheckCount?: number
  readonly engine?: ReceiptEngine
}): VerificationReceipt => {
  const findings = dedupeExactFindings(input.findings ?? [])
  let errors = 0
  let inconclusive = false
  for (const f of findings) {
    if (f.severity === "error") errors += 1
    if (f.severity === "inconclusive") inconclusive = true
  }
  const passed = receiptPassed(errors, input.failedCheckCount ?? 0)
  const proved = sortByKey(scopedClaims(input.proved, findings), claimKey)
  const trustBoundary = sortByKey(input.trustBoundary ?? DEFAULT_UI_TRUST_BOUNDARY, boundaryKey)
  const digest = computeDigest(JSON.stringify({ target: input.target, passed, inconclusive, engine: input.engine, proved, trustBoundary, findings }))
  return {
    schemaVersion: 1,
    target: input.target,
    passed,
    inconclusive,
    ...(input.engine !== undefined ? { engine: input.engine } : {}),
    digest,
    proved,
    trustBoundary,
    findings,
  }
}

const formatReceiptStatus = (passed: boolean, inconclusive: boolean, compact: boolean): string => {
  //@ ensures !passed ==> \result == "FAIL"
  //@ ensures (passed && !inconclusive) ==> \result == "PASS"
  //@ ensures (passed && inconclusive && compact) ==> \result == "PASS (inconclusive items)"
  //@ ensures (passed && inconclusive && !compact) ==> \result == "PASS (WITH INCONCLUSIVE)"
  if (!passed) return "FAIL"
  if (!inconclusive) return "PASS"
  return compact ? "PASS (inconclusive items)" : "PASS (WITH INCONCLUSIVE)"
}

/** Render a `VerificationReceipt` as Markdown. */
export const formatReceiptMarkdown = (receipt: VerificationReceipt): string => {
  const status = formatReceiptStatus(receipt.passed, receipt.inconclusive, false)
  const lines: string[] = [`# Screenproof Receipt: ${receipt.target} (${status})`, ""]
  lines.push(`Digest: \`${receipt.digest}\``, "", "## Proved claims", "")
  lines.push("| Subject | Property | Level | Detail |", "| --- | --- | --- | --- |")
  for (const item of receipt.proved) {
    const limits = formatProofBounds(item)
    lines.push(`| ${item.subject} | ${item.property} | \`${item.level}\`${limits ? " (" + limits + ")" : ""} | ${item.detail} |`)
  }
  lines.push("", "## Trust boundary", "")
  lines.push("| Surface | Reason | Mitigation |", "| --- | --- | --- |")
  for (const item of receipt.trustBoundary) lines.push(`| ${item.surface} | ${item.reason} | ${item.mitigation} |`)
  if (receipt.findings.length > 0) {
    lines.push("", "## Findings", "")
    for (const f of receipt.findings) lines.push(`- **${f.severity.toUpperCase()}** \`${f.code}\` (${f.location}): ${f.message}`)
  }
  return `${lines.join("\n")}\n`
}

/** Render a `VerificationReceipt` as compact terminal text. */
export const formatReceiptText = (receipt: VerificationReceipt): string => {
  const status = formatReceiptStatus(receipt.passed, receipt.inconclusive, true)
  const lines: string[] = [`Screenproof ${status}: ${receipt.target} (${receipt.proved.length} claim(s), ${receipt.findings.length} finding(s))`]
  for (const item of receipt.proved) {
    const scope = formatProofBounds(item)
    lines.push(`  [${item.level}${scope ? ", " + scope : ""}] ${item.subject}: ${item.property}`)
  }
  for (const f of receipt.findings) lines.push(`  ${f.severity.toUpperCase()} ${f.code} (${f.location}): ${f.message}`)
  return `${lines.join("\n")}\n`
}
