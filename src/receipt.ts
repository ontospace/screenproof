// lemmascript-exempt(io-adapter): ProofLevel taxonomy, unforgeable WeakMap-backed EngineReceipt tokens, and honest VerificationReceipt formatting.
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

/** Execution engine identifier recorded in a receipt. */
export type ReceiptEngine = "blood-browser" | "chromium" | "bayleaf" | "z3" | "native" | "headless"

/** Kind of internal engine allowed to mint capability receipts. */
export type EngineKind = "bayleaf" | "smt" | "interval" | "model-checker" | "browser" | "dfa"

/** Opaque unforgeable receipt token minted only by trusted Screenproof engines. */
export interface EngineReceipt {
  readonly __engineReceipt: unique symbol
  readonly ruleId: string
  readonly engine: EngineKind
  readonly status: "unsat" | "verified" | "proved" | "checked" | "inconclusive"
  readonly queryDigest: string
  readonly assertionCount: number
}

interface ReceiptMeta {
  readonly ruleId: string
  readonly engine: EngineKind
  readonly status: "unsat" | "verified" | "proved" | "checked" | "inconclusive"
  readonly queryDigest: string
  readonly assertionCount: number
}

const RECEIPT_STORE = new WeakMap<object, ReceiptMeta>()

/** Compute a deterministic FNV-1a digest for receipt and cache keying. */
export const computeDigest = (text: string): string => {
  let h = 2166136261
  for (let i = 0; i < text.length; i += 1) {
    h ^= text.charCodeAt(i)
    h = Math.imul(h, 16777619)
  }
  return `sp1-${(h >>> 0).toString(16).padStart(8, "0")}`
}

/** Mint a frozen, unforgeable `EngineReceipt` token bound to one rule and engine result. */
export const mintEngineReceipt = (meta: ReceiptMeta): EngineReceipt => {
  const token = Object.freeze({
    ruleId: meta.ruleId,
    engine: meta.engine,
    status: meta.status,
    queryDigest: meta.queryDigest,
    assertionCount: meta.assertionCount,
  }) as unknown as EngineReceipt
  RECEIPT_STORE.set(token as unknown as object, { ...meta })
  return token
}

/** Validate an `EngineReceipt` token against the unexported WeakMap, rule ID, and non-vacuous assertion count. */
export const verifyEngineReceipt = (
  receipt: unknown,
  expectedRuleId: string,
  allowedEngines: readonly EngineKind[]
): { readonly ok: true; readonly meta: ReceiptMeta } | { readonly ok: false; readonly reason: string } => {
  if (typeof receipt !== "object" || receipt === null) return { ok: false, reason: "missing engine receipt" }
  const meta = RECEIPT_STORE.get(receipt)
  if (meta === undefined) return { ok: false, reason: "forged or untrusted engine receipt" }
  if (meta.ruleId !== expectedRuleId) return { ok: false, reason: `receipt rule mismatch (${meta.ruleId} !== ${expectedRuleId})` }
  if (!allowedEngines.includes(meta.engine)) return { ok: false, reason: `engine ${meta.engine} cannot back this proof level` }
  if (meta.assertionCount < 1) return { ok: false, reason: "vacuous receipt with assertionCount < 1" }
  if (meta.status === "inconclusive") return { ok: false, reason: "inconclusive engine status" }
  return { ok: true, meta }
}

/** One item verified by Screenproof. */
export interface ReceiptClaim {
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
  readonly severity: "error" | "warning" | "inconclusive"
  readonly code: string
  readonly location: string
  readonly message: string
  readonly level?: ProofLevel
  readonly counterexample?: string
  readonly replayToken?: string
}

/** Versioned verification receipt combining proved claims and explicit trust boundaries. */
export interface VerificationReceipt {
  readonly version: 1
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

/** Build a `VerificationReceipt` with a proved pass/fail verdict and deterministic digest. */
export const createReceipt = (input: {
  readonly target: string
  readonly proved: readonly ReceiptClaim[]
  readonly trustBoundary?: readonly TrustBoundaryItem[]
  readonly findings?: readonly ReceiptFinding[]
  readonly failedCheckCount?: number
  readonly engine?: ReceiptEngine
}): VerificationReceipt => {
  const findings = input.findings ?? []
  let errors = 0
  let inconclusive = false
  for (const f of findings) {
    if (f.severity === "error") errors += 1
    if (f.severity === "inconclusive") inconclusive = true
  }
  const passed = receiptPassed(errors, input.failedCheckCount ?? 0)
  const digest = computeDigest(JSON.stringify({ target: input.target, passed, inconclusive, engine: input.engine, proved: input.proved, findings }))
  return {
    version: 1,
    target: input.target,
    passed,
    inconclusive,
    ...(input.engine !== undefined ? { engine: input.engine } : {}),
    digest,
    proved: input.proved,
    trustBoundary: input.trustBoundary ?? DEFAULT_UI_TRUST_BOUNDARY,
    findings,
  }
}

/** Render a `VerificationReceipt` as Markdown. */
export const formatReceiptMarkdown = (receipt: VerificationReceipt): string => {
  const status = receipt.passed ? (receipt.inconclusive ? "PASS (WITH INCONCLUSIVE)" : "PASS") : "FAIL"
  const lines: string[] = [`# Screenproof Receipt: ${receipt.target} (${status})`, ""]
  lines.push(`Digest: \`${receipt.digest}\``, "", "## Proved claims", "")
  lines.push("| Subject | Property | Level | Detail |", "| --- | --- | --- | --- |")
  for (const item of receipt.proved) lines.push(`| ${item.subject} | ${item.property} | \`${item.level}\` | ${item.detail} |`)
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
  const status = receipt.passed ? (receipt.inconclusive ? "PASS (inconclusive items)" : "PASS") : "FAIL"
  const lines: string[] = [`Screenproof ${status}: ${receipt.target} (${receipt.proved.length} claim(s), ${receipt.findings.length} finding(s))`]
  for (const item of receipt.proved) lines.push(`  [${item.level}] ${item.subject}: ${item.property}`)
  for (const f of receipt.findings) lines.push(`  ${f.severity.toUpperCase()} ${f.code} (${f.location}): ${f.message}`)
  return `${lines.join("\n")}\n`
}
