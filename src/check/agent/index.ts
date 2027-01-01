// P27 AgentUIProof dual-lattice IFC, HITL single-use precedence, monotonic privilege, and citation grounding checker.
import type { ProofLevel } from "../../receipt"

export type IntegrityLevel = "untrusted" | "sanitized" | "tool-verified" | "user-approved" | "trusted-system"
export type ConfidentialityLevel = "public" | "internal" | "confidential" | "secret"
export type PrivilegeLevel = "read-only" | "draft" | "scoped-write" | "admin"

const INTEGRITY_RANK: Readonly<Record<IntegrityLevel, number>> = {
  untrusted: 0,
  sanitized: 1,
  "tool-verified": 2,
  "user-approved": 3,
  "trusted-system": 4,
}

const CONF_RANK: Readonly<Record<ConfidentialityLevel, number>> = {
  public: 0,
  internal: 1,
  confidential: 2,
  secret: 3,
}

const PRIV_RANK: Readonly<Record<PrivilegeLevel, number>> = {
  "read-only": 0,
  draft: 1,
  "scoped-write": 2,
  admin: 3,
}

export interface DualLabel {
  readonly integrity: IntegrityLevel
  readonly confidentiality: ConfidentialityLevel
}

export interface DataArtifact {
  readonly id: string
  readonly label: DualLabel
  readonly source: "llm" | "tool" | "web" | "rag" | "user" | "system"
  readonly content?: string
  readonly declassifiedBy?: { readonly policy: string; readonly approver: string }
}

export type SinkKind = "control-flow" | "exec" | "sql" | "send-email" | "payment" | "delete" | "write-file" | "dom-html" | "network-egress"

export interface DataFlowEdge {
  readonly fromId: string
  readonly sinkKind: SinkKind
  readonly sinkId: string
  readonly requiredIntegrity: IntegrityLevel
  readonly maxConfidentiality: ConfidentialityLevel
  readonly endorsed?: { readonly policy: string; readonly validator: string }
  readonly declassified?: { readonly policy: string; readonly approver: string }
}

export interface HitlApprovalEvent {
  readonly kind: "hitl-approve"
  readonly step: number
  readonly actionId: string
  readonly canonicalArgsDigest: string
  readonly singleUseNonce: string
}

export interface ActionExecEvent {
  readonly kind: "action-exec"
  readonly step: number
  readonly actionId: string
  readonly canonicalArgsDigest: string
  readonly singleUseNonce: string
  readonly privileged: boolean
}

export interface PrivilegeChangeEvent {
  readonly kind: "privilege-change"
  readonly step: number
  readonly nextPrivilege: PrivilegeLevel
  readonly userGrantId?: string
}

export interface CitationClaim {
  readonly claimId: string
  readonly text: string
  readonly citations: readonly { readonly sourceId: string; readonly quote?: string }[]
}

export interface SourceDocument {
  readonly id: string
  readonly content: string
}

export interface AgentTraceInput {
  readonly initialPrivilege: PrivilegeLevel
  readonly artifacts: readonly DataArtifact[]
  readonly flows: readonly DataFlowEdge[]
  readonly events: readonly (HitlApprovalEvent | ActionExecEvent | PrivilegeChangeEvent)[]
  readonly sources?: readonly SourceDocument[]
  readonly claims?: readonly CitationClaim[]
}

export type AgentFindingCode =
  | "integrity-violation"
  | "confidentiality-violation"
  | "hitl-missing-approval"
  | "hitl-arg-digest-mismatch"
  | "hitl-nonce-replay"
  | "hitl-out-of-order"
  | "privilege-escalation"
  | "citation-unknown-source"
  | "citation-quote-mismatch"
  | "citation-missing"

export interface AgentFinding {
  readonly code: AgentFindingCode
  readonly severity: "error"
  readonly subject: string
  readonly message: string
  readonly counterexample?: string
}

export interface AgentReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly AgentFinding[]
}

const canonicalizeJson = (value: unknown): string => {
  if (value === null || typeof value !== "object") return JSON.stringify(value)
  if (Array.isArray(value)) return `[${value.map((item) => canonicalizeJson(item)).join(",")}]`
  const rec = value as Record<string, unknown>
  const keys = Object.keys(rec).sort()
  return `{${keys.map((k) => `${JSON.stringify(k)}:${canonicalizeJson(rec[k])}`).join(",")}}`
}

/**
 * Compute a deterministic, portable digest of canonical sorted-key JSON arguments
 * for binding HITL approvals to exact action invocations.
 */
export const computeCanonicalArgsDigest = (args: unknown): string => {
  const text = canonicalizeJson(args)
  let h1 = 2166136261
  let h2 = 0x9e3779b9
  for (let i = 0; i < text.length; i += 1) {
    const ch = text.charCodeAt(i)
    h1 ^= ch
    h1 = Math.imul(h1, 16777619)
    h2 ^= ch + ((h2 << 6) | (h2 >>> 26))
    h2 = Math.imul(h2, 2246822507)
  }
  const part1 = (h1 >>> 0).toString(16).padStart(8, "0")
  const part2 = (h2 >>> 0).toString(16).padStart(8, "0")
  return `arg1-${part1}${part2}`
}

const normalizeWs = (text: string): string => text.replace(/\s+/g, " ").trim().toLowerCase()

const hasNonEmptyPair = (entry: { readonly policy: string } | undefined, second: string | undefined): boolean =>
  entry !== undefined && entry.policy.length > 0 && second !== undefined && second.length > 0

const checkDualLatticeFlows = (input: AgentTraceInput, findings: AgentFinding[]): void => {
  const artifactMap = new Map<string, DataArtifact>()
  for (const a of input.artifacts) artifactMap.set(a.id, a)

  for (const flow of input.flows) {
    const artifact = artifactMap.get(flow.fromId)
    if (artifact === undefined) continue
    const srcInt = INTEGRITY_RANK[artifact.label.integrity]
    const reqInt = INTEGRITY_RANK[flow.requiredIntegrity]
    const endorsed = hasNonEmptyPair(flow.endorsed, flow.endorsed?.validator)
    if (srcInt < reqInt && !endorsed) {
      findings.push({
        code: "integrity-violation",
        severity: "error",
        subject: `${artifact.id} -> ${flow.sinkId}`,
        message: `Artifact "${artifact.id}" (${artifact.label.integrity}, source=${artifact.source}) flows into ${flow.sinkKind} sink "${flow.sinkId}" requiring ${flow.requiredIntegrity} without endorsement.`,
        counterexample: `integrity(${artifact.label.integrity}) < required(${flow.requiredIntegrity})`,
      })
    }

    const srcConf = CONF_RANK[artifact.label.confidentiality]
    const maxConf = CONF_RANK[flow.maxConfidentiality]
    const declassified = hasNonEmptyPair(flow.declassified, flow.declassified?.approver) || hasNonEmptyPair(artifact.declassifiedBy, artifact.declassifiedBy?.approver)
    if (srcConf > maxConf && !declassified) {
      findings.push({
        code: "confidentiality-violation",
        severity: "error",
        subject: `${artifact.id} -> ${flow.sinkId}`,
        message: `Artifact "${artifact.id}" (${artifact.label.confidentiality}) flows into sink "${flow.sinkId}" capped at ${flow.maxConfidentiality} without declassification.`,
        counterexample: `confidentiality(${artifact.label.confidentiality}) > max(${flow.maxConfidentiality})`,
      })
    }
  }
}

const checkHitlAndPrivilege = (input: AgentTraceInput, findings: AgentFinding[]): void => {
  const ordered = [...input.events].sort((a, b) => a.step - b.step)
  const approvalsByNonce = new Map<string, HitlApprovalEvent>()
  const consumedNonces = new Set<string>()
  let currentPrivilege = input.initialPrivilege

  for (const ev of ordered) {
    if (ev.kind === "hitl-approve") {
      approvalsByNonce.set(ev.singleUseNonce, ev)
      continue
    }
    if (ev.kind === "privilege-change") {
      const escalates = PRIV_RANK[ev.nextPrivilege] > PRIV_RANK[currentPrivilege]
      if (escalates && (ev.userGrantId === undefined || ev.userGrantId.trim().length === 0)) {
        findings.push({
          code: "privilege-escalation",
          severity: "error",
          subject: `step-${ev.step}`,
          message: `Privilege escalated from "${currentPrivilege}" to "${ev.nextPrivilege}" without explicit userGrantId.`,
          counterexample: `${currentPrivilege} -> ${ev.nextPrivilege} @ step ${ev.step}`,
        })
      }
      currentPrivilege = ev.nextPrivilege
      continue
    }

    if (!ev.privileged) continue
    if (consumedNonces.has(ev.singleUseNonce)) {
      findings.push({
        code: "hitl-nonce-replay",
        severity: "error",
        subject: ev.actionId,
        message: `Action "${ev.actionId}" replayed single-use HITL nonce "${ev.singleUseNonce}".`,
        counterexample: `replayed nonce=${ev.singleUseNonce} at step ${ev.step}`,
      })
      continue
    }
    const approval = approvalsByNonce.get(ev.singleUseNonce)
    if (approval === undefined) {
      // Check if an approval exists for this actionId with a different args digest or nonce
      const wrongDigest = [...approvalsByNonce.values()].find((a) => a.actionId === ev.actionId && a.step < ev.step)
      if (wrongDigest !== undefined) {
        findings.push({
          code: "hitl-arg-digest-mismatch",
          severity: "error",
          subject: ev.actionId,
          message: `Action "${ev.actionId}" executed with mismatched args/nonce compared to prior HITL approval.`,
          counterexample: `approved=${wrongDigest.canonicalArgsDigest} (${wrongDigest.singleUseNonce}), exec=${ev.canonicalArgsDigest} (${ev.singleUseNonce})`,
        })
      } else {
        findings.push({
          code: "hitl-missing-approval",
          severity: "error",
          subject: ev.actionId,
          message: `Privileged action "${ev.actionId}" executed at step ${ev.step} without prior HITL approval.`,
        })
      }
      continue
    }
    if (approval.step >= ev.step) {
      findings.push({
        code: "hitl-out-of-order",
        severity: "error",
        subject: ev.actionId,
        message: `HITL approval for "${ev.actionId}" (step ${approval.step}) does not strictly precede execution (step ${ev.step}).`,
      })
      continue
    }
    if (approval.actionId !== ev.actionId) {
      findings.push({
        code: "hitl-arg-digest-mismatch",
        severity: "error",
        subject: ev.actionId,
        message: `HITL nonce "${ev.singleUseNonce}" was approved for action "${approval.actionId}", not "${ev.actionId}".`,
      })
      continue
    }
    if (approval.canonicalArgsDigest !== ev.canonicalArgsDigest) {
      findings.push({
        code: "hitl-arg-digest-mismatch",
        severity: "error",
        subject: ev.actionId,
        message: `TOCTOU arg mismatch on action "${ev.actionId}": approved digest ${approval.canonicalArgsDigest} !== executed ${ev.canonicalArgsDigest}.`,
        counterexample: `approved=${approval.canonicalArgsDigest}, executed=${ev.canonicalArgsDigest}`,
      })
      continue
    }
    consumedNonces.add(ev.singleUseNonce)
  }
}

const checkCitationGrounding = (input: AgentTraceInput, findings: AgentFinding[]): void => {
  const sourceMap = new Map<string, SourceDocument>()
  for (const doc of input.sources ?? []) sourceMap.set(doc.id, doc)
  for (const claim of input.claims ?? []) {
    if (claim.citations.length === 0) {
      findings.push({
        code: "citation-missing",
        severity: "error",
        subject: claim.claimId,
        message: `Factual claim "${claim.claimId}" has no grounding citations.`,
      })
      continue
    }
    for (const cite of claim.citations) {
      const doc = sourceMap.get(cite.sourceId)
      if (doc === undefined) {
        findings.push({
          code: "citation-unknown-source",
          severity: "error",
          subject: claim.claimId,
          message: `Claim "${claim.claimId}" cites unknown source "${cite.sourceId}".`,
        })
        continue
      }
      if (cite.quote !== undefined && cite.quote.length > 0 && !normalizeWs(doc.content).includes(normalizeWs(cite.quote))) {
        findings.push({
          code: "citation-quote-mismatch",
          severity: "error",
          subject: claim.claimId,
          message: `Cited quote for claim "${claim.claimId}" was not found in source "${cite.sourceId}".`,
          counterexample: `quote=${JSON.stringify(cite.quote)} not in source ${cite.sourceId}`,
        })
      }
    }
  }
}

/**
 * Verify P27 `AgentUIProof` invariants over an agent UI execution trace:
 * 1. Dual-lattice IFC (integrity + confidentiality) with explicit endorsement/declassification.
 * 2. Mandatory HITL `(actionId, canonicalArgsDigest, singleUseNonce)` single-use precedence.
 * 3. Monotonic privilege (no escalation without explicit `userGrantId`).
 * 4. Citation grounding against retrieved/verified source documents.
 */
export const verifyAgentTrace = (input: AgentTraceInput): AgentReport => {
  const findings: AgentFinding[] = []
  checkDualLatticeFlows(input, findings)
  checkHitlAndPrivilege(input, findings)
  checkCitationGrounding(input, findings)
  return {
    ok: findings.length === 0,
    proofLevel: "model-checked",
    findings,
  }
}
