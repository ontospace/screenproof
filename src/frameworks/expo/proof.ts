import type { RuleDiagnostic } from "../../kernel/types"
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { ComposeKernelResult, KernelId } from "../../verify/kernel-compose"
import { type FrameworkComposeOptions, runFrameworkKernel } from "../compose-helpers"

export const navigationRule = "screenproof/expo-kernel-navigation"
export const offlineRule = "screenproof/expo-kernel-offline-sync"
export const exactRule = "screenproof/exact-kernel-machine"

export interface FrameworkObligation {
  readonly member: string
  readonly message: string
  readonly location: string
  readonly witness?: string | (() => string | undefined)
}

export interface ExpoKernelComposeResult {
  readonly ok: boolean
  readonly kernelId: KernelId
  readonly property: string
  readonly subject: string
  readonly ruleId: string
  readonly result: ComposeKernelResult
  readonly diagnostic?: RuleDiagnostic
  readonly witness?: string
  readonly dafnySource?: string
}

type ResultIdentity = Pick<ExpoKernelComposeResult, "kernelId" | "property" | "ruleId" | "subject">

const unknown = (id: ResultIdentity, module: string, reason: string): ComposeKernelResult => ({
  ok: false,
  status: "unknown",
  level: "unverified",
  kernelId: id.kernelId,
  kernelModule: module,
  members: [],
  failedMembers: [],
  reason,
  durationMs: 0,
})

const diagnosticFor = (id: ResultIdentity, result: ComposeKernelResult, finding?: FrameworkObligation): RuleDiagnostic => ({
  ruleId: id.ruleId,
  location: finding?.location ?? id.subject,
  severity: result.status === "refuted" ? "error" : "inconclusive",
  message: finding?.message ?? result.reason ?? `Bayleaf returned ${result.status} for ${id.property}.`,
  proofLevel: result.status === "refuted" ? "smt-proved" : "unverified",
})

export const missingProof = (id: ResultIdentity, module: string, reason: string): ExpoKernelComposeResult => {
  const result = unknown(id, module, reason)
  return { ...id, ok: false, result, diagnostic: diagnosticFor(id, result) }
}

/** Require each emitted user assertion, with no missing or aborted sibling, before recording success. */
export const composeProof = async (
  id: ResultIdentity,
  module: string,
  source: string,
  obligations: readonly FrameworkObligation[],
  options: FrameworkComposeOptions
): Promise<ExpoKernelComposeResult> => {
  if (obligations.length === 0) return missingProof(id, module, "No source action or transition supplied a proof obligation.")
  let result = await runFrameworkKernel(id.kernelId, module, source, id.ruleId, options)
  const checked = new Map(result.members.filter((member) => member.kind === "correctness").map((member) => [member.name, member]))
  const members = obligations.map((obligation) => checked.get(`${module}.${obligation.member}`) ?? checked.get(obligation.member))
  if (result.ok && (result.receipt?.ruleId !== id.ruleId || members.some((member) => member === undefined || member.outcome !== "Correct"))) {
    result = unknown(id, result.kernelModule, "Bayleaf did not check every required source obligation.")
  }
  const refuted = result.status === "refuted" ? obligations.find((item, index) => members[index]?.outcome === "Errors" && item.member !== "") : undefined
  if (result.status === "refuted" && refuted === undefined) result = unknown(id, result.kernelModule, "Bayleaf did not identify a failed source obligation.")
  const diagnostic = result.ok ? undefined : diagnosticFor(id, result, refuted)
  const replay = refuted?.witness
  const witness = typeof replay === "function" ? replay() : (replay ?? (refuted !== undefined ? result.counterexample : undefined))
  return { ...id, ok: result.ok, result, dafnySource: source, ...(diagnostic === undefined ? {} : { diagnostic }), ...(witness === undefined ? {} : { witness }) }
}

export const recordProof = (out: ExpoKernelComposeResult, findings: ReceiptFinding[], proved: ReceiptClaim[]): void => {
  if (out.ok && out.result.status === "proved" && out.result.receipt !== undefined) {
    proved.push({
      subject: out.subject,
      ruleId: out.ruleId,
      level: "smt-proved",
      property: out.property,
      detail: `Bayleaf checked ${out.result.receipt.assertionCount} obligations against ${out.kernelId} (${out.result.receipt.queryDigest}).`,
    })
  }
  if (out.diagnostic === undefined) return
  findings.push({
    severity: out.result.status === "refuted" ? "error" : "inconclusive",
    code: out.ruleId,
    location: out.diagnostic.location,
    message: out.diagnostic.message,
    level: out.result.status === "refuted" ? "smt-proved" : "unverified",
    ...(out.witness === undefined ? {} : { counterexample: out.witness }),
  })
}

export const dafnyString = (value: string): string =>
  `"${[...value]
    .map((ch) => {
      const n = ch.codePointAt(0)!
      if (ch === '"') return '\\"'
      if (ch === "\\") return "\\\\"
      if (n >= 32 && n <= 126) return ch
      return n <= 0xffff ? `\\u${n.toString(16).padStart(4, "0")}` : `\\U{${n.toString(16)}}`
    })
    .join("")}"`
