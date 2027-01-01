import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import { runZ3Smt2 } from "../../verify/smt"
import { optZ3Fields, type FrameworkComposeOptions } from "../compose-helpers"
import type { DbObligation } from "./extract"
import { replayHook } from "./webhook-replay"
import { buildHookQuery } from "./webhook-schedule"

export const verifyWebhook = async (ob: DbObligation, opts: FrameworkComposeOptions, proved: ReceiptClaim[], findings: ReceiptFinding[]): Promise<void> => {
  const location = `${ob.file}:${ob.line}`
  const inconclusive = (why: string): void => {
    findings.push({ severity: "inconclusive", code: ob.ruleId, location, message: `Webhook "${ob.subject}" could not be verified: ${why}.`, level: "unverified" })
  }
  const model = ob.webhookModel
  if (model === undefined || model.paths.length === 0) return inconclusive("no handler execution model")
  const query = buildHookQuery(model)
  const options = { logic: "QF_SLIA" as const, ruleId: ob.ruleId, ...optZ3Fields(opts) }
  const result = await runZ3Smt2(query.unsafe, options)
  if (result.status === "sat") {
    const witness = replayHook(model, query, result.model)
    if (witness === undefined) return inconclusive("the Z3 delivery schedule could not be replayed")
    findings.push({
      severity: "error",
      code: ob.ruleId,
      location,
      level: "smt-proved",
      counterexample: witness,
      message: `Webhook/job handler "${ob.subject}" can repeat an effect or confuse the identities of distinct deliveries.`,
    })
    return
  }
  if (result.status !== "unsat") return inconclusive(`Z3 returned ${result.status}${result.reason !== undefined ? ` (${result.reason})` : ""}`)
  const reasons = [...new Set(model.paths.flatMap((p) => (p.reason !== undefined ? [p.reason] : [])))]
  if (reasons.length > 0) {
    const incomplete = await runZ3Smt2(query.unknown, options)
    if (incomplete.status !== "unsat") return inconclusive(reasons.join(", "))
  }
  const reach = await runZ3Smt2(query.reach, options)
  if (reach.status !== "sat") return inconclusive(`no reachable effect was established (${reach.status})`)
  const assumed = model.assumedStores.length > 0 ? ` Assumes unique constraints on ${model.assumedStores.join(", ")} for untargeted ON CONFLICT.` : ""
  const detail = `Two concurrent deliveries from an empty marker store with durable markers. Z3 QF_SLIA returned unsat for duplicate effects or conflicting delivery identities (${result.receipt?.queryDigest.slice(0, 12) ?? result.solverVersionTag}).${assumed}`
  proved.push({
    ruleId: ob.ruleId,
    file: ob.file,
    line: ob.line,
    subject: ob.subject,
    property: "Two modeled deliveries preserve the identity and at-most-once effect properties.",
    level: "smt-proved",
    detail,
  })
}
