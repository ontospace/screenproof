import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../receipt"
import { proveAgainstFrameworkKernel, resolveKernelModuleName, type ComposeKernelOptions } from "./kernel-compose"

export interface KernelQuery extends Omit<ComposeKernelOptions, "userModuleName" | "userModuleSource" | "ruleId"> {
  readonly ruleId: string
  /** Closed proposition over a concrete projection. Quantifiers belong in the specification. */
  readonly proposition: string
  /** Optional provenance to bind the result to a source site. */
  readonly source?: string
}

export type KernelDecision = { readonly status: "holds" | "violated"; readonly receipt: EngineReceipt } | { readonly status: "inconclusive"; readonly reason: string }

/** A failed proof is not a witness. Ask for a proof of the complement
 * before reporting a counterexample on a ground projection. */
export const decideKernel = async (query: KernelQuery): Promise<KernelDecision> => {
  const { proposition, source = "", ...options } = query
  const digest = computeDigest(JSON.stringify([query.ruleId, source, proposition])).slice(4, 28)
  const kernel = resolveKernelModuleName(query.kernelId)
  const name = "Ground_" + digest
  for (const negate of [false, true]) {
    const statement = (negate ? "!" : "") + "(" + proposition + ")"
    const result = await proveAgainstFrameworkKernel({
      ...options,
      userModuleName: name,
      userModuleSource: "module " + name + " {\n  import opened " + kernel + "\n  lemma CheckProjection()\n    ensures " + statement + "\n  {}\n}\n",
    })
    if (result.status === "proved" && result.receipt !== undefined) {
      const status = negate ? "violated" : "holds"
      // The underlying solver verified the submitted formula. Bind its polarity
      // so a proof of the complement cannot be reused as a passing claim.
      return { status, receipt: mintEngineReceipt({ ...result.receipt, projection: status }) }
    }
    if (result.status !== "refuted") return { status: "inconclusive", reason: result.reason ?? "The kernel did not certify the requested relation." }
  }
  return { status: "inconclusive", reason: "The kernel established neither the relation nor its complement." }
}
