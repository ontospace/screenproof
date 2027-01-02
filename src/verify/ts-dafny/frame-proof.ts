import { computeDigest, mintEngineReceipt } from "../../receipt"
import { proveDafnyWithBayleaf, type BayleafRunOptions, type BayleafRunResult } from "../bayleaf"
import type { EmitDafnyResult } from "./types"

export const proveEmitted = async (unit: EmitDafnyResult, options: BayleafRunOptions): Promise<BayleafRunResult> => {
  const parts = unit.frameDependency
  if (!parts) return proveDafnyWithBayleaf(unit.dfySource, options)
  const dependencies = await proveDafnyWithBayleaf(parts.source, options)
  if (dependencies.status !== "verified") return dependencies
  const members = [...dependencies.members]
  const proofs: string[] = []
  let assertionCount = dependencies.assertionCount
  let durationMs = dependencies.durationMs
  let cached = !!dependencies.cached
  const incomplete = (): BayleafRunResult => ({
    status: "unknown",
    members,
    cached,
    assertionCount,
    durationMs,
    solverVersionTag: dependencies.solverVersionTag,
    reason: "A checked call or its caller did not produce a complete verification result.",
  })
  if (!dependencies.receipt?.queryDigest || !dependencies.receipt.assertionCount || members.some((m) => m.outcome !== "Correct")) return incomplete()
  proofs.push(dependencies.receipt.queryDigest)
  let failure: BayleafRunResult | undefined
  // Every generated method and all its callers remain in the same program.
  // Verify one at a time without relying on partial results from a timeout.
  for (const name of parts.checks) {
    const { receipt, ...result } = await proveDafnyWithBayleaf(unit.dfySource, { ...options, memberPrefixes: [name] })
    members.push(...result.members)
    assertionCount += result.assertionCount
    durationMs += result.durationMs
    cached &&= !!result.cached
    if (result.status !== "verified") {
      if (options.signal?.aborted || unit.frameMembers?.has(name.slice(name.lastIndexOf(".") + 1))) return { ...result, members, assertionCount, durationMs, cached }
      // Continue through siblings to recover their independent proofs. Any
      // failure prevents a receipt for the combined query. Keep an
      // interruption visible even when a sibling has a counterexample.
      if (!failure || result.status === "timeout") failure = result
      continue
    }
    const exact = result.members.some((m) => m.name === name && m.kind === "correctness" && m.outcome === "Correct")
    if (!exact || !receipt?.queryDigest || !receipt.assertionCount || result.members.some((m) => m.outcome !== "Correct") || options.signal?.aborted) return incomplete()
    proofs.push(receipt.queryDigest)
  }
  if (failure) return { ...failure, members, assertionCount, durationMs, cached }
  return {
    ...dependencies,
    members,
    assertionCount,
    durationMs,
    cached,
    receipt: mintEngineReceipt({
      ruleId: options.ruleId ?? "ts-dafny/contract",
      engine: "bayleaf",
      status: "verified",
      queryDigest: computeDigest(JSON.stringify(proofs)),
      assertionCount,
    }),
  }
}
