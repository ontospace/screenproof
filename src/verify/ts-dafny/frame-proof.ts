import { computeDigest, mintEngineReceipt } from "../../receipt"
import { proveDafnyWithBayleaf, type BayleafRunOptions, type BayleafRunResult } from "../bayleaf"
import type { EmitDafnyResult } from "./types"

export const proveEmitted = (unit: EmitDafnyResult, options: BayleafRunOptions): Promise<BayleafRunResult> => {
  if (!unit.frameDependency) return proveDafnyWithBayleaf(unit.dfySource, options)
  return proveCaller(unit, unit.frameDependency, options)
}

const proveCaller = async (unit: EmitDafnyResult, part: { root: string; source: string }, options: BayleafRunOptions): Promise<BayleafRunResult> => {
  const dependencies = await proveDafnyWithBayleaf(part.source, options)
  if (dependencies.status !== "verified") return dependencies
  const root = await proveDafnyWithBayleaf(unit.dfySource, { ...options, memberPrefixes: [part.root] })
  const members = [...dependencies.members, ...root.members]
  const assertionCount = dependencies.assertionCount + root.assertionCount
  const durationMs = dependencies.durationMs + root.durationMs
  const { receipt, ...result } = root
  const combined = { ...result, members, assertionCount, durationMs, cached: !!root.cached && !!dependencies.cached }
  if (root.status !== "verified") return combined
  const dep = dependencies.receipt
  const exact = root.members.some((m) => m.name === part.root && m.kind === "correctness" && m.outcome === "Correct")
  if (
    !exact ||
    !dep?.queryDigest ||
    !dep.assertionCount ||
    !receipt?.queryDigest ||
    !receipt.assertionCount ||
    members.some((m) => m.outcome !== "Correct") ||
    options.signal?.aborted
  )
    return { ...combined, status: "unknown", reason: "A checked call or its caller did not produce a complete verification result." }
  return {
    ...combined,
    receipt: mintEngineReceipt({
      ruleId: options.ruleId ?? "ts-dafny/contract",
      engine: "bayleaf",
      status: "verified",
      queryDigest: computeDigest(JSON.stringify([dep.queryDigest, receipt.queryDigest])),
      assertionCount,
    }),
  }
}
