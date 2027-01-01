import { decideReactiveObligation } from "../../verify/symbolic-reactive-analysis"
import { decideFeedback } from "./feedback"
// Batches extracted Svelte 5 rune obligations into one Bayleaf verification query with symbolic reactive-graph & CFG methods.
import type { ProofLevel } from "../../receipt"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { optCounterexample, type FrameworkComposeOptions } from "../compose-helpers"
import type { SvelteObligation } from "./extract"

export const SVELTE_KERNEL_ID = "svelte/RunesKernel"
export const SVELTE_KERNEL_MODULE = "SvelteRunesKernel"
export const SVELTE_BATCH_MODULE = "SvelteProjectCheck"

export type SvelteComposeOptions = FrameworkComposeOptions & { readonly skipSmt?: boolean }

export interface SvelteVerifiedObligation {
  readonly obligation: SvelteObligation
  readonly lemmaName: string
  readonly outcome: "proved" | "refuted" | "unknown"
  readonly proofLevel: ProofLevel
  readonly counterexample?: string
  readonly memberOutcome?: string
  readonly verifiedDetail?: string
}

export interface SvelteBatchProofReport {
  readonly ok: boolean
  readonly result?: ComposeKernelResult
  readonly verified: readonly SvelteVerifiedObligation[]
}

const safeLemmaName = (ob: SvelteObligation, index: number): string => `Check_${index + 1}_${ob.id.replace(/[^A-Za-z0-9_]/g, "_")}`

/** Compatibility view of the batch module. Source paths use the explicit and SMT engines directly. */
export const buildSvelteBatchModule = (obligations: readonly SvelteObligation[]): { readonly source: string; readonly lemmaNames: readonly string[] } => ({
  lemmaNames: obligations.map((ob, idx) => safeLemmaName(ob, idx)),
  source: `module ${SVELTE_BATCH_MODULE} {
  import opened ${SVELTE_KERNEL_MODULE}
}
`,
})

/** Verify the real rune callback and scheduler paths of each extracted obligation. */
export const verifySvelteObligationsWithBayleaf = async (obligations: readonly SvelteObligation[], opts: SvelteComposeOptions = {}): Promise<SvelteBatchProofReport> => {
  const verified = await Promise.all(
    obligations.map(async (obligation, i): Promise<SvelteVerifiedObligation> => {
      const outcome = (await decideFeedback(obligation, opts)) ?? (await decideReactiveObligation(obligation, obligation.ruleId, opts))
      return {
        obligation,
        lemmaName: safeLemmaName(obligation, i),
        outcome: outcome?.status ?? "unknown",
        proofLevel: outcome?.level ?? "unverified",
        ...(outcome !== undefined ? { verifiedDetail: outcome.detail } : {}),
        ...optCounterexample(outcome?.counterexample),
      }
    })
  )
  return { ok: verified.every((v) => v.outcome === "proved"), verified }
}
