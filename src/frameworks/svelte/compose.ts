// lemmascript-exempt(io-adapter): Batches extracted Svelte 5 rune obligations into one Bayleaf verification query against svelte/RunesKernel.
import type { BayleafBackend } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { proveAgainstFrameworkKernel, type ComposeKernelResult } from "../../verify/kernel-compose"
import type { SvelteObligation, SvelteObligationDetail } from "./extract"

export const SVELTE_KERNEL_ID = "svelte/RunesKernel"
export const SVELTE_KERNEL_MODULE = "SvelteRunesKernel"
export const SVELTE_BATCH_MODULE = "SvelteProjectCheck"

export interface SvelteComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface SvelteVerifiedObligation {
  readonly obligation: SvelteObligation
  readonly lemmaName: string
  readonly outcome: "proved" | "refuted" | "unknown"
  readonly memberOutcome?: string
}

export interface SvelteBatchProofReport {
  readonly ok: boolean
  readonly result?: ComposeKernelResult
  readonly verified: readonly SvelteVerifiedObligation[]
}

const EDGE_CONSTRUCTORS: Readonly<Record<"acyclic" | "direct" | "derived", string>> = {
  acyclic: "AcyclicReadWrite",
  direct: "DirectCycle",
  derived: "DerivedCycle",
}

const safeLemmaName = (ob: SvelteObligation, index: number): string => `Check_${index + 1}_${ob.id.replace(/[^A-Za-z0-9_]/g, "_")}`

const renderEffectCycleLemma = (name: string, d: Extract<SvelteObligationDetail, { kind: "effect-cycle" }>): string => {
  const safe = d.edge === "acyclic" || d.hasGuard
  const proofCall = safe ? "\n    CycleRequiresGuard();" : ""
  return `  lemma ${name}()\n    ensures IsAcyclicFlush(${EDGE_CONSTRUCTORS[d.edge]}, ${d.hasGuard})\n  {${proofCall}\n  }`
}

const renderDerivedPurityLemma = (name: string, d: Extract<SvelteObligationDetail, { kind: "derived-purity" }>): string =>
  d.writesCount === 0
    ? `  lemma ${name}()\n    ensures PureDerived(EvalDerivedOp(0, 1, 0))\n  {\n    DerivedWithoutWritesIsPure(0, 1);\n  }`
    : `  lemma ${name}()\n    ensures PureDerived(EvalDerivedOp(0, 1, ${d.writesCount}))\n  {\n  }`

const renderAsyncLemma = (name: string, d: Extract<SvelteObligationDetail, { kind: "async-boundary" }>): string =>
  d.postAwaitReads === 0 && !d.postAwaitCleanup
    ? `  lemma ${name}()\n    ensures AsyncBoundarySafe(${d.preAwaitReads}, 0, false)\n  {\n    PreAwaitOnlyIsAsyncSafe(${d.preAwaitReads});\n  }`
    : `  lemma ${name}()\n    ensures AsyncBoundarySafe(${d.preAwaitReads}, ${d.postAwaitReads}, ${d.postAwaitCleanup})\n  {\n  }`

const renderRawMutationLemma = (name: string, d: Extract<SvelteObligationDetail, { kind: "raw-mutation" }>): string =>
  d.freshRef
    ? `  lemma ${name}()\n    ensures RawWriteNotifies(RuneVal(0, 0), FreshRefWrite(1))\n  {\n    FreshRefTriggersUpdate(RuneVal(0, 0), 1);\n  }`
    : `  lemma ${name}()\n    ensures RawWriteNotifies(RuneVal(0, 0), InPlaceWrite(1))\n  {\n  }`

const renderCleanupLemma = (name: string, d: Extract<SvelteObligationDetail, { kind: "effect-cleanup" }>): string =>
  !d.acquiresResource || (d.returnsCleanup && !d.cleanupAfterAwait)
    ? `  lemma ${name}()\n    ensures CleanupContractSafe(${d.acquiresResource}, ${d.returnsCleanup}, ${d.cleanupAfterAwait})\n  {\n    CleanupContractAcceptsPreAwaitTeardown();\n  }`
    : `  lemma ${name}()\n    ensures CleanupContractSafe(${d.acquiresResource}, ${d.returnsCleanup}, ${d.cleanupAfterAwait})\n  {\n  }`

const renderLemma = (name: string, detail: SvelteObligationDetail): string => {
  const renderers: { readonly [K in SvelteObligationDetail["kind"]]: (n: string, d: Extract<SvelteObligationDetail, { kind: K }>) => string } = {
    "effect-cycle": renderEffectCycleLemma,
    "derived-purity": renderDerivedPurityLemma,
    "async-boundary": renderAsyncLemma,
    "raw-mutation": renderRawMutationLemma,
    "effect-cleanup": renderCleanupLemma,
  }
  return renderers[detail.kind](name, detail as never)
}

/** Build a single Dafny module batching all extracted Svelte 5 rune obligations for one project. */
export const buildSvelteBatchModule = (obligations: readonly SvelteObligation[]): { readonly source: string; readonly lemmaNames: readonly string[] } => {
  const lemmaNames = obligations.map((ob, idx) => safeLemmaName(ob, idx))
  const body = obligations.map((ob, idx) => renderLemma(lemmaNames[idx]!, ob.detail)).join("\n\n")
  const source = `module ${SVELTE_BATCH_MODULE} {\n  import opened ${SVELTE_KERNEL_MODULE}\n\n${body}\n}\n`
  return { source, lemmaNames }
}

const mapMemberOutcome = (outcome: string | undefined): "proved" | "refuted" | "unknown" => {
  if (outcome === "Correct") return "proved"
  if (outcome === "Errors") return "refuted"
  return "unknown"
}

const optFields = (opts: SvelteComposeOptions): Partial<Pick<SvelteComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const mapVerified = (obligations: readonly SvelteObligation[], lemmaNames: readonly string[], result: ComposeKernelResult): readonly SvelteVerifiedObligation[] => {
  const byName = new Map(result.members.map((m) => [m.name, m.outcome]))
  return obligations.map((obligation, idx) => {
    const lemmaName = lemmaNames[idx]!
    const memberOutcome = byName.get(`${SVELTE_BATCH_MODULE}.${lemmaName}`)
    return { obligation, lemmaName, outcome: mapMemberOutcome(memberOutcome), ...(memberOutcome !== undefined ? { memberOutcome } : {}) }
  })
}

/** Verify all extracted Svelte 5 rune obligations in one batched Bayleaf call against `svelte/RunesKernel`. */
export const verifySvelteObligationsWithBayleaf = async (obligations: readonly SvelteObligation[], opts: SvelteComposeOptions = {}): Promise<SvelteBatchProofReport> => {
  if (obligations.length === 0) return { ok: true, verified: [] }
  const { source, lemmaNames } = buildSvelteBatchModule(obligations)
  const result = await proveAgainstFrameworkKernel({
    kernelId: SVELTE_KERNEL_ID,
    userModuleName: SVELTE_BATCH_MODULE,
    userModuleSource: source,
    ruleId: "screenproof/svelte-runes-kernel",
    timeoutMs: opts.timeoutMs ?? 12_000,
    ...optFields(opts),
  })
  return { ok: result.ok, result, verified: mapVerified(obligations, lemmaNames, result) }
}
