// Batches extracted Svelte 5 rune obligations into one Bayleaf verification query with symbolic reactive-graph & CFG methods.
import type { ProofLevel } from "../../receipt"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import {
  emitAsyncBoundaryMethod,
  emitCleanupBalanceMethod,
  emitPurityCfgMethod,
  emitReactiveCycleMethod,
  formatReactiveCounterexample,
  type ReactiveCeContext,
  type ReactiveEdge,
} from "../../verify/symbolic-reactive"
import { indexBayleafMembers, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { SvelteObligation, SvelteObligationDetail } from "./extract"

export const SVELTE_KERNEL_ID = "svelte/RunesKernel"
export const SVELTE_KERNEL_MODULE = "SvelteRunesKernel"
export const SVELTE_BATCH_MODULE = "SvelteProjectCheck"

export type SvelteComposeOptions = FrameworkComposeOptions

export interface SvelteVerifiedObligation {
  readonly obligation: SvelteObligation
  readonly lemmaName: string
  readonly outcome: "proved" | "refuted" | "unknown"
  readonly proofLevel: ProofLevel
  readonly counterexample?: string
  readonly memberOutcome?: string
}

export interface SvelteBatchProofReport {
  readonly ok: boolean
  readonly result?: ComposeKernelResult
  readonly verified: readonly SvelteVerifiedObligation[]
}

const safeLemmaName = (ob: SvelteObligation, index: number): string => `Check_${index + 1}_${ob.id.replace(/[^A-Za-z0-9_]/g, "_")}`

const cycleEdgesFor = (
  subject: string,
  d: Extract<SvelteObligationDetail, { kind: "effect-cycle" }>
): { readonly nodes: readonly string[]; readonly edges: readonly ReactiveEdge[]; readonly guards: readonly string[] } => {
  if (d.edge === "acyclic") {
    return { nodes: [subject, `${subject}_out`], edges: [{ from: subject, to: `${subject}_out`, guarded: d.hasGuard }], guards: d.hasGuard ? [subject] : [] }
  }
  const chain = d.chain !== undefined && d.chain.length > 0 ? [...d.chain] : [subject]
  const nodes = [...new Set([...chain, subject])]
  const edges: ReactiveEdge[] = []
  for (let i = 0; i < chain.length; i += 1) {
    const from = chain[i]!
    const to = i + 1 < chain.length ? chain[i + 1]! : subject
    edges.push({ from, to, guarded: d.hasGuard })
  }
  return { nodes, edges, guards: d.hasGuard ? [subject] : [] }
}

const renderEffectCycle = (name: string, ob: SvelteObligation, d: Extract<SvelteObligationDetail, { kind: "effect-cycle" }>): string => {
  const graph = cycleEdgesFor(ob.subject, d)
  return emitReactiveCycleMethod({ id: name, ...graph })
}

const renderDerivedPurity = (name: string, ob: SvelteObligation, d: Extract<SvelteObligationDetail, { kind: "derived-purity" }>): string => {
  const branches = d.branches ?? [{ label: "$derived.by", reads: 1, writes: d.writesCount, ...(d.writesCount > 0 ? { writeTarget: ob.subject } : {}) }]
  return emitPurityCfgMethod({ id: name, subject: ob.subject, branches })
}

const renderAsyncBoundary = (name: string, ob: SvelteObligation, d: Extract<SvelteObligationDetail, { kind: "async-boundary" }>): string =>
  emitAsyncBoundaryMethod({
    id: name,
    subject: ob.subject,
    branches: d.branches ?? [{ label: ob.subject, preAwaitReads: d.preAwaitReads, postAwaitReads: d.postAwaitReads, postAwaitCleanup: d.postAwaitCleanup }],
  })

const renderRawMutationMethod = (name: string, _ob: SvelteObligation, d: Extract<SvelteObligationDetail, { kind: "raw-mutation" }>): string => {
  const ops = d.ops !== undefined && d.ops.length > 0 ? d.ops : [d.freshRef ? "fresh-ref" : "in-place"]
  let freshIdx = 0
  const replay = ops.flatMap((op, i) => {
    if (op === "fresh-ref") {
      const refExpr = `nextRefId + ${freshIdx}`
      freshIdx += 1
      return [`    var w${i} := FreshRefWrite(${refExpr});`, `    notified := notified || RawWriteNotifies(cur, w${i});`, `    cur := ApplyStateRawWrite(cur, w${i});`]
    }
    return [`    var w${i} := InPlaceWrite(cur.version + 1);`, `    notified := notified || RawWriteNotifies(cur, w${i});`, `    cur := ApplyStateRawWrite(cur, w${i});`]
  })
  return [
    `  method ${name}(refId: nat, nextRefId: nat) returns (notified: bool)`,
    "    requires nextRefId > refId",
    "    ensures notified",
    "  {",
    "    var cur := RuneVal(refId, 0);",
    "    notified := false;",
    ...replay,
    "  }",
  ].join("\n")
}

const renderCleanup = (name: string, ob: SvelteObligation, d: Extract<SvelteObligationDetail, { kind: "effect-cleanup" }>): string =>
  emitCleanupBalanceMethod({
    id: name,
    resource: ob.subject,
    branches: d.branches ?? [{ label: ob.subject, acquires: d.acquiresResource, disposes: d.returnsCleanup, afterAwait: d.cleanupAfterAwait }],
  })

const renderMember = (name: string, ob: SvelteObligation): string => {
  const d = ob.detail
  if (d.kind === "effect-cycle") return renderEffectCycle(name, ob, d)
  if (d.kind === "derived-purity") return renderDerivedPurity(name, ob, d)
  if (d.kind === "async-boundary") return renderAsyncBoundary(name, ob, d)
  if (d.kind === "effect-cleanup") return renderCleanup(name, ob, d)
  return renderRawMutationMethod(name, ob, d)
}

/** Build a single Dafny module batching all extracted Svelte 5 rune obligations for one project. */
export const buildSvelteBatchModule = (obligations: readonly SvelteObligation[]): { readonly source: string; readonly lemmaNames: readonly string[] } => {
  const lemmaNames = obligations.map((ob, idx) => safeLemmaName(ob, idx))
  const body = obligations.map((ob, idx) => renderMember(lemmaNames[idx]!, ob)).join("\n\n")
  const source = `module ${SVELTE_BATCH_MODULE} {\n  import opened ${SVELTE_KERNEL_MODULE}\n\n${body}\n}\n`
  return { source, lemmaNames }
}

const mapMemberOutcome = (outcome: string | undefined): "proved" | "refuted" | "unknown" => {
  if (outcome === "Correct") return "proved"
  if (outcome === "Errors") return "refuted"
  return "unknown"
}

const ceContextFor = (ob: SvelteObligation): ReactiveCeContext => {
  const d = ob.detail
  const kind: ReactiveCeContext["kind"] =
    d.kind === "derived-purity" ? "purity" : d.kind === "async-boundary" ? "async-boundary" : d.kind === "effect-cleanup" ? "cleanup" : "cycle"
  const branchLabels = d.kind === "derived-purity" || d.kind === "async-boundary" || d.kind === "effect-cleanup" ? d.branches?.map((b) => b.label) : undefined
  return { kind, subject: ob.subject, ...(branchLabels !== undefined ? { branchLabels } : {}), fallback: ob.counterexample ?? ob.message }
}

const mapVerified = (obligations: readonly SvelteObligation[], lemmaNames: readonly string[], result: ComposeKernelResult): readonly SvelteVerifiedObligation[] => {
  const byName = indexBayleafMembers(result.members)
  return obligations.map((obligation, idx) => {
    const lemmaName = lemmaNames[idx]!
    const member = byName.get(`${SVELTE_BATCH_MODULE}.${lemmaName}`) ?? byName.get(lemmaName)
    const outcome = mapMemberOutcome(member?.outcome)
    const proofLevel: ProofLevel = outcome === "proved" || outcome === "refuted" ? "smt-proved" : "static-ir-proved"
    const ce =
      obligation.detail.kind !== "raw-mutation" && outcome === "refuted"
        ? formatReactiveCounterexample(member?.counterexample, ceContextFor(obligation))
        : obligation.counterexample
    return {
      obligation,
      lemmaName,
      outcome,
      proofLevel,
      ...optCounterexample(ce),
      ...(member?.outcome !== undefined ? { memberOutcome: member.outcome } : {}),
    }
  })
}

/** Verify all extracted Svelte 5 rune obligations in one batched Bayleaf call against `svelte/RunesKernel`. */
export const verifySvelteObligationsWithBayleaf = async (obligations: readonly SvelteObligation[], opts: SvelteComposeOptions = {}): Promise<SvelteBatchProofReport> => {
  if (obligations.length === 0) return { ok: true, verified: [] }
  const { source, lemmaNames } = buildSvelteBatchModule(obligations)
  const result = await runFrameworkKernel(SVELTE_KERNEL_ID, SVELTE_BATCH_MODULE, source, "screenproof/svelte-runes-kernel", opts)
  return { ok: result.ok, result, verified: mapVerified(obligations, lemmaNames, result) }
}
