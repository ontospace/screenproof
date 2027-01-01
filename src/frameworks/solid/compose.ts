// Batches SolidJS reactive obligations into one Bayleaf call with symbolic reactive-graph, cleanup, and purity methods.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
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
import { pickFrameworkCounterexample } from "../ce-clean"
import { findBayleafMember, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { SolidObligation, SolidRuleId } from "./extract"

export type SolidComposeOptions = FrameworkComposeOptions

export interface SolidVerifiedObligation {
  readonly obligation: SolidObligation
  readonly kernelId: "solid/SignalsKernel"
  readonly lemmaName: string
  readonly status: "proved" | "refuted" | "unknown"
  readonly proofLevel: ProofLevel
  readonly counterexample?: string
}

export interface SolidBayleafReport {
  readonly ok: boolean
  readonly kernelId: "solid/SignalsKernel"
  readonly kernelResult?: ComposeKernelResult
  readonly obligations: readonly SolidVerifiedObligation[]
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
}

const SOLID_KERNEL_ID = "solid/SignalsKernel" as const
const SOLID_MODULE = "SolidProjectCheck"

const RULE_SEVERITY: Readonly<Record<SolidRuleId, ReceiptFinding["severity"]>> = {
  "solid/props-destructure-reactivity-loss": "error",
  "solid/effect-signal-cycle": "error",
  "solid/memo-impure-write": "error",
  "solid/async-owner-loss": "error",
  "solid/effect-missing-cleanup": "warning",
}

const isSymbolicOb = (ob: SolidObligation): boolean => ob.kind !== "props-tracking"

const emitPropsMethod = (name: string, ob: SolidObligation): string => {
  const fallbackOps =
    ob.detailKind === "tracked-access"
      ? [{ access: "TrackedPropAccess", site: "ReactiveTracking" }]
      : [{ access: ob.detailKind === "top-level-signal" ? "TopLevelSignalRead" : "DestructuredParam", site: "TopLevelBody" }]
  const ops = ob.propsOps !== undefined && ob.propsOps.length > 0 ? ob.propsOps : fallbackOps
  const checks = ops.flatMap((op, i) => [
    `    var obs${i} := ReadPropSnapshot(PropUpdate(oldVal, newVal), ${op.access}, ${op.site});`,
    `    if obs${i} != newVal { allTracked := false; }`,
  ])
  return [
    `  method ${name}(oldVal: int, newVal: int) returns (allTracked: bool)`,
    "    requires oldVal != newVal",
    "    ensures allTracked",
    "  {",
    "    allTracked := true;",
    ...checks,
    "  }",
  ].join("\n")
}

const cycleSpecOf = (name: string, ob: SolidObligation) => {
  if (ob.detailKind === "direct-cycle") {
    return { id: name, nodes: [ob.symbol], edges: [{ from: ob.symbol, to: ob.symbol, guarded: false }] as readonly ReactiveEdge[] }
  }
  if (ob.detailKind === "two-node-cycle") {
    const peer = ob.partnerSymbol ?? `${ob.symbol}_peer`
    return {
      id: name,
      nodes: [ob.symbol, peer],
      edges: [
        { from: ob.symbol, to: peer, guarded: false },
        { from: peer, to: ob.symbol, guarded: false },
      ] as readonly ReactiveEdge[],
    }
  }
  const guarded = ob.hasGuard === true
  const edges: readonly ReactiveEdge[] = guarded ? [{ from: ob.symbol, to: ob.symbol, guarded: true }] : [{ from: ob.symbol, to: `${ob.symbol}_out`, guarded: false }]
  return { id: name, nodes: [ob.symbol], edges, guards: guarded ? [ob.symbol] : [] }
}

const emitSymbolicMember = (name: string, ob: SolidObligation): string => {
  if (ob.kind === "effect-cycle") return emitReactiveCycleMethod(cycleSpecOf(name, ob))
  if (ob.kind === "memo-purity") {
    const branches = ob.branches ?? [{ label: "createMemo", reads: 1, writes: ob.ok ? 0 : 1 }]
    return emitPurityCfgMethod({ id: name, subject: ob.symbol, branches })
  }
  if (ob.kind === "async-owner") {
    return emitAsyncBoundaryMethod({
      id: name,
      subject: ob.symbol,
      branches: ob.asyncBranches ?? [
        { label: ob.symbol, preAwaitReads: ob.ok ? 1 : 0, postAwaitReads: ob.detailKind === "async-read" ? 1 : 0, postAwaitCleanup: ob.detailKind === "async-cleanup" },
      ],
    })
  }
  return emitCleanupBalanceMethod({
    id: name,
    resource: ob.symbol,
    branches: ob.cleanupBranches ?? [{ label: ob.symbol, acquires: true, disposes: ob.ok }],
  })
}

const emitMember = (ob: SolidObligation, index: number): { readonly lemmaName: string; readonly source: string } => {
  const lemmaName = `Check_${index}`
  return { lemmaName, source: isSymbolicOb(ob) ? emitSymbolicMember(lemmaName, ob) : emitPropsMethod(lemmaName, ob) }
}

/** Build a single Dafny module batching all extracted SolidJS obligations against `SolidSignalsKernel`. */
export const buildSolidBatchModule = (
  obligations: readonly SolidObligation[]
): { readonly moduleName: string; readonly source: string; readonly lemmaNames: readonly string[] } => {
  const emitted = obligations.map((ob, i) => emitMember(ob, i))
  const source = `module ${SOLID_MODULE} {\n  import opened SolidSignalsKernel\n\n${emitted.map((e) => e.source).join("\n\n")}\n}`
  return { moduleName: SOLID_MODULE, source, lemmaNames: emitted.map((e) => e.lemmaName) }
}

const ceContextFor = (ob: SolidObligation): ReactiveCeContext => {
  const kind: ReactiveCeContext["kind"] = ob.kind === "memo-purity" ? "purity" : ob.kind === "async-owner" ? "async-boundary" : ob.kind === "effect-cleanup" ? "cleanup" : "cycle"
  const branchLabels =
    ob.kind === "memo-purity"
      ? ob.branches?.map((b) => b.label)
      : ob.kind === "async-owner"
        ? ob.asyncBranches?.map((b) => b.label)
        : ob.kind === "effect-cleanup"
          ? ob.cleanupBranches?.map((b) => b.label)
          : undefined
  return { kind, subject: ob.symbol, ...(branchLabels !== undefined ? { branchLabels } : {}), fallback: ob.counterexample ?? ob.detail }
}

const classifyFallback = (ob: SolidObligation, hasMember: boolean): Pick<SolidVerifiedObligation, "status" | "proofLevel" | "counterexample"> => {
  const fallback = ob.ok ? "proved" : "refuted"
  return { status: hasMember ? fallback : "unknown", proofLevel: "static-ir-proved", ...optCounterexample(ob.counterexample) }
}

const classifyOutcome = (ob: SolidObligation, member: BayleafMemberOutcome | undefined): Pick<SolidVerifiedObligation, "status" | "proofLevel" | "counterexample"> => {
  if (member?.outcome === "Correct") return { status: "proved", proofLevel: "smt-proved" }
  if (member?.outcome === "Errors") {
    const ce = isSymbolicOb(ob) ? formatReactiveCounterexample(member.counterexample, ceContextFor(ob)) : pickFrameworkCounterexample(member.counterexample, ob.counterexample)
    return { status: "refuted", proofLevel: "smt-proved", ...optCounterexample(ce) }
  }
  return classifyFallback(ob, member !== undefined)
}

const toFinding = (v: SolidVerifiedObligation): ReceiptFinding => ({
  severity: RULE_SEVERITY[v.obligation.ruleId],
  code: v.obligation.ruleId,
  location: `${v.obligation.file}:${v.obligation.line}`,
  message: v.obligation.detail,
  level: v.proofLevel,
  ...optCounterexample(v.counterexample),
})

const toClaim = (v: SolidVerifiedObligation): ReceiptClaim => ({
  subject: SOLID_KERNEL_ID,
  property: `${v.obligation.ruleId} (${v.obligation.file}:${v.obligation.line} ${v.obligation.symbol})`,
  level: v.proofLevel,
  detail:
    v.proofLevel === "smt-proved"
      ? `AST/CFG obligation verified by Bayleaf + Z3 against ${SOLID_KERNEL_ID} (${v.lemmaName}).`
      : `AST obligation checked against ${SOLID_KERNEL_ID} (${v.lemmaName}).`,
})

const isReportableFinding = (v: SolidVerifiedObligation): boolean => !v.obligation.ok || v.status === "refuted"

const buildReport = (verified: readonly SolidVerifiedObligation[], kernelResult?: ComposeKernelResult): SolidBayleafReport => {
  const findings = verified.filter(isReportableFinding).map(toFinding)
  const proved = verified.filter((v) => v.status === "proved" && v.obligation.ok).map(toClaim)
  return { ok: findings.length === 0, kernelId: SOLID_KERNEL_ID, ...(kernelResult !== undefined ? { kernelResult } : {}), obligations: verified, findings, proved }
}

/** Verify all extracted SolidJS obligations for a project in ONE batched Bayleaf call against `solid/SignalsKernel`. */
export const verifySolidObligationsWithBayleaf = async (obligations: readonly SolidObligation[], opts: SolidComposeOptions = {}): Promise<SolidBayleafReport> => {
  if (obligations.length === 0) return buildReport([])
  const batch = buildSolidBatchModule(obligations)
  const kernelResult = await runFrameworkKernel(SOLID_KERNEL_ID, batch.moduleName, batch.source, "screenproof/solid-kernel-batch", opts)
  const verified: SolidVerifiedObligation[] = obligations.map((ob, i) => {
    const lemmaName = batch.lemmaNames[i]!
    const member = findBayleafMember(kernelResult.members, lemmaName, SOLID_MODULE)
    return { obligation: ob, kernelId: SOLID_KERNEL_ID, lemmaName, ...classifyOutcome(ob, member) }
  })
  return buildReport(verified, kernelResult)
}
