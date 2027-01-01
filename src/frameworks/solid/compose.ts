import { decideReactiveObligation } from "../../verify/symbolic-reactive-analysis"
// Batches SolidJS reactive obligations into one Bayleaf call with symbolic reactive-graph, cleanup, and purity methods.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { BayleafMemberOutcome } from "../../verify/bayleaf"
import type { ComposeKernelResult } from "../../verify/kernel-compose"
import { formatReactiveCounterexample, type ReactiveCeContext } from "../../verify/symbolic-reactive"
import { pickFrameworkCounterexample } from "../ce-clean"
import { findBayleafMember, optCounterexample, runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import type { SolidObligation, SolidRuleId } from "./extract"

export type SolidComposeOptions = FrameworkComposeOptions & { readonly skipSmt?: boolean }

export interface SolidVerifiedObligation {
  readonly obligation: SolidObligation
  readonly kernelId: "solid/SignalsKernel"
  readonly lemmaName: string
  readonly status: "proved" | "refuted" | "unknown"
  readonly proofLevel: ProofLevel
  readonly counterexample?: string
  readonly verifiedDetail?: string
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

const emitPropsMethod = (name: string, ob: SolidObligation): string | undefined => {
  const ops = ob.propsOps
  if (ops === undefined || ops.length === 0) return undefined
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

const emitMember = (ob: SolidObligation, index: number): { readonly lemmaName: string; readonly source: string | undefined } => {
  const lemmaName = `Check_${index}`
  return { lemmaName, source: isSymbolicOb(ob) ? undefined : emitPropsMethod(lemmaName, ob) }
}

/** Build a single Dafny module batching all extracted SolidJS obligations against `SolidSignalsKernel`. */
export const buildSolidBatchModule = (
  obligations: readonly SolidObligation[]
): { readonly moduleName: string; readonly source: string; readonly lemmaNames: readonly string[] } => {
  const emitted = obligations.map((ob, i) => emitMember(ob, i))
  const body = emitted
    .map((e) => e.source)
    .filter((s): s is string => s !== undefined)
    .join("\n\n")
  const source = `module ${SOLID_MODULE} {\n  import opened SolidSignalsKernel\n\n${body}\n}`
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

const classifyOutcome = async (
  ob: SolidObligation,
  member: BayleafMemberOutcome | undefined,
  opts: SolidComposeOptions
): Promise<Pick<SolidVerifiedObligation, "status" | "proofLevel" | "counterexample" | "verifiedDetail">> => {
  const cycle = await decideReactiveObligation(ob, ob.ruleId, opts)
  if (cycle !== undefined) return { status: cycle.status, proofLevel: cycle.level, verifiedDetail: cycle.detail, ...optCounterexample(cycle.counterexample) }
  if (member?.outcome === "Correct") return { status: "proved", proofLevel: "smt-proved" }
  if (member?.outcome === "Errors") {
    const ce = isSymbolicOb(ob) ? formatReactiveCounterexample(member.counterexample, ceContextFor(ob)) : pickFrameworkCounterexample(member.counterexample, ob.counterexample)
    return { status: "refuted", proofLevel: "smt-proved", ...optCounterexample(ce) }
  }
  return { status: "unknown", proofLevel: "unverified" }
}

const toFinding = (v: SolidVerifiedObligation): ReceiptFinding => ({
  severity: v.status === "unknown" ? "inconclusive" : RULE_SEVERITY[v.obligation.ruleId],
  code: v.obligation.ruleId,
  location: `${v.obligation.file}:${v.obligation.line}`,
  message: v.verifiedDetail ?? v.obligation.detail,
  level: v.proofLevel,
  ...optCounterexample(v.counterexample),
})

const toClaim = (v: SolidVerifiedObligation): ReceiptClaim => ({
  ruleId: v.obligation.ruleId,
  subject: SOLID_KERNEL_ID,
  property: `${v.obligation.ruleId} (${v.obligation.file}:${v.obligation.line} ${v.obligation.symbol})`,
  level: v.proofLevel,
  detail: v.proofLevel === "smt-proved" ? `AST/CFG obligation verified by Bayleaf + Z3 against ${SOLID_KERNEL_ID} (${v.lemmaName}).` : v.obligation.detail,
})

const buildReport = (verified: readonly SolidVerifiedObligation[], kernelResult?: ComposeKernelResult): SolidBayleafReport => {
  const findings = verified.filter((v) => v.status !== "proved").map(toFinding)
  const proved = verified.filter((v) => v.status === "proved").map(toClaim)
  return { ok: findings.length === 0, kernelId: SOLID_KERNEL_ID, ...(kernelResult !== undefined ? { kernelResult } : {}), obligations: verified, findings, proved }
}

/** Verify all extracted SolidJS obligations for a project in ONE batched Bayleaf call against `solid/SignalsKernel`. */
export const verifySolidObligationsWithBayleaf = async (obligations: readonly SolidObligation[], opts: SolidComposeOptions = {}): Promise<SolidBayleafReport> => {
  if (obligations.length === 0) return buildReport([])
  const batch = buildSolidBatchModule(obligations)
  const kernelResult =
    !opts.skipSmt && obligations.some((ob, i) => emitMember(ob, i).source !== undefined)
      ? await runFrameworkKernel(SOLID_KERNEL_ID, batch.moduleName, batch.source, "solid/props-destructure-reactivity-loss", opts)
      : undefined
  const verified: SolidVerifiedObligation[] = await Promise.all(
    obligations.map(async (ob, i) => {
      const lemmaName = batch.lemmaNames[i] ?? `Check_${i}`
      const member = findBayleafMember(kernelResult?.members ?? [], lemmaName, SOLID_MODULE)
      return { obligation: ob, kernelId: SOLID_KERNEL_ID, lemmaName, ...(await classifyOutcome(ob, member, opts)) }
    })
  )
  return buildReport(verified, kernelResult)
}
