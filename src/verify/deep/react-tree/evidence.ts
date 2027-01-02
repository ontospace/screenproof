import type { EngineReceipt, ProofLevel, ReceiptClaim } from "../../../receipt"
import { findPathWitness, weakestLevel } from "../../react/evidence"
import { decideFloatPaths } from "../../react/fp"
import { decideKernel, type KernelQuery } from "../../kernel-decision"
import { line, loc, type Choice, type RunState, type Runtime, type Value } from "../../react/model"
import type { ReactRuleCheck } from "../../react/types"
import { concrete, hasOpaque, truth } from "../../react/values"
import { runZ3Smt2 } from "../../smt"
import type { ReactTreeCheckResult, ReactTreeDeepFinding, ReactTreeDeepOptions } from "./index"
import type { TsNode } from "../../ast-utils"
import { sourcePath } from "./runtime"

export const ruleId = (code: string): string => `deep/react/${code}`

interface Site {
  readonly ruleId: string
  readonly node: TsNode
  readonly component: string
  readonly reasons: Set<string>
  detail?: string
  property?: string
  level?: ProofLevel
  localModel?: boolean
  refuted: boolean
}

type Decision =
  | { readonly status: "safe" | "infeasible"; readonly level: ProofLevel }
  | { readonly status: "violation"; readonly witness: string; readonly assignments: ReadonlyMap<string, Value>; readonly level: ProofLevel }
  | { readonly status: "inconclusive"; readonly reason: string }

export const decide = async (rt: Runtime, options: ReactTreeDeepOptions, code: string, state: RunState, bad: Value, receipts: EngineReceipt[]): Promise<Decision> => {
  if (options.signal?.aborted === true) return { status: "inconclusive", reason: "React verification was cancelled." }
  const test = concrete(truth(bad))
  if (test.kind === "literal" && !test.value) return { status: "safe", level: "static-ir-proved" }
  const facts = [...state.choices.values()]
  const goals: Choice[] = [{ test, positive: true }]
  if ([...facts, ...goals].some((c) => hasOpaque(c.test))) return { status: "inconclusive", reason: "The path or its result depends on an unresolved value." }
  if (facts.length > 0 || test.kind !== "literal") {
    const outcome = await decideFloatPaths(rt, { runSmt: runZ3Smt2, ...(options.cache === undefined ? {} : { cache: options.cache }) }, ruleId(code), facts, goals, "witness")
    if ("receipt" in outcome && outcome.receipt !== undefined) receipts.push(outcome.receipt)
    if (outcome.status === "unsat") {
      if (outcome.infeasible) return { status: "infeasible", level: outcome.receipt ? "smt-proved" : "static-ir-proved" }
      return { status: "safe", level: outcome.receipt === undefined ? "static-ir-proved" : "smt-proved" }
    }
    if (outcome.status === "sat" && outcome.witness !== undefined)
      return {
        status: "violation",
        witness: outcome.witness,
        assignments: outcome.assignments ?? new Map(),
        level: outcome.receipt === undefined ? "static-ir-proved" : "smt-proved",
      }
    if (outcome.status === "inconclusive" && !outcome.reason.includes("outside the IEEE-754/Boolean model")) return { status: "inconclusive", reason: outcome.reason }
  }
  const witness = findPathWitness(facts, goals)
  if (witness !== undefined) return { status: "violation", witness: witness.inputs, assignments: witness.assignments, level: "static-ir-proved" }
  return { status: "inconclusive", reason: "No source input was found that replays this path." }
}

export type FindingText = {
  /** Optional executed diagnostic location within a larger proof subject. */
  readonly location?: TsNode
  readonly severity?: "error" | "warning"
  readonly message: string
  readonly counterexample: string
  readonly witness?: readonly string[]
}

export class DeepEvidence {
  readonly receipts: EngineReceipt[] = []
  private readonly sites = new Map<string, Site>()
  private readonly findings = new Map<string, ReactTreeDeepFinding>()

  private readonly limits = new Map<string, Set<string>>()
  private readonly global = new Map<string, Set<string>>()
  private readonly local = new Map<string, Map<import("../../ast-utils").TsSourceFile, Set<string>>>()
  limit(codes: readonly string[], reason: string, scope?: ReadonlySet<import("../../ast-utils").TsSourceFile>): void {
    for (const code of codes) {
      const key = ruleId(code)
      const reasons = this.limits.get(key) ?? new Set<string>()
      this.limits.set(key, reasons.add(reason))
      if (!scope) {
        this.global.set(key, (this.global.get(key) ?? new Set()).add(reason))
        continue
      }
      const owners = this.local.get(key) ?? new Map()
      this.local.set(key, owners)
      for (const file of scope) owners.set(file, (owners.get(file) ?? new Set()).add(reason))
    }
  }

  constructor(readonly check: ReactTreeDeepFinding["check"]) {}

  private site(code: string, node: TsNode, component: string): Site {
    const key = `${code}:${loc(node)}:${component}`
    const known = this.sites.get(key)
    if (known !== undefined) return known
    const site = { ruleId: ruleId(code), node, component, reasons: new Set<string>(), refuted: false }
    this.sites.set(key, site)
    return site
  }

  refuted(code: string, node: TsNode, component: string): boolean {
    return this.sites.get(`${code}:${loc(node)}:${component}`)?.refuted === true
  }

  safe(code: string, node: TsNode, component: string, level: ProofLevel, detail: string, property?: string): void {
    const site = this.site(code, node, component)
    site.localModel = false
    site.level = site.level === undefined ? level : weakestLevel(site.level, level)
    if (!site.detail) site.detail = detail
    else if (detail && !site.detail.includes(detail)) site.detail += " " + detail
    if (property !== undefined) site.property = property
  }

  // Keep a conditional invariant separate from path coverage. A local
  // refutation or gap still wins. Tree limits still apply to mixed claims
  // and to aggregate rule coverage.
  invariant(code: string, node: TsNode, subject: string, level: ProofLevel, detail: string, property: string): void {
    const site = this.site(code, node, subject)
    const independent = site.level === undefined || (site.localModel === true && site.property === property)
    this.safe(code, node, subject, level, detail, property)
    site.localModel = independent
  }

  /** Attach execution coverage only to a claim that has its own proof. */
  describe(code: string, node: TsNode, component: string, detail: string): void {
    const site = this.sites.get(`${code}:${loc(node)}:${component}`)
    if (site?.detail && !site.detail.includes(detail)) site.detail += " " + detail
  }

  incomplete(code: string, node: TsNode, component: string, reason: string): void {
    this.site(code, node, component).reasons.add(reason)
  }

  violation(code: string, node: TsNode, component: string, level: ProofLevel, text: FindingText): void {
    const site = this.site(code, node, component)
    site.refuted = true
    const key = `${code}:${loc(node)}:${component}`
    const prior = this.findings.get(key)
    if (prior !== undefined && weakestLevel(prior.level, level) === level) return
    this.findings.set(key, {
      check: this.check,
      code,
      severity: text.severity ?? "error",
      component,
      file: sourcePath(text.location ?? node),
      line: line(text.location ?? node),
      level,
      message: text.message,
      counterexample: text.counterexample,
      ...(text.witness === undefined ? {} : { witness: text.witness }),
    })
  }

  private readonly projections = new Map<string, ReturnType<typeof decideKernel>>()
  async project(
    rt: Runtime,
    opts: ReactTreeDeepOptions,
    code: string,
    node: TsNode,
    state: RunState,
    kernelId: KernelQuery["kernelId"],
    query: string | { readonly proposition: string; readonly invariant: string },
    detail: string,
    describe: (inputs: string) => FindingText
  ): Promise<void> {
    const component = rt.component.name
    // A kernel can decide its projection without knowing the caller's path.
    // Require a real execution of the enclosing path for either outcome.
    const feasible = await decide(rt, opts, code, state, { kind: "literal", value: true }, this.receipts)
    if (feasible.status === "inconclusive") {
      this.incomplete(code, node, component, feasible.reason)
      return
    }
    if (feasible.status !== "violation") return
    const proposition = typeof query === "string" ? query : query.proposition
    const source = loc(node) + ":" + node.getText()
    const key = JSON.stringify([code, kernelId, source, proposition])
    let pending = this.projections.get(key)
    if (!pending) {
      pending = decideKernel({
        kernelId,
        ruleId: ruleId(code),
        source,
        proposition,
        ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
        ...(opts.cache ? { cache: opts.cache } : {}),
        ...(opts.z3Path ? { z3Path: opts.z3Path } : {}),
        ...(opts.signal ? { signal: opts.signal } : {}),
      })
      this.projections.set(key, pending)
    }
    const decision = await pending
    if (decision.status === "inconclusive") {
      this.incomplete(code, node, component, decision.reason)
      return
    }
    if (!this.receipts.includes(decision.receipt)) this.receipts.push(decision.receipt)
    if (decision.status === "violated") this.violation(code, node, component, "smt-proved", describe(feasible.witness))
    else if (typeof query === "string") this.safe(code, node, component, "smt-proved", detail)
    else this.invariant(code, node, component, "smt-proved", detail, query.invariant)
  }

  async obligation(
    rt: Runtime,
    options: ReactTreeDeepOptions,
    code: string,
    node: TsNode,
    state: RunState,
    bad: Value,
    detail: string,
    describe: (inputs: string, assignments: ReadonlyMap<string, Value>) => FindingText,
    ceiling: ProofLevel = "smt-proved"
  ): Promise<void> {
    const result = await decide(rt, options, code, state, bad, this.receipts)
    const component = rt.component.name
    if (result.status === "inconclusive") this.incomplete(code, node, component, result.reason)
    if (result.status === "safe") this.safe(code, node, component, weakestLevel(ceiling, result.level), detail)
    if (result.status === "violation") this.violation(code, node, component, weakestLevel(ceiling, result.level), describe(result.witness, result.assignments))
  }

  report(): ReactTreeCheckResult {
    const proved: ReceiptClaim[] = []
    const findings = [...this.findings.values()]
    const counts = new Map<string, ReactRuleCheck>()
    for (const [key, site] of this.sites) {
      const file = sourcePath(site.node)
      if (!site.refuted && !site.localModel) {
        for (const reason of this.global.get(site.ruleId) ?? []) site.reasons.add(reason)
        for (const reason of this.local.get(site.ruleId)?.get(site.node.getSourceFile()) ?? []) site.reasons.add(reason)
      }
      if (!site.refuted && site.level !== undefined && site.reasons.size === 0 && site.detail !== undefined) {
        proved.push({
          ruleId: site.ruleId,
          subject: `${site.component} (${file}:${line(site.node)})`,
          file,
          line: line(site.node),
          property: site.property ?? site.ruleId,
          level: site.level,
          detail: site.detail,
        })
      }
      if (site.reasons.size > 0) {
        findings.push({
          check: this.check,
          code: site.ruleId.slice("deep/react/".length),
          severity: "inconclusive",
          component: site.component,
          file,
          line: line(site.node),
          level: "unverified",
          message: [...site.reasons].join(" "),
        })
      }
      const prior = counts.get(site.ruleId)
      const result = this.findings.get(key)
      const level = site.reasons.size > 0 ? "unverified" : (result?.level ?? site.level ?? "unverified")
      const reasons = [...new Set([...(prior?.reasons ?? []), ...site.reasons])]
      counts.set(site.ruleId, {
        ruleId: site.ruleId,
        count: (prior?.count ?? 0) + (site.refuted || site.level !== undefined ? 1 : 0),
        level: prior === undefined ? level : weakestLevel(prior.level, level),
        ...(reasons.length === 0 ? {} : { incomplete: true, reasons }),
      })
    }
    for (const [id, reasons] of this.limits) {
      const prior = counts.get(id)
      counts.set(id, { ruleId: id, count: prior?.count ?? 0, level: "unverified", incomplete: true, reasons: [...new Set([...(prior?.reasons ?? []), ...reasons])] })
    }
    const checked = [...counts.values()]
    const level = checked.reduce<ProofLevel>((weakest, item) => weakestLevel(weakest, item.level), checked.length === 0 ? "unverified" : "smt-proved")
    return { ok: !findings.some((f) => f.severity === "error"), proofLevel: level, findings, proved, receipts: this.receipts, checked }
  }
}

export const withInputs = (text: string, inputs: string): string => (inputs === "" ? text : `${text}; inputs: ${inputs}`)
