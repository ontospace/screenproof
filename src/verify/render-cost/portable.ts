import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../receipt"
import { renderDecider, formatAssignment, type Decision, type DecisionOptions } from "../hydration/decision"
import type { RenderContext, Site } from "../hydration/render-ir"
import { entrySubject, executeRender, prepareRender, type ProjectRenderOptions, type RenderInconclusive, type RenderProof } from "../hydration/render-source"
import { and, type Term, integerAtLeast, integerGreater, literal, Terms, TRUE } from "../hydration/terms"
import type { RenderCostBudgetSpec } from "./budget"
import { COST_RULE_ID, validCount } from "./policy"
import { renderCostCases, replayCost } from "./cardinality"
import { identityObligations } from "./identity"

export type RenderCostFindingCode = "dom-cardinality-exceeds-budget" | "broken-memo-inline-prop" | "context-provider-inline-value" | "nested-unvirtualized-map"

export interface RenderCostFinding {
  readonly code: RenderCostFindingCode
  readonly subject: string
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly counterexample?: string
}

export interface RenderCostReport {
  readonly ok: boolean
  readonly name: string
  readonly proofLevel: ProofLevel
  readonly linearQuery?: string
  readonly queries: readonly { readonly subject: string; readonly result: Decision["status"]; readonly query: string }[]
  readonly findings: readonly RenderCostFinding[]
  readonly proved: readonly RenderProof[]
  readonly inconclusive: readonly RenderInconclusive[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export interface RenderCostSourceOptions extends ProjectRenderOptions, Omit<DecisionOptions, "replay" | "provenance"> {
  readonly budget?: Pick<RenderCostBudgetSpec, "maxDomNodes" | "maxListLength"> & Partial<Omit<RenderCostBudgetSpec, "name" | "maxDomNodes" | "maxListLength">>
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Mounted React host tree",
    reason: "The source model counts host elements and text nodes. It expands reachable component and synchronous callback results and excludes browser-created comment nodes.",
    mitigation: "Compare with live DOM counts for external libraries, portals, comments, and opaque markup.",
  },
  {
    surface: "Typed input arrays and repeat renders",
    reason: "Source bounds apply to variable-length input arrays under the declared length limit. Memo and provider identity checks pair two renders with shared props and state.",
    mitigation: "Pass the actual array length bound, and inspect React profiling for scheduler or subscriber behavior.",
  },
]

export const verifyRenderCostSource = async (source: string, opts: RenderCostSourceOptions = {}): Promise<RenderCostReport> => {
  const fileName = opts.fileName ?? opts.sourceFile?.fileName ?? "component.tsx"
  const prepared = await prepareRender(source, opts)
  const findings: RenderCostFinding[] = []
  const proved: RenderProof[] = []
  const inconclusive: RenderInconclusive[] = []
  const receipts: EngineReceipt[] = []
  const queries: { subject: string; result: Decision["status"]; query: string }[] = []
  const issueKeys = new Set<string>()
  const findingsKeys = new Set<string>()
  let proofLevel: ProofLevel = "static-ir-proved"
  const sourceSite: Site = { file: fileName, line: 1, key: fileName }
  const budget = opts.budget
  const engineOptions: DecisionOptions = {
    z3Path: budget?.solverBackend === "bayleaf" ? budget.bayleafPath : (opts.z3Path ?? budget?.z3Path),
    timeoutMs: opts.timeoutMs ?? budget?.timeoutMs,
    signal: opts.signal ?? budget?.signal,
    cache: opts.cache ?? budget?.cache,
    skipSmt: opts.skipSmt ?? budget?.skipSmt,
    runZ3Smt2: opts.runZ3Smt2,
  }

  const issue = (site: Site, subject: string, reason: string): void => {
    const id = `${subject}:${site.key}:${reason}`
    if (issueKeys.has(id)) return
    issueKeys.add(id)
    inconclusive.push({ ruleId: COST_RULE_ID, file: site.file, line: site.line, subject, reason })
  }
  const seenQueries = new Map<string, Set<Decision["status"]>>()
  const remember = (subject: string, decision: Decision): void => {
    if (decision.query) {
      const result = decision.status
      const outcomes = seenQueries.get(decision.query) ?? new Set<Decision["status"]>()
      if (outcomes.has(result)) return
      outcomes.add(result)
      seenQueries.set(decision.query, outcomes)
      queries.push({ subject, query: decision.query, result })
    }
    if (decision.status !== "unknown" && decision.receipt) receipts.push(decision.receipt)
    if (decision.status !== "unknown" && decision.level === "smt-proved") proofLevel = "smt-proved"
    else if (decision.status !== "unknown" && decision.level === "bounded-model-checked" && proofLevel === "static-ir-proved") proofLevel = "bounded-model-checked"
  }
  const report = (site: Site, subject: string, code: RenderCostFindingCode, message: string, evidence: Exclude<Decision, { status: "unknown" }>, counterexample: string): void => {
    const key = `${subject}:${code}:${site.key}:${message}`
    if (findingsKeys.has(key)) return
    findingsKeys.add(key)
    findings.push({ code, subject, file: site.file, line: site.line, level: evidence.level, message, severity: "error", counterexample })
  }

  const validBudget = !budget || (validCount(budget.maxDomNodes) && validCount(budget.maxListLength) && budget.maxListLength <= 0xffffffff)
  if (!validBudget) issue(sourceSite, fileName, "Source budgets require a nonnegative safe node count and a valid JavaScript array length.")
  if (!prepared) issue(sourceSite, fileName, "The TypeScript render program is unavailable.")
  if (prepared?.entries.length === 0 && opts.entryPoints?.length) issue(sourceSite, fileName, "No requested render entry was resolved.")
  if (budget && !opts.projectFiles && !opts.program && prepared?.entries.length === 0)
    issue(sourceSite, fileName, "There is no resolved render entry to which this source budget can apply.")

  for (const entry of prepared?.entries ?? []) {
    if (!validBudget) break
    const subject = entrySubject(fileName, entry.name)
    const decide = renderDecider(COST_RULE_ID, { ...engineOptions, provenance: `${prepared!.inputDigest} ${subject}` })
    const beforeIssues = inconclusive.length
    const beforeFindings = findings.length
    const beforeQueries = queries.length
    const context: RenderContext = {
      purpose: "cost",
      pass: "initial",
      world: "csr",
      program: prepared!.program,
      terms: new Terms(),
      contextValues: new Map(),
      pureHelpers: new Set(),
      maxPaths: opts.maxPaths ?? 96,
      ...(budget ? { maxArrayLength: budget.maxListLength } : {}),
      onPathLimit: (site, reason) => issue(site, subject, reason),
    }
    if (!Number.isSafeInteger(context.maxPaths) || context.maxPaths < 1) {
      issue(entry.site, subject, "The render path limit must be a positive safe integer.")
      continue
    }
    if (engineOptions.signal?.aborted) {
      issue(entry.site, subject, "Verification was cancelled.")
      continue
    }
    const initial = await executeRender(context, entry)
    const rerender = { ...context, pass: "update" } as const
    const update = await executeRender(rerender, entry)
    if (!initial.length || !update.length) {
      issue(entry.site, subject, "No full initial render and rerender paths were lowered.")
      continue
    }
    for (const tree of initial) {
      for (const costs of renderCostCases(tree)) {
        let complete = true
        const paths = new Map<readonly Term[] | undefined, Decision>()
        for (const reason of costs.reasons) {
          // Without a numerical or fan-out obligation, reachability has
          // just one consumer: whether to record this gap at this site.
          // A different path may still prove a violation of either cost.
          if (!budget && !costs.fanOut.length && issueKeys.has(`${subject}:${reason.site.key}:${reason.reason}`)) continue
          if (reason.reason.includes("limit exceeded")) {
            complete = false
            issue(reason.site, subject, reason.reason)
            continue
          }
          let reachable = paths.get(reason.conditions)
          if (!reachable) {
            reachable = await decide([...costs.conditions, ...(reason.conditions ?? [])], TRUE)
            paths.set(reason.conditions, reachable)
            remember(subject, reachable)
          }
          if (reachable.status !== "unsat") {
            complete = false
            issue(reason.site, subject, reason.reason)
          }
        }
        if (!complete) continue
        if (budget !== undefined) {
          const violation = integerGreater(costs.count, literal(BigInt(budget.maxDomNodes)))
          const decision = await decide(costs.conditions, violation, (assignment) => (replayCost(tree.value.nodes, assignment)?.count ?? 0n) > BigInt(budget.maxDomNodes))
          remember(subject, decision)
          if (decision.status === "unknown") issue(entry.site, subject, decision.reason)
          if (decision.status === "sat" && decision.assignment) {
            const nodes = replayCost(tree.value.nodes, decision.assignment)?.count
            report(
              entry.site,
              subject,
              "dom-cardinality-exceeds-budget",
              `The rendered tree for ${entry.name} can mount ${nodes} DOM nodes (budget ${budget.maxDomNodes}).`,
              decision,
              `${formatAssignment(and(...costs.conditions, violation), decision.assignment)} → mounted nodes=${nodes}`
            )
          }
        }
        for (const finding of costs.fanOut) {
          const enough = finding.repeat.map((repeat) => integerAtLeast(repeat.source.length, literal(2n)))
          const decision = await decide(
            costs.conditions,
            and(...enough, integerAtLeast(costs.count, literal(1n))),
            (assignment) => replayCost(tree.value.nodes, assignment)?.multiplicative === true
          )
          remember(subject, decision)
          if (decision.status === "unknown") issue(finding.site, subject, decision.reason)
          if (decision.status === "sat" && decision.assignment) {
            const nodes = replayCost(tree.value.nodes, decision.assignment)?.count
            report(
              finding.site,
              subject,
              "nested-unvirtualized-map",
              "A rendered host element repeats across multiple input-dependent array lengths with no source window cap.",
              decision,
              `${formatAssignment(and(...costs.conditions, ...enough), decision.assignment)} → mounted nodes=${nodes}`
            )
          }
        }
      }
    }

    if (initial.length * update.length > 2048) {
      issue(entry.site, subject, "The render identity comparison exceeds the 2,048-path-pair limit.")
    } else {
      for (const before of initial) {
        for (const after of update) {
          for (const obligation of await identityObligations(rerender, before, after, entry.node)) {
            const decision = await decide(obligation.conditions, obligation.violation)
            remember(subject, decision)
            if (decision.status === "unknown") issue(obligation.site, subject, decision.reason)
            if (decision.status !== "sat") continue
            if (obligation.issue) issue(obligation.site, subject, obligation.issue)
            else
              report(
                obligation.site,
                subject,
                obligation.code,
                obligation.message,
                decision,
                `${obligation.property}: first allocation !== repeat-render allocation with the same mounted key`
              )
          }
        }
      }
    }
    if (beforeIssues === inconclusive.length && beforeFindings === findings.length)
      proved.push({
        ruleId: COST_RULE_ID,
        subject,
        ...(budget ? { bounds: [{ dimension: "list length", min: 0, max: budget.maxListLength }] } : {}),
        property: budget
          ? `At most ${budget.maxDomNodes} mounted DOM nodes with arrays up to ${budget.maxListLength} items; no modeled nested multiplicative repetition or allocation-driven identity churn`
          : "No modeled nested multiplicative repetition or allocation-driven identity churn in the mounted tree",
        level: queries.slice(beforeQueries).some((query) => query.result === "unsat") ? "smt-proved" : "static-ir-proved",
        detail: `${initial.length} initial render and ${update.length} repeat-render paths (${prepared!.inputDigest}).`,
      })
  }
  if ((!proved.length || inconclusive.length) && findings.length === 0) proofLevel = "unverified"
  return {
    ok: inconclusive.length === 0 && findings.length === 0,
    name: fileName,
    proofLevel,
    findings,
    proved,
    inconclusive,
    receipts,
    queries,
    ...(queries[0] ? { linearQuery: queries[0].query } : {}),
    trustBoundary: TRUST_BOUNDARY,
  }
}
