import type { SourceBatch } from "../../../standard/define"
import type { RuleCatalogEntry } from "../../../standard/metadata"
import { computeDigest, type EngineReceipt, type ProofLevel } from "../../../receipt"
import { decideKernel, type KernelDecision } from "../../../verify/kernel-decision"
import { boundedRules, explorePlan, replayPlan } from "./explore"
import { BLOB, FORM, HISTORY, NAVIGATION, location, type Issue, type Observation, type Rule } from "./model"
import { readRouteOptions } from "./policy"
import { sourceProject } from "./source"

const boundary =
  "Local browser entry points, declared routing inputs, and bounded Browser, React, and asynchronous host transitions. Each finding includes its projection and replay inputs."

const rule = (id: Rule, title: string, summary: string, remediation: string): RuleCatalogEntry => ({
  id,
  pack: "web",
  preset: "strict",
  category: "correctness",
  title,
  defaultSeverity: id === HISTORY || id === BLOB ? "warn" : "error",
  proofLevel: boundedRules.has(id) ? "bounded-model-checked" : "smt-proved",
  needs: ["ast", "bayleaf"],
  trustBoundary: boundary,
  summary,
  remediation,
})

export const navRules: readonly RuleCatalogEntry[] = [
  rule(
    HISTORY,
    "History progress and write budgets",
    "Checks repeated Back traversals, reactive History writes, and an optional declared rate budget.",
    "Let Back traversal move to an earlier entry. Replace entries for synchronization and keep writes within the declared rate budget."
  ),
  rule(
    NAVIGATION,
    "Declared navigation destination policy",
    "Checks resolved navigation destinations against allowedOrigins, allowedSchemes, and baseUrl.",
    "Validate the parsed URL scheme and origin against the declared policy, then pass that resolved URL to the navigation API."
  ),
  rule(
    BLOB,
    "Blob URL ownership and acquisition",
    "Checks when consumers resolve object URLs and whether reachable cleanup releases each URL.",
    "Keep the URL registered until consumers acquire it. Release it on completion, failure, or teardown."
  ),
  rule(
    FORM,
    "Interactive form submission and overlap",
    "Checks HTML form validation and event dispatch, and overlapping actions for repeated submits.",
    "Use requestSubmit() to run validation and dispatch submit. Guard asynchronous submission actions until the active attempt finishes."
  ),
]

const groupKey = (row: Observation): string => JSON.stringify([row.rule, location(row.site), row.obligation])
const siteKey = (row: Pick<Observation, "rule" | "site">): string => JSON.stringify([row.rule, location(row.site)])

const combine = (rows: readonly Observation[]): string => (rows.length === 1 ? rows[0]!.proposition : rows.map((row) => `(${row.proposition})`).join(" &&\n    "))

const decide = (ctx: SourceBatch, input: string, rows: readonly Observation[]): Promise<KernelDecision> => {
  const { opts } = ctx
  const row = rows[0]!
  return decideKernel({
    kernelId: "web/NavigationHistoryFormsKernel",
    ruleId: row.rule,
    proposition: combine(rows),
    source: JSON.stringify([input, location(row.site), row.obligation, rows.map((item) => item.model)]),
    ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
    ...(opts.cache === undefined ? {} : { cache: opts.cache }),
    ...(opts.signal === undefined ? {} : { signal: opts.signal }),
    ...(opts.bayleafBackend === undefined ? {} : { backend: opts.bayleafBackend }),
  })
}

const isolate = async (
  ctx: SourceBatch,
  input: string,
  rows: readonly Observation[],
  saved?: KernelDecision
): Promise<{ row: Observation; receipt: EngineReceipt } | undefined> => {
  if (rows.length === 0 || ctx.opts.signal?.aborted) return undefined
  const current = saved ?? (await decide(ctx, input, rows))
  if (current.status === "holds" || (current.status === "inconclusive" && current.reason.includes("native bayleaf binary not found"))) return undefined
  if (rows.length === 1) return current.status === "violated" ? { row: rows[0]!, receipt: current.receipt } : undefined
  const half = Math.ceil(rows.length / 2)
  return (await isolate(ctx, input, rows.slice(0, half))) ?? (await isolate(ctx, input, rows.slice(half)))
}

const reportIssue = (ctx: SourceBatch, issue: Issue): void => {
  ctx.findings.push({ code: issue.rule, location: location(issue.site), column: issue.site.column, severity: "inconclusive", level: "unverified", message: issue.reason })
}

export const runNav = async (ctx: SourceBatch): Promise<void> => {
  const active = new Set(navRules.filter((entry) => ctx.opts.enabledRuleIds.has(entry.id)).map((entry) => entry.id as Rule))
  if (active.size === 0) return
  const project = await sourceProject(ctx, active)
  if (project.plans.length === 0) return
  const route = readRouteOptions(ctx.opts)
  const source = computeDigest(
    JSON.stringify([
      ctx.codeFiles,
      project.plans.filter((plan) => plan.document !== undefined).map((plan) => [plan.path, ctx.opts.project.readFile(plan.path)]),
      route,
      [...(ctx.opts.options ?? [])],
      ctx.opts.maxStates,
    ])
  )
  const groups = new Map<string, Map<string, Observation>>()
  const issues: Issue[] = []
  const incomplete = new Set<string>()
  for (const plan of project.plans) {
    const result = await explorePlan(project, plan, ctx.opts, route)
    issues.push(...result.issues)
    const blocked = new Set(result.issues.map((issue) => issue.rule))
    for (const row of result.rows) {
      const key = groupKey(row)
      if (blocked.has(row.rule)) incomplete.add(key)
      const byFormula = groups.get(key) ?? new Map<string, Observation>()
      const previous = byFormula.get(row.proposition)
      if (previous === undefined || (previous.model.partial === true && row.model.partial !== true)) byFormula.set(row.proposition, row)
      groups.set(key, byFormula)
    }
  }
  const reported = new Set<string>()
  const claims = new Map<string, (typeof ctx.proved)[number]>()
  for (const [key, variants] of groups) {
    const rows = [...variants.values()]
    const first = rows[0]!
    const subject = siteKey(first)
    if (reported.has(subject)) continue
    if (ctx.opts.signal?.aborted) {
      issues.push({ ...first, reason: "Browser navigation and forms verification was cancelled." })
      continue
    }
    const current = await decide(ctx, source, rows)
    const level: ProofLevel = boundedRules.has(first.rule) ? "bounded-model-checked" : "smt-proved"
    if (current.status === "holds") {
      ctx.coveredRuleIds.add(first.rule)
      if (incomplete.has(key)) continue
      claims.set(key, {
        ruleId: first.rule,
        file: first.site.file,
        line: first.site.line,
        subject: location(first.site),
        property: first.property,
        level,
        detail: JSON.stringify({ engine: "bayleaf", constraint: combine(rows), projections: rows.map((row) => row.model) }),
        receipt: current.receipt,
      })
      continue
    }
    const concrete = rows.filter((row) => !row.symbolic)
    let failure = await isolate(ctx, source, concrete, concrete.length === rows.length ? current : undefined)
    if (failure === undefined && concrete.length !== rows.length && !ctx.opts.signal?.aborted) {
      const assignments = new Map<string, Readonly<Record<string, string>>>([["{}", {}]])
      const entries = new Set<string>()
      for (const row of rows) {
        if (typeof row.model.sourceEntry === "string") entries.add(row.model.sourceEntry)
        if (row.symbolic && row.model.inputBindings !== undefined && assignments.size < 6) {
          const values = row.model.inputBindings as Readonly<Record<string, string>>
          assignments.set(JSON.stringify(values), values)
        }
      }
      const replays = new Map<string, Observation>()
      for (const plan of project.plans) {
        if (plan.path !== first.site.file && !plan.dependencies.has(first.site.file)) continue
        for (const candidate of await replayPlan(project, plan, ctx.opts, route, [...assignments.values()], entries)) {
          if (groupKey(candidate) === key) replays.set(candidate.proposition, candidate)
        }
      }
      failure = await isolate(ctx, source, [...replays.values()])
    }
    if (failure === undefined) {
      issues.push({
        ...first,
        reason: current.status === "inconclusive" ? current.reason : "The kernel did not certify a concrete counterexample for this projected browser obligation.",
      })
      continue
    }
    const { row, receipt } = failure
    const info = navRules.find((entry) => entry.id === row.rule)!
    const evidence = { engine: "bayleaf", constraint: row.proposition, model: row.model, certifiedComplement: true }
    ctx.coveredRuleIds.add(row.rule)
    ctx.findings.push({
      code: row.rule,
      severity: info.defaultSeverity === "warn" ? "warning" : "error",
      location: location(row.site),
      column: row.site.column,
      level,
      message: row.violation,
      remediation: info.remediation,
      counterexample: JSON.stringify(evidence),
      meta: evidence,
      receipt,
    })
    reported.add(subject)
  }
  const blocked = new Set(issues.map((entry) => `${entry.rule}:${entry.site.file}`))
  for (const [key, claim] of claims) {
    const row = groups.get(key)?.values().next().value
    if (row === undefined || reported.has(siteKey(row)) || blocked.has(`${row.rule}:${row.site.file}`)) continue
    ctx.proved.push(claim)
  }
  const seen = new Set<string>()
  for (const issue of issues) {
    const key = JSON.stringify([issue.rule, location(issue.site), issue.reason])
    if (seen.has(key)) continue
    seen.add(key)
    reportIssue(ctx, issue)
  }
  ctx.trustBoundary.push({
    surface: "History traversal, URL routing policy, Blob URL use and forms",
    reason: boundary,
    mitigation:
      "Replay the reported sequence in the matching document and browser. Configure allowedOrigins and baseUrl for the routing contract, and windowMs and maxCalls for a chosen History write budget.",
  })
}
