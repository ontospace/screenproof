import type { SourceBatch } from "../../../standard/define"
import type { RuleCatalogEntry } from "../../../standard/metadata"
import { computeDigest, type EngineReceipt } from "../../../receipt"
import { decideKernel, type KernelDecision } from "../../../verify/kernel-decision"
import { explore, replayObservation, type Reachable } from "./explore"
import { ACTIVATION, BFCACHE, COOKIE, SANDBOX, TRUSTED, location, type Issue, type Rule } from "./model"
import { readOptions } from "./options"
import { sourceProject } from "./source"

const boundary = "Local browser source and declared profiles for inherited policies, activation, cookie admission, and BFCache restoration."
const level = "bounded-model-checked" as const

const definition = (id: Rule, title: string, summary: string, remediation: string): RuleCatalogEntry => ({
  id,
  title,
  summary,
  remediation,
  pack: "web",
  preset: "strict",
  category: "correctness",
  defaultSeverity: "error",
  needs: ["ast", "bayleaf"],
  proofLevel: level,
  trustBoundary: boundary,
})

export const policyRules: readonly RuleCatalogEntry[] = [
  definition(
    ACTIVATION,
    "Transient activation requirements",
    "Checks activation-gated browser calls across declared input, timing and consumption transitions.",
    "Keep each gated action within the selected browser profile's activation window and request another user gesture for a second consuming action."
  ),
  definition(
    SANDBOX,
    "Sandbox capabilities and opener policy",
    "Checks requested browser capabilities and retained frame and opener restrictions under the declared sandbox policy.",
    "Use a capability allowed in the current browsing context and retain each declared restriction when creating a child context."
  ),
  definition(
    TRUSTED,
    "Trusted Types and CSP sink conformance",
    "Checks whether enforced CSP accepts values at reachable browser sinks and permits Trusted Types policy creation.",
    "Pass the Trusted Type required by the sink through an allowed policy and respect the document's script-compilation directives."
  ),
  definition(
    COOKIE,
    "Cookie admission and shared-memory exposure",
    "Checks whether the selected browser and document profile admit a cookie or expose shared memory.",
    "Set cookie attributes that match the declared request and document context. Check the effective shared-memory capability before constructing SharedArrayBuffer."
  ),
  definition(
    BFCACHE,
    "Back-forward cache lifecycle",
    "Checks unload registration at navigation and revalidation of declared resources after a persisted pageshow.",
    "Use a BFCache-compatible lifecycle and refresh stale resources when the browser restores the page."
  ),
]

const siteKey = ({ rule, site }: Pick<Reachable, "rule" | "site">): string => JSON.stringify([rule, location(site)])
const groupKey = (row: Reachable): string => JSON.stringify([siteKey(row), row.obligation])
const combine = (rows: readonly Reachable[]): string => (rows.length === 1 ? rows[0]!.proposition : rows.map((row) => `(${row.proposition})`).join(" &&\n    "))

const decide = (ctx: SourceBatch, digest: string, rows: readonly Reachable[]): Promise<KernelDecision> => {
  const { opts } = ctx
  const first = rows[0]!
  return decideKernel({
    kernelId: "web/SecurityActivationPolicyKernel",
    ruleId: first.rule,
    proposition: combine(rows),
    source: JSON.stringify([digest, location(first.site), first.obligation, rows.map(({ model, replay }) => ({ model, replay }))]),
    ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
    ...(opts.cache === undefined ? {} : { cache: opts.cache }),
    ...(opts.signal === undefined ? {} : { signal: opts.signal }),
    ...(opts.bayleafBackend === undefined ? {} : { backend: opts.bayleafBackend }),
  })
}

const isolate = async (ctx: SourceBatch, digest: string, rows: readonly Reachable[], outcome: KernelDecision): Promise<{ row: Reachable; receipt: EngineReceipt } | undefined> => {
  if (outcome.status !== "violated" || ctx.opts.signal?.aborted) return undefined
  if (rows.length === 1) return { row: rows[0]!, receipt: outcome.receipt }
  const midpoint = Math.ceil(rows.length / 2)
  for (const half of [rows.slice(0, midpoint), rows.slice(midpoint)]) {
    if (ctx.opts.signal?.aborted) return undefined
    const result = await isolate(ctx, digest, half, await decide(ctx, digest, half))
    if (result !== undefined) return result
  }
  return undefined
}

export const runPolicy = async (ctx: SourceBatch): Promise<void> => {
  const { opts } = ctx
  if (opts.skipSmt || opts.skipProve) return
  const enabled = new Set(policyRules.filter((entry) => opts.enabledRuleIds.has(entry.id)).map((entry) => entry.id as Rule))
  if (enabled.size === 0) return
  const project = await sourceProject(ctx, enabled)
  if (project.plans.length === 0) return
  const settings = readOptions(opts)
  const active = new Set([...enabled].filter((rule) => !settings.errors.has(rule)))
  const digest = computeDigest(
    JSON.stringify([
      ctx.codeFiles,
      project.plans.filter((plan) => plan.document !== undefined).map((plan) => [plan.path, opts.project.readFile(plan.path)]),
      [...(opts.options ?? [])],
      opts.maxStates,
    ])
  )
  const reports = new Map<string, Map<string, Reachable>>()
  const issues: Issue[] = []
  const selected = (file: string): boolean => opts.onlyFiles === undefined || opts.onlyFiles.has(file)
  for (const plan of project.plans) {
    const invalid = new Set<Rule>()
    for (const item of plan.candidates) {
      const reason = settings.errors.get(item.rule)
      if (reason !== undefined && !invalid.has(item.rule)) {
        invalid.add(item.rule)
        issues.push({ rule: item.rule, site: project.site(item.node), reason })
      }
    }
    if (!plan.candidates.some(({ rule }) => active.has(rule))) continue
    const result = await explore(project, plan, settings, opts, active)
    issues.push(...result.issues.filter(({ rule }) => active.has(rule)))
    for (const row of result.rows) {
      if (!selected(row.site.file)) continue
      const key = groupKey(row)
      const variants = reports.get(key) ?? new Map<string, Reachable>()
      if (!variants.has(row.proposition)) variants.set(row.proposition, row)
      reports.set(key, variants)
    }
  }
  const violations = new Set<string>()
  const staged: (typeof ctx.proved)[number][] = []
  for (const variants of reports.values()) {
    const rows = [...variants.values()]
    const row = rows[0]!
    const key = siteKey(row)
    if (violations.has(key)) continue
    if (opts.signal?.aborted) {
      issues.push({ ...row, reason: "Web policy verification was cancelled." })
      continue
    }
    const decision = await decide(ctx, digest, rows)
    if (decision.status === "holds") {
      staged.push({
        ruleId: row.rule,
        file: row.site.file,
        line: row.site.line,
        subject: location(row.site),
        property: row.property,
        level,
        detail: JSON.stringify({ engine: "bayleaf", constraint: combine(rows), projections: rows.map(({ model, replay }) => ({ model, replay })) }),
        receipt: decision.receipt,
      })
      continue
    }
    const failure = await isolate(ctx, digest, rows, decision)
    if (failure === undefined || opts.signal?.aborted || !(await replayObservation(project, failure.row, settings, opts, active))) {
      issues.push({
        ...row,
        reason: decision.status === "inconclusive" ? decision.reason : "The verifier could not certify and replay a concrete policy violation.",
      })
      continue
    }
    const witness = failure.row
    const evidence = { engine: "bayleaf", certifiedComplement: true, constraint: witness.proposition, model: witness.model, replay: witness.replay }
    ctx.findings.push({
      code: witness.rule,
      severity: "error",
      location: location(witness.site),
      column: witness.site.column,
      level,
      message: witness.violation,
      remediation: policyRules.find((entry) => entry.id === witness.rule)!.remediation,
      counterexample: JSON.stringify(evidence),
      meta: evidence,
      receipt: failure.receipt,
    })
    violations.add(key)
    ctx.coveredRuleIds.add(witness.rule)
  }
  const blocked = new Set(issues.map((entry) => JSON.stringify([entry.rule, entry.site.file])))
  for (const claim of staged) {
    if (opts.signal?.aborted || violations.has(JSON.stringify([claim.ruleId, claim.subject])) || blocked.has(JSON.stringify([claim.ruleId, claim.file]))) continue
    ctx.proved.push(claim)
    ctx.coveredRuleIds.add(claim.ruleId!)
  }
  const emitted = new Set<string>()
  for (const issue of issues) {
    if (!selected(issue.site.file)) continue
    const key = JSON.stringify([issue.rule, location(issue.site), issue.reason])
    if (emitted.has(key)) continue
    emitted.add(key)
    ctx.findings.push({
      code: issue.rule,
      location: location(issue.site),
      column: issue.site.column,
      severity: "inconclusive",
      level: "unverified",
      message: issue.reason,
    })
  }
  ctx.trustBoundary.push({
    surface: "Web user activation and document policy",
    reason:
      boundary + " The projection uses finite declared delays and inputs, the local policy container of each supported realm, and one quiescent BFCache departure and restoration.",
    mitigation: "Declare the actual profile, document context and input or response schedule. Replay the reported transitions in the selected browser.",
  })
}
