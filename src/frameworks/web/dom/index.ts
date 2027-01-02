import type { SourceBatch } from "../../../standard/define"
import type { RuleCatalogEntry } from "../../../standard/metadata"
import { computeDigest, mintEngineReceipt } from "../../../receipt"
import { decideKernel } from "../../../verify/kernel-decision"
import { FIXED, FOCUS, LIVE, SHADOW, WAIT, type DomRule, type Incomplete, type Projection } from "./model"
import { lowerProject } from "./source"
import { exploreDom } from "./explore"
import type { WaitResult } from "./schedule"

const modelBoundary =
  "Local DOM entry points, authored CSS, projected host operations and scheduled tasks. Dynamic, external and unsupported behavior is reported when it can affect a candidate."

const rule = (id: DomRule, title: string, summary: string, remediation: string): RuleCatalogEntry => ({
  id,
  pack: "web",
  preset: "strict",
  category: "correctness",
  title,
  defaultSeverity: id === WAIT || id === LIVE ? "error" : "warn",
  proofLevel: id === WAIT ? "bounded-model-checked" : "smt-proved",
  needs: id === WAIT ? ["ast", "model-checker"] : ["ast", "bayleaf"],
  trustBoundary: modelBoundary,
  summary,
  remediation,
})

export const domRules: readonly RuleCatalogEntry[] = [
  rule(
    FIXED,
    "Animated fixed containing blocks",
    "Checks whether a resolved fixed box changes containing block as ancestor styles change.",
    "Keep the fixed box outside the changing containing block or preserve the same containing block across the interaction."
  ),
  rule(
    FOCUS,
    "DOM top-layer and focus behavior",
    "Checks focus eligibility under aria-hidden, modal interaction, and native top-layer order.",
    "Make inactive regions inert and use the native top layer for dialogs that need to cover an active native dialog."
  ),
  rule(
    SHADOW,
    "Shadow DOM event retargeting",
    "Checks document listener effects across open Shadow DOM retargeting.",
    "Use the composed event path or an explicit shadow host boundary to classify click location."
  ),
  rule(
    WAIT,
    "CSS completion under reduced motion",
    "Checks event-driven waits and fallback tasks in reduced-motion style and timing states.",
    "Provide a finite fallback or finish immediately when the target transition does not run."
  ),
  rule(
    LIVE,
    "Live collection mutation during iteration",
    "Checks whether an ascending scan skips DOM children displaced by live collection updates.",
    "Iterate a snapshot or adjust the cursor to follow the current collection after removing a child."
  ),
]

const siteLocation = (item: { readonly file: string; readonly line: number; readonly column?: number }): string =>
  `${item.file}:${item.line}${item.column === undefined ? "" : `:${item.column}`}`

const timedResult = (ctx: SourceBatch, results: readonly WaitResult[], issues: Incomplete[], input: string): void => {
  const lanes = new Map<string, WaitResult[]>()
  for (const outcome of results) {
    const region = lanes.get(outcome.scope) ?? []
    lanes.set(outcome.scope, region)
    region.push(outcome)
  }
  const refuted = new Set<string>()
  for (const region of lanes.values()) {
    const baseline = region.filter((item) => !item.reduced)
    const reduced = region.filter((item) => item.reduced)
    const item = reduced[0]
    if (item === undefined) continue
    const location = siteLocation(item.site)
    const column = item.site.column === undefined ? {} : { column: item.site.column }
    const unknown = reduced.find((entry) => entry.outcome === "unknown")
    if (unknown !== undefined) {
      issues.push({ ...unknown.site, rule: WAIT, reason: unknown.reason ?? "The reduced-motion wait has an incomplete clock projection." })
      continue
    }
    const stranded = reduced.find((entry) => entry.outcome === "stranded" && entry.unboundedDelay)
    const normalMotion = baseline.find(
      (entry) => entry.outcome === "settled" && entry.trace.some((step) => step.promise === entry.waitingPromise && step.causalTaskKind === "motion")
    )
    if (stranded !== undefined && normalMotion !== undefined) {
      if (refuted.has(location)) continue
      refuted.add(location)
      const witness = { ...stranded, normalMotion, engine: "exact-dbm", timing: "nominal milliseconds" }
      const queryDigest = computeDigest(JSON.stringify([WAIT, input, location, witness]))
      ctx.coveredRuleIds.add(WAIT)
      ctx.findings.push({
        code: WAIT,
        severity: "error",
        level: "bounded-model-checked",
        location,
        ...column,
        message: "Reduced motion removes the completion event and leaves this wait pending with no reachable settling task.",
        counterexample: JSON.stringify(witness),
        meta: witness,
        receipt: mintEngineReceipt({ ruleId: WAIT, engine: "model-checker", status: "sat", queryDigest, assertionCount: 1 }),
      })
    } else if (stranded !== undefined) {
      issues.push({
        ...stranded.site,
        rule: WAIT,
        reason: "This wait is stranded in the reduced-motion projection and the corresponding normal-motion run has no established completion.",
      })
    } else if (reduced.every((entry) => entry.outcome === "settled") && !issues.some((issue) => issue.rule === WAIT && issue.file === item.site.file)) {
      ctx.coveredRuleIds.add(WAIT)
      const evidence = { engine: "exact-dbm", schedules: reduced }
      ctx.proved.push({
        ruleId: WAIT,
        file: item.site.file,
        line: item.site.line,
        subject: location,
        property: "All explored reduced-motion schedules deliver a settling task for the event-driven wait.",
        level: "bounded-model-checked",
        detail: JSON.stringify(evidence),
        receipt: mintEngineReceipt({
          ruleId: WAIT,
          engine: "model-checker",
          status: "checked",
          assertionCount: reduced.length,
          queryDigest: computeDigest(JSON.stringify([WAIT, input, location, evidence])),
        }),
      })
    }
  }
}

const decide = async (ctx: SourceBatch, row: Projection, issues: Incomplete[], input: string, allowClaim: boolean): Promise<boolean> => {
  const { opts } = ctx
  const location = siteLocation(row)
  if (opts.skipProve || opts.skipSmt || opts.signal?.aborted) {
    issues.push({ ...row, reason: opts.signal?.aborted ? "DOM verification was cancelled." : "Bayleaf DOM verification was disabled." })
    return false
  }
  const decision = await decideKernel({
    kernelId: "web/DomLayoutFocusKernel",
    ruleId: row.rule,
    proposition: row.proposition,
    source: JSON.stringify([location, input, row.witness]),
    ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
    ...(opts.cache === undefined ? {} : { cache: opts.cache }),
    ...(opts.signal === undefined ? {} : { signal: opts.signal }),
    ...(opts.bayleafBackend === undefined ? {} : { backend: opts.bayleafBackend }),
  })
  if (decision.status === "inconclusive") {
    issues.push({ ...row, reason: decision.reason })
    return false
  }
  ctx.coveredRuleIds.add(row.rule)
  const level = row.level ?? "smt-proved"
  const evidence = { model: row.witness, constraint: row.proposition, engine: "bayleaf" }
  if (decision.status === "violated") {
    const entry = domRules.find((item) => item.id === row.rule)!
    ctx.findings.push({
      code: row.rule,
      location,
      ...(row.column === undefined ? {} : { column: row.column }),
      severity: entry.defaultSeverity === "warn" ? "warning" : "error",
      level,
      message: row.violation,
      remediation: entry.remediation,
      counterexample: JSON.stringify(evidence),
      meta: { ...evidence, certifiedComplement: true, ...(row.witness.cegarWitness === undefined ? {} : { cegarWitness: row.witness.cegarWitness }) },
      receipt: decision.receipt,
    })
    return true
  }
  if (allowClaim && !issues.some((issue) => issue.rule === row.rule && issue.file === row.file)) {
    ctx.proved.push({
      ruleId: row.rule,
      file: row.file,
      line: row.line,
      subject: location,
      property: row.property,
      level,
      detail: JSON.stringify(evidence),
      receipt: decision.receipt,
    })
  }
  return false
}

export const runDom = async (ctx: SourceBatch): Promise<void> => {
  const enabled = new Set(domRules.filter((entry) => ctx.opts.enabledRuleIds.has(entry.id)).map((entry) => entry.id as DomRule))
  if (enabled.size === 0) return
  const model = await lowerProject(ctx)
  const allCss = [...model.sources.values()]
  const rows = new Map<string, { row: Projection; allowClaim: boolean }>()
  const html = [...new Set(model.plans.map((plan) => plan.path))].flatMap((path) => (/\.html?$/i.test(path) ? [[path, ctx.opts.project.readFile(path)]] : []))
  const input = computeDigest(JSON.stringify([ctx.codeFiles, allCss, html]))
  const incomplete: Incomplete[] = []
  const waits: WaitResult[] = []
  const only = ctx.opts.onlyFiles
  for (const plan of model.plans) {
    const active = new Set([...plan.rules].filter((code) => enabled.has(code)))
    if (active.size === 0) continue
    const selectedByDependency =
      only === undefined ||
      only.has(plan.path) ||
      [...plan.modulePaths].some((path) => only.has(path)) ||
      plan.styleSources.some((source) => only.has(source.filePath)) ||
      (plan.styleSources.length > 0 && allCss.some((source) => only.has(source.filePath)))
    if (!selectedByDependency) continue
    if (ctx.opts.skipProve && active.delete(WAIT)) incomplete.push({ file: plan.path, line: 1, rule: WAIT, reason: "Timed DOM verification was disabled." })
    if (active.size === 0) continue
    const result = await exploreDom(ctx, model, plan, active, allCss)
    incomplete.push(...result.issues)
    waits.push(...result.timed)
    const incompleteRules = new Set(result.issues.map((item) => item.rule))
    for (const row of result.rows) {
      const key = JSON.stringify([row.rule, siteLocation(row), row.property, row.proposition, row.level])
      const allowClaim = !incompleteRules.has(row.rule) && (rows.get(key)?.allowClaim ?? true)
      rows.set(key, { row: rows.get(key)?.row ?? row, allowClaim })
    }
  }
  const owned = ctx.proved.length
  const failedSites = new Set<string>()
  for (const { row, allowClaim } of rows.values()) {
    const site = JSON.stringify([row.rule, siteLocation(row), row.property])
    if (failedSites.has(site)) continue
    if (await decide(ctx, row, incomplete, input, allowClaim)) failedSites.add(site)
  }
  timedResult(ctx, waits, incomplete, input)
  const blocked = new Set(incomplete.map((issue) => `${issue.rule}:${issue.file}`))
  const refuted = new Set(ctx.findings.filter((item) => item.severity !== "inconclusive").map((item) => `${item.code}:${item.location}`))
  for (let index = ctx.proved.length - 1; index >= owned; index -= 1) {
    const claim = ctx.proved[index]!
    if (blocked.has(`${claim.ruleId}:${claim.file}`) || refuted.has(`${claim.ruleId}:${claim.subject}`)) ctx.proved.splice(index, 1)
  }
  const reported = new Set<string>()
  for (const issue of incomplete) {
    const location = siteLocation(issue)
    const key = JSON.stringify([issue.rule, location, issue.reason])
    if (reported.has(key)) continue
    reported.add(key)
    ctx.findings.push({
      code: issue.rule,
      location,
      ...(issue.column === undefined ? {} : { column: issue.column }),
      severity: "inconclusive",
      level: "unverified",
      message: issue.reason,
    })
  }
  if (rows.size > 0 || incomplete.length > 0 || waits.length > 0)
    ctx.trustBoundary.push({
      surface: "DOM layout, focus, dispatch and style tasks",
      reason: modelBoundary,
      mitigation: "Replay reported DOM and CSS states on the target browser and supply any omitted components or stylesheets.",
    })
}
