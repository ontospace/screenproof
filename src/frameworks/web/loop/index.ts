import { everyAsync } from "../../../lang/ts/async"
import { performance } from "node:perf_hooks"
import type { SourceBatch } from "../../../standard/define"
import type { RuleCatalogEntry } from "../../../standard/metadata"
import { computeDigest } from "../../../receipt"
import { decideKernel } from "../../../verify/kernel-decision"
import { explore, replayBrowser } from "./explore"
import { CAUSE, DRIFT, RACE, REJECT, STARVE, locationOf, siteOf, type LoopRule, type Site } from "./model"
import { digestRun, obligations, replayData, type Obligation } from "./observations"
import { lowerProject } from "./source"

const boundary =
  "Closed local scripts in one active Window, finite modeled browser inputs, task sources and FIFO microtasks. Timer witnesses use the exact integral or eighth-millisecond clock profile with stable wall time. The model has a finite clock horizon and assumes no browser delivery deadline."

const rule = (id: LoopRule, title: string, summary: string, remediation: string): RuleCatalogEntry => ({
  id,
  title,
  summary,
  remediation,
  pack: "web",
  preset: "strict",
  category: "correctness",
  defaultSeverity: id === DRIFT || id === RACE ? "warn" : "error",
  proofLevel: "bounded-model-checked",
  needs: ["ast", "model-checker", "bayleaf"],
  trustBoundary: boundary,
})

export const loopRules: readonly RuleCatalogEntry[] = [
  rule(
    RACE,
    "Browser event-loop task races",
    "Checks shared-state observations under legal cross-queue orderings and click delivery after a pointer press.",
    "Put dependent work in an explicit completion chain and keep the pressed control mounted until its interaction completes."
  ),
  rule(
    DRIFT,
    "Timer delivery precision",
    "Checks whether elapsed-clock conditions change under timer nesting, legal queue delay, or browser-added delay.",
    "Base elapsed-time calculations on measured time and permit callbacks to run later than their requested delay."
  ),
  rule(
    CAUSE,
    "Causal effects from read-only events",
    "Checks network, navigation, and storage effects reachable from a read-only event declaration such as @screenproof-no-effects.",
    "Keep requests, navigation, and persistence behind a separate event. Check who registers and who settles promise reactions."
  ),
  rule(
    STARVE,
    "Microtask and observer feedback",
    "Checks recurrent microtask checkpoints and changed ResizeObserver boxes that the rendering depth rule defers.",
    "Stop rescheduling when the state is stable. Move resize-triggering work outside the active observer delivery when appropriate."
  ),
  rule(
    REJECT,
    "Unhandled promise rejection timing",
    "Checks if the browser can report a rejected promise before a handler is attached to that promise.",
    "Register a rejection handler before yielding to a later task."
  ),
]

interface Issue {
  readonly site: Site
  readonly rule: LoopRule
  readonly reason: string
}

const unknown = (ctx: SourceBatch, issue: Issue): void => {
  ctx.findings.push({
    code: issue.rule,
    location: locationOf(issue.site),
    column: issue.site.column,
    severity: "inconclusive",
    level: "unverified",
    message: issue.reason,
  })
}

const level = "bounded-model-checked" as const

export const runLoop = async (ctx: SourceBatch): Promise<void> => {
  const { opts } = ctx
  const enabled = new Set(loopRules.filter(({ id }) => opts.enabledRuleIds.has(id)).map(({ id }) => id as LoopRule))
  if (enabled.size === 0) return
  const project = await lowerProject(ctx)
  const sourceDigest = computeDigest(JSON.stringify(project.digestInput))
  const issues = new Map<string, Issue>()
  const reported = new Set<string>()
  const blockedProof = new Set<string>()
  const pending: {
    readonly row: Obligation
    readonly variants: readonly Obligation[]
    readonly canClaim: boolean
    readonly scene: (typeof project.loopScenes)[number]
    readonly active: ReadonlySet<LoopRule>
  }[] = []
  const note = (site: Site, rule: LoopRule, reason: string): void => {
    const location = locationOf(site)
    issues.set(JSON.stringify([rule, location, reason]), { site, rule, reason })
    blockedProof.add(JSON.stringify([rule, site.file]))
  }
  for (const scene of project.loopScenes) {
    if (
      opts.onlyFiles !== undefined &&
      ![...scene.paths].some((path) => opts.onlyFiles!.has(path)) &&
      !(scene.document !== undefined && scene.document.sheets.length > 0 && project.stylesheets.some((sheet) => opts.onlyFiles!.has(sheet.filePath)))
    )
      continue
    const active = new Set(scene.candidates.flatMap(({ rules }) => rules).filter((id) => enabled.has(id)))
    if (active.size === 0) continue
    const anchor = (id: LoopRule): Site => siteOf(scene.candidates.find(({ rules }) => rules.includes(id))!.node, project.scriptUrls)
    if (opts.skipProve || opts.skipSmt || opts.signal?.aborted) {
      for (const id of active) note(anchor(id), id, opts.signal?.aborted ? "Browser event-loop verification was cancelled." : "The browser event-loop kernel was disabled.")
      continue
    }
    const perSceneDeadline = opts.timeoutMs === undefined ? undefined : performance.now() + opts.timeoutMs
    const result = await explore(ctx, project, scene, active, perSceneDeadline)
    for (const { site, reason } of result.issues) for (const id of active) note(site, id, reason)
    if (active.has(DRIFT)) for (const run of result.runs) for (const gap of run.host.vm.clockGaps) note(gap.site, DRIFT, gap.reason)
    const rows = obligations(result.runs, active)
    const unsafe = new Set(rows.filter((row) => row.violationExpected).map((row) => JSON.stringify([row.rule, locationOf(row.site)])))
    const causalLeak = rows.some((row) => row.rule === CAUSE && row.violationExpected)
    const safeRows = new Map<string, Obligation[]>()
    for (const row of rows) {
      const key = JSON.stringify([row.rule, locationOf(row.site), row.property])
      if (row.violationExpected) {
        pending.push({ row, variants: [row], canClaim: false, scene, active })
        continue
      }
      const site = JSON.stringify([row.rule, locationOf(row.site)])
      if (unsafe.has(site) || (row.rule === CAUSE && causalLeak) || result.issues.length > 0) continue
      const related = safeRows.get(key) ?? []
      related.push(row)
      safeRows.set(key, related)
    }
    for (const variants of safeRows.values()) {
      const row = variants[0]!
      const unique = [...new Map(variants.map((item) => [item.proposition, item])).values()]
      if (unique.length > 32) {
        note(row.site, row.rule, "The site exceeded its 32 distinct kernel obligations per modeled input and schedule group.")
        continue
      }
      pending.push({ row, variants: unique, canClaim: true, scene, active })
    }
  }
  pending.sort((a, b) => Number(b.row.violationExpected) - Number(a.row.violationExpected))
  const passing = new Set<string>()
  const firstClaim = ctx.proved.length
  for (const { row, variants, canClaim, scene, active } of pending) {
    const location = locationOf(row.site)
    const key = JSON.stringify([row.rule, location])
    const claimKey = JSON.stringify([key, row.property])
    if (reported.has(key) || (!row.violationExpected && (passing.has(claimKey) || !canClaim || blockedProof.has(JSON.stringify([row.rule, row.site.file]))))) continue
    if (opts.signal?.aborted) {
      note(row.site, row.rule, "Browser event-loop verification was cancelled.")
      continue
    }
    if (row.violationExpected) {
      const checked = await everyAsync(row.runs, async (run) => {
        const deadline = opts.timeoutMs === undefined ? undefined : performance.now() + opts.timeoutMs
        const replay = await replayBrowser(ctx, project, scene, active, run.selection, deadline)
        return replay.clocks !== undefined && digestRun(replay) === digestRun(run)
      })
      if (!checked) {
        note(row.site, row.rule, "The event-loop counterexample did not replay against the source and legal host transitions.")
        continue
      }
    }
    const proposition = variants.map((item) => "(" + item.proposition + ")").join(" && ")
    const evidence = {
      ...row.witness,
      engine: "bayleaf",
      scheduleEngine: row.rule === DRIFT ? "exact-dbm" : "explicit browser transition exploration",
      constraint: proposition,
      replay: row.runs.map(replayData),
      ...(variants.length > 1 ? { alternatives: variants.slice(1).map((item) => ({ observation: item.witness, replay: item.runs.map(replayData) })) } : {}),
    }
    const decision = await decideKernel({
      kernelId: "web/EventLoopCausalityKernel",
      ruleId: row.rule,
      proposition,
      source: JSON.stringify([sourceDigest, location, evidence]),
      ...(opts.cache === undefined ? {} : { cache: opts.cache }),
      ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
      ...(opts.signal === undefined ? {} : { signal: opts.signal }),
      ...(opts.bayleafBackend === undefined ? {} : { backend: opts.bayleafBackend }),
    })
    if (decision.status === "inconclusive") {
      note(row.site, row.rule, decision.reason)
      continue
    }
    if ((decision.status === "violated") !== row.violationExpected) {
      note(row.site, row.rule, "The kernel relation disagreed with the replayed browser projection.")
      continue
    }
    ctx.coveredRuleIds.add(row.rule)
    if (decision.status === "violated") {
      const info = loopRules.find(({ id }) => id === row.rule)!
      ctx.findings.push({
        code: row.rule,
        location,
        column: row.site.column,
        severity: info.defaultSeverity === "warn" ? "warning" : "error",
        message: row.violation,
        remediation: info.remediation,
        level,
        counterexample: JSON.stringify(evidence),
        meta: evidence,
        receipt: decision.receipt,
      })
      reported.add(key)
    } else {
      ctx.proved.push({
        ruleId: row.rule,
        file: row.site.file,
        line: row.site.line,
        subject: location,
        property: row.property,
        level,
        detail: JSON.stringify(evidence),
        receipt: decision.receipt,
      })
      passing.add(claimKey)
    }
  }
  for (let index = ctx.proved.length - 1; index >= firstClaim; index -= 1) {
    const claim = ctx.proved[index]!
    if (blockedProof.has(JSON.stringify([claim.ruleId, claim.file]))) ctx.proved.splice(index, 1)
  }
  for (const issue of issues.values()) unknown(ctx, issue)
  if (pending.length > 0 || issues.size > 0) {
    ctx.trustBoundary.push({
      surface: "Window task sources, promise jobs, observers and timers",
      reason: boundary,
      mitigation: "Check the recorded schedule, document assumptions, and browser clock profile when using the result.",
    })
  }
}
