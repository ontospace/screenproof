import type { SourceBatch } from "../../../standard/define"
import type { RuleCatalogEntry } from "../../../standard/metadata"
import { computeDigest } from "../../../receipt"
import { decideKernel, type KernelDecision } from "../../../verify/kernel-decision"
import { exploreStorage, type Witnessed } from "./explore"
import { IDB, LOCK, RACE, STORAGE, TRANSFER, WAIT, locationOf, siteOf, type Incomplete, type StorageRule } from "./model"
import { lowerProject } from "./source"

const boundary =
  "Closed local browser scripts, reachable contexts and messages, finite inputs and schedules, initially empty origin databases and web storage, a secure shared storage key and available cross-origin isolation."

const rule = (id: StorageRule, title: string, summary: string, remediation: string): RuleCatalogEntry => ({
  id,
  title,
  summary,
  remediation,
  pack: "web",
  preset: "strict",
  category: "correctness",
  defaultSeverity: "error",
  proofLevel: "bounded-model-checked",
  needs: ["ast", "model-checker", "bayleaf"],
  trustBoundary: boundary,
})

export const storageRules: readonly RuleCatalogEntry[] = [
  rule(
    RACE,
    "Shared buffer data races",
    "Checks shared-memory ranges and happens-before order across reachable browser agents.",
    "Use consistent atomic views and a synchronization protocol for accesses that can overlap."
  ),
  rule(
    WAIT,
    "Atomics wait and notification hazards",
    "Checks blocking-agent eligibility and whether a notification can be discarded before an indefinite wait registers.",
    "Wait in a supported worker or use waitAsync. Publish a state change before notifying so a late waiter observes the new state."
  ),
  rule(
    TRANSFER,
    "Transferable use after transfer",
    "Checks sender object and view lifetimes after a successful structured transfer.",
    "Keep a copy for the sender or use the received object after transfer."
  ),
  rule(
    IDB,
    "IndexedDB transaction and upgrade lifetime",
    "Checks transaction active jobs, store-scope scheduling and the connection barrier for a real upgrade.",
    "Issue dependent requests in an active transaction job. Close existing connections on versionchange."
  ),
  rule(
    LOCK,
    "Web Locks acquisition cycles",
    "Checks cycles involving queued locks and retained locks whose callbacks depend on pending acquisitions.",
    "Acquire locks in a consistent order or release the outer lock before waiting for the next request."
  ),
  rule(
    STORAGE,
    "Cross-context storage updates",
    "Checks writes based on a stale snapshot of the same Web Storage key.",
    "Use a shared exclusive Web Lock for the read and write or use an IndexedDB readwrite transaction."
  ),
]

interface Group {
  readonly sample: Witnessed
  readonly variations: Map<string, Witnessed>
  incomplete: boolean
}

const query = async (ctx: SourceBatch, input: string, rows: readonly Witnessed[]): Promise<KernelDecision> => {
  const first = rows[0]!
  const { opts } = ctx
  const proposition = rows.length === 1 ? first.formula : rows.map((item) => "(" + item.formula + ")").join(" && ")
  return await decideKernel({
    kernelId: "web/StorageWorkerMemoryKernel",
    ruleId: first.rule,
    proposition,
    source: JSON.stringify([input, locationOf(first.site), first.property, rows.map(({ witness, replay }) => [witness, replay.document, replay.choices])]),
    timeoutMs: opts.timeoutMs,
    cache: opts.cache,
    signal: opts.signal,
    backend: opts.bayleafBackend,
  })
}

type SiteDecision = { readonly decision: KernelDecision; readonly rows: readonly Witnessed[] }
const decideSite = async (ctx: SourceBatch, input: string, rows: readonly Witnessed[]): Promise<SiteDecision> => {
  const result = await query(ctx, input, rows)
  if (result.status !== "violated" || rows.length === 1) return { decision: result, rows }
  // The complement of the conjunction is evidence that at least one row
  // fails. Certify the exact row before returning its runnable replay.
  const split = Math.ceil(rows.length / 2)
  const left = await decideSite(ctx, input, rows.slice(0, split))
  if (left.decision.status === "violated") return left
  const right = await decideSite(ctx, input, rows.slice(split))
  return right.decision.status === "violated" || left.decision.status === "holds" ? right : left
}

export const runStorage = async (ctx: SourceBatch): Promise<void> => {
  const { opts } = ctx
  const enabled = new Set(storageRules.filter((entry) => opts.enabledRuleIds.has(entry.id)).map((entry) => entry.id as StorageRule))
  if (enabled.size === 0) return
  const project = await lowerProject(ctx)
  if (project === undefined) return
  const issues: Incomplete[] = []
  const groups = new Map<string, Group>()
  const blocked = new Map<StorageRule, Set<string>>()
  for (const scene of project.scenes) {
    if (opts.onlyFiles !== undefined && ![...scene.paths].some((path) => opts.onlyFiles?.has(path))) continue
    const active = new Set(scene.candidates.flatMap((candidate) => candidate.rules).filter((rule) => enabled.has(rule)))
    if (active.size === 0) continue
    if (opts.skipProve || opts.skipSmt || opts.signal?.aborted) {
      for (const id of active) {
        const anchor = scene.candidates.find((candidate) => candidate.rules.includes(id))!
        issues.push({
          rule: id,
          site: siteOf(anchor.node),
          reason: opts.signal?.aborted ? "Browser storage verification was cancelled." : "Bayleaf storage verification was disabled.",
        })
      }
      continue
    }
    const outcome = await exploreStorage(ctx, project, scene, active)
    issues.push(...outcome.issues)
    for (const id of outcome.blocked) {
      const paths = blocked.get(id) ?? new Set<string>()
      for (const path of scene.paths) paths.add(path)
      blocked.set(id, paths)
    }
    for (const row of outcome.rows) {
      const key = JSON.stringify([row.rule, locationOf(row.site), row.property])
      const entry = groups.get(key) ?? { sample: row, variations: new Map(), incomplete: false }
      if (entry.variations.size < 96 || entry.variations.has(row.formula)) {
        if (!entry.variations.has(row.formula)) entry.variations.set(row.formula, row)
      } else if (!entry.incomplete) {
        entry.incomplete = true
        issues.push({ rule: row.rule, site: row.site, reason: "The source site reached the 96-distinct-obligation bound." })
      }
      groups.set(key, entry)
    }
  }

  const input = computeDigest(JSON.stringify([ctx.codeFiles, [...project.documents.keys()].map((path) => [path, opts.project.readFile(path)])]))
  const refuted = new Set<string>()
  const verified: { readonly sample: Witnessed; readonly claim: Parameters<SourceBatch["proved"]["push"]>[0] }[] = []
  for (const { sample, variations, incomplete } of groups.values()) {
    const { rule: id, site, property } = sample
    const location = locationOf(site)
    const key = JSON.stringify([id, location])
    if (refuted.has(key)) continue
    if (opts.signal?.aborted) {
      issues.push({ rule: id, site, reason: "Browser storage verification was cancelled." })
      continue
    }
    const { decision, rows } = await decideSite(ctx, input, [...variations.values()])
    if (decision.status === "inconclusive") {
      issues.push({ rule: id, site, reason: decision.reason })
      blocked.get(id)?.add(site.file)
      continue
    }
    ctx.coveredRuleIds.add(id)
    if (decision.status === "violated") {
      const witness = rows[0]!
      const evidence = { ...witness.witness, constraint: witness.formula, replay: witness.replay, input, engine: "bayleaf" }
      const definition = storageRules.find((entry) => entry.id === id)!
      ctx.findings.push({
        code: id,
        message: witness.violation,
        severity: "error",
        level: "bounded-model-checked",
        location,
        column: site.column,
        remediation: definition.remediation,
        counterexample: JSON.stringify(evidence),
        meta: evidence,
        receipt: decision.receipt,
      })
      refuted.add(key)
    } else if (!incomplete && !blocked.get(id)?.has(site.file)) {
      const evidence = { input, projections: rows.map(({ formula, replay }) => ({ formula, document: replay.document, choices: replay.choices })), boundary }
      verified.push({
        sample,
        claim: {
          ruleId: id,
          level: "bounded-model-checked",
          file: site.file,
          line: site.line,
          subject: location,
          property,
          detail: JSON.stringify(evidence),
          receipt: decision.receipt,
        },
      })
    }
  }
  for (const { sample, claim } of verified) {
    if (!refuted.has(JSON.stringify([sample.rule, locationOf(sample.site)])) && !issues.some((issue) => issue.rule === sample.rule && issue.site.file === sample.site.file))
      ctx.proved.push(claim)
  }
  const reported = new Set<string>()
  for (const { rule: id, site, reason } of issues) {
    const location = locationOf(site)
    const key = JSON.stringify([id, location, reason])
    if (reported.has(key)) continue
    reported.add(key)
    ctx.findings.push({ code: id, location, column: site.column, severity: "inconclusive", level: "unverified", message: reason })
  }
  if (groups.size > 0 || issues.length > 0)
    ctx.trustBoundary.push({
      surface: "Browser worker, transfer, lock, and storage execution",
      reason: boundary,
      mitigation: "Include local module, worker, and document entries. Replay the reported schedule with the target browser's storage and isolation configuration.",
    })
}
