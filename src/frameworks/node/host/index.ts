import { computeDigest } from "../../../receipt"
import type { SourceBatch } from "../../../standard/define"
import type { RuleCatalogEntry } from "../../../standard/metadata"
import { decideKernel, type KernelDecision } from "../../../verify/kernel-decision"
import { ALS, EMITTER, FILE, STREAM, TICK, location, type Issue, type Observation, type Rule, type Site } from "./model"
import { lowerNode } from "./source"

const boundary =
  "Node source entry points and resolved built-ins on the POSIX host profile. Evidence records local activation inputs, task order, host effects and exploration bounds."

const definition = (id: Rule, title: string, summary: string, remediation: string): RuleCatalogEntry => ({
  id,
  pack: "node",
  preset: "strict",
  category: "correctness",
  title,
  defaultSeverity: "error",
  proofLevel: "smt-proved",
  trustBoundary: boundary,
  needs: ["ast", "bayleaf", "model-checker"],
  summary,
  remediation,
})

export const hostRules: readonly RuleCatalogEntry[] = [
  definition(
    TICK,
    "Node next-tick queue progress",
    "Checks whether recursive next ticks can keep the event loop from reaching poll, timer, and check tasks.",
    "Bound the next-tick chain or yield through setImmediate when pending input and output must progress."
  ),
  definition(
    EMITTER,
    "EventEmitter error delivery and listener lifetime",
    "Checks error listener identity and order, and tracks listener growth across repeated requests.",
    "Attach the error listener before delivery can occur. Remove per-request listeners when the request completes."
  ),
  definition(
    ALS,
    "AsyncLocalStorage callback context",
    "Checks the context captured by Node scheduling and manually transferred callbacks.",
    "Register the callback under the request context or bind it to an AsyncResource created under that context."
  ),
  definition(
    STREAM,
    "Node stream backpressure and pipe errors",
    "Checks writes after a false return and traces errors between connected stream endpoints.",
    "Wait for drain after a false write result and use pipeline for related stream lifetimes."
  ),
  definition(
    FILE,
    "File operation consistency and child argument fidelity",
    "Checks interleaved file existence and whether a child process receives the intended argument boundaries.",
    "Handle the file operation result directly and pass child arguments as an explicit array to execFile or spawn."
  ),
]

const siteId = (rule: Rule, site: Site): string => JSON.stringify([rule, site.file, site.offset])
const subjectId = (row: Observation): string => JSON.stringify([siteId(row.rule, row.site), row.subject])
const evidence = (row: Observation) => ({
  ...row.facts,
  subject: row.subject,
  engine: "bayleaf",
  constraint: row.proposition,
  trace: row.trace,
  source: location(row.site),
})
const violationSize = (row: Observation): number => row.trace.length

const decide = async (ctx: SourceBatch, row: Observation, digest: string): Promise<KernelDecision> => {
  const { opts } = ctx
  if (opts.signal?.aborted) return { status: "inconclusive", reason: "Node host verification was cancelled." }
  if (opts.skipSmt || opts.skipProve) return { status: "inconclusive", reason: "Node host kernel verification was disabled." }
  try {
    return await decideKernel({
      kernelId: "node/NodeHostStreamsKernel",
      ruleId: row.rule,
      proposition: row.proposition,
      source: JSON.stringify([digest, row.site, row.subject, row.facts, row.trace]),
      ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
      ...(opts.cache === undefined ? {} : { cache: opts.cache }),
      ...(opts.signal === undefined ? {} : { signal: opts.signal }),
      ...(opts.bayleafBackend === undefined ? {} : { backend: opts.bayleafBackend }),
    })
  } catch (error) {
    return { status: "inconclusive", reason: error instanceof Error ? error.message : "Node host kernel verification failed." }
  }
}

type Success = Extract<KernelDecision, { status: "holds" | "violated" }>
interface Certified {
  readonly row: Observation
  readonly certificate: Success
}

export const runHost = async (ctx: SourceBatch): Promise<void> => {
  const enabled = new Set(hostRules.filter((rule) => ctx.opts.enabledRuleIds.has(rule.id)).map((rule) => rule.id as Rule))
  if (enabled.size === 0) return
  const lowered = await lowerNode(ctx, enabled)
  if (lowered.rows.length === 0 && lowered.issues.length === 0) return
  const issues: Issue[] = [...lowered.issues]
  const digest = computeDigest(JSON.stringify(ctx.codeFiles))
  const sites = new Map<string, Observation[]>()
  for (const row of lowered.rows) {
    const key = subjectId(row)
    const group = sites.get(key) ?? []
    group.push(row)
    sites.set(key, group)
  }
  const claims: { readonly row: Observation; readonly alternatives: readonly Certified[] }[] = []
  for (const group of sites.values()) {
    const byProposition = new Set<string>()
    const alternatives: Certified[] = []
    let violated: Certified | undefined
    for (const row of group.sort((a, b) => violationSize(a) - violationSize(b))) {
      if (byProposition.has(row.proposition)) continue
      byProposition.add(row.proposition)
      const certificate = await decide(ctx, row, digest)
      if (certificate.status === "inconclusive") issues.push({ site: row.site, rule: row.rule, reason: certificate.reason })
      else if (certificate.status === "holds") alternatives.push({ row, certificate })
      else if (row.sufficient === true) {
        issues.push({ site: row.site, rule: row.rule, reason: row.message })
      } else {
        violated = { row, certificate }
        break
      }
    }
    if (violated !== undefined) {
      const { row, certificate } = violated
      const details = { ...evidence(row), certifiedComplement: true }
      ctx.coveredRuleIds.add(row.rule)
      ctx.findings.push({
        code: row.rule,
        severity: "error",
        level: "smt-proved",
        location: location(row.site),
        column: row.site.column,
        message: row.message,
        remediation: hostRules.find((entry) => entry.id === row.rule)!.remediation,
        counterexample: JSON.stringify(details),
        meta: details,
        receipt: certificate.receipt,
      })
    } else if (alternatives.length > 0) claims.push({ row: alternatives[0]!.row, alternatives })
  }

  const incomplete = new Set(issues.map((item) => siteId(item.rule, item.site)))
  for (const { row, alternatives } of claims) {
    if (incomplete.has(siteId(row.rule, row.site))) continue
    ctx.coveredRuleIds.add(row.rule)
    ctx.proved.push({
      ruleId: row.rule,
      file: row.site.file,
      line: row.site.line,
      subject: location(row.site) + " " + row.subject,
      property: row.property,
      level: "smt-proved",
      receipt: alternatives[0]!.certificate.receipt,
      detail: JSON.stringify({
        ...evidence(row),
        projections: alternatives.map((item) => ({ model: evidence(item.row), receipt: item.certificate.receipt })),
        exhaustiveWithin: lowered.bounds,
      }),
    })
  }

  const reported = new Set<string>()
  for (const item of issues) {
    const key = JSON.stringify([siteId(item.rule, item.site), item.reason])
    if (reported.has(key)) continue
    reported.add(key)
    ctx.findings.push({
      code: item.rule,
      location: location(item.site),
      column: item.site.column,
      severity: "inconclusive",
      level: "unverified",
      message: item.reason,
    })
  }
  ctx.trustBoundary.push({
    surface: "Node host callbacks, streams, file paths, and child arguments",
    reason: boundary,
    mitigation: "Supply local source entry points, input types, object construction, and supported native APIs to close incomplete paths.",
  })
}
