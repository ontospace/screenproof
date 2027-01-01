import type { SourceBatch } from "../../../standard/define"
import type { RuleCatalogEntry } from "../../../standard/metadata"
import { computeDigest, type EngineReceipt } from "../../../receipt"
import { decideKernel, type KernelDecision } from "../../../verify/kernel-decision"
import { location } from "../nav/model"
import { fetchConfiguration } from "./configuration"
import { ABORT, BODY, CORS, LOCK, ORIGIN, STATUS, TEXT, type FetchRule, type Issue, type Row } from "./model"
import { candidateIssues, explore, lowerProject } from "./source"

const boundary =
  "Finite local browser entry inputs, resource identities, declared response routes and exact bounded task schedules. HTTP outcomes without route data are finite structural samples. Unresolved operations and incomplete schedules stay outside claims."

const rule = (id: FetchRule, title: string, summary: string, remediation: string): RuleCatalogEntry => ({
  id,
  pack: "web",
  preset: "strict",
  category: "correctness",
  title,
  summary,
  remediation,
  proofLevel: "bounded-model-checked",
  defaultSeverity: "error",
  trustBoundary: boundary,
  needs: ["ast", "model-checker", "bayleaf"],
})

export const fetchRules: readonly RuleCatalogEntry[] = [
  rule(
    BODY,
    "Fetch body reuse",
    "Checks that a Fetch body can be consumed or cloned at each reached operation, with identity through aliases and reader locks.",
    "Read a body once. Clone it before either copy is read or locked when it needs multiple consumers."
  ),
  rule(
    LOCK,
    "Readable stream lock lifetime",
    "Checks that each acquired reader releases the stream lock or transfers reader ownership on every explored exit.",
    "Use a finally block to release the reader lock and cancel the reader separately when the source needs cancellation."
  ),
  rule(
    STATUS,
    "Fetch status and opaque responses",
    "Checks JSON and stream access against reachable response statuses and Fetch filters, including null bodies and opaque redirects.",
    "Check the response type, status, or body where the operation requires content. Decode a non-success response when its protocol defines a body."
  ),
  rule(
    CORS,
    "CORS credentials and redirect conformance",
    "Checks the credential mode and response headers on associated CORS exchanges and the browser's credential handling across redirects.",
    "Match the exact requesting origin and enable credentials on a credentialed CORS response. Give each redirect target its own credential policy."
  ),
  rule(
    ORIGIN,
    "Opaque origin serialization equality",
    "Checks two reached origin values for equality after URL canonicalization, including distinct origins that both serialize as null.",
    "Use an explicit equality check on trusted tuple origins. Reject the null serialization before using equality to establish identity."
  ),
  rule(
    ABORT,
    "Abort signal races and listener lifetime",
    "Checks repeat Fetch attempts and observable commits against an associated signal, and listener release on retained signals.",
    "Stop retries and observable updates after the operation signal aborts. Remove listeners on every completion or give them an equivalent owner lifetime."
  ),
  rule(
    TEXT,
    "UTF-8 decoder chunk cuts",
    "Checks that the reached decode calls preserve UTF-8 across stream chunk boundaries and finish any pending decoder state.",
    "Reuse one decoder with stream enabled for chunks of a continuous byte stream. Flush it once when the stream ends."
  ),
]

interface Group {
  readonly unique: Map<string, Row>
  capped: boolean
}
interface Decision {
  readonly result: KernelDecision
  readonly rows: readonly Row[]
  readonly traceReceipt?: EngineReceipt
}
const keyFor = (item: Pick<Row, "site" | "rule">): string => JSON.stringify([item.rule, location(item.site)])

const query = async (ctx: SourceBatch, input: string, rows: readonly Row[], checked?: EngineReceipt): Promise<Decision> => {
  const first = rows[0]!
  const { opts } = ctx
  const proposition = rows.map(({ proposition }) => "(" + proposition + ")").join(" && ")
  const decide = (condition: string) =>
    decideKernel({
      kernelId: "web/FetchStreamsAbortKernel",
      ruleId: first.rule,
      proposition: condition,
      source: JSON.stringify([input, keyFor(first), rows.map((row) => [row.input, row.evidence, row.certificate])]),
      cache: opts.cache,
      signal: opts.signal,
      backend: opts.bayleafBackend,
      timeoutMs: opts.timeoutMs,
    })
  const certificates = rows.flatMap((row) => (row.certificate === undefined ? [] : [row.certificate]))
  let traceReceipt = checked
  if (traceReceipt === undefined && certificates.length > 0) {
    const validity = await decide(certificates.map((value) => "(" + value + ")").join(" && "))
    if (validity.status !== "holds") {
      return { result: { status: "inconclusive", reason: validity.status === "inconclusive" ? validity.reason : "The kernel did not validate the byte-transition trace." }, rows }
    }
    traceReceipt = validity.receipt
  }
  const result = await decide(proposition)
  if (result.status === "violated" && rows.length > 1) {
    const middle = Math.ceil(rows.length / 2)
    const left = await query(ctx, input, rows.slice(0, middle), traceReceipt)
    if (left.result.status === "violated") return left
    const right = await query(ctx, input, rows.slice(middle), traceReceipt)
    if (right.result.status === "violated") return right
    return { result: { status: "inconclusive", reason: "A compound refutation could not be bound to a concrete source execution." }, rows }
  }
  return { result, rows, traceReceipt }
}

export const runFetch = async (ctx: SourceBatch): Promise<void> => {
  const { opts } = ctx
  const active = new Set(fetchRules.filter(({ id }) => opts.enabledRuleIds.has(id)).map(({ id }) => id as FetchRule))
  if (active.size === 0) return
  const project = await lowerProject(ctx, active)
  if (project.plans.length === 0) return
  const issues: Issue[] = []
  const groups = new Map<string, Group>()
  if (opts.skipSmt || opts.skipProve || opts.signal?.aborted) {
    issues.push(...candidateIssues(project, opts.signal?.aborted ? "The Fetch verification was cancelled." : "Bayleaf Fetch verification was disabled."))
  } else {
    let config: ReturnType<typeof fetchConfiguration> | undefined
    try {
      config = fetchConfiguration(opts.options)
    } catch (error) {
      if (!(error instanceof TypeError)) throw error
      issues.push(...candidateIssues(project, error.message))
    }
    if (config !== undefined) {
      const lowered = await explore(project, config)
      issues.push(...lowered.issues)
      for (const row of lowered.rows) {
        const key = keyFor(row)
        const bucket = groups.get(key) ?? { unique: new Map<string, Row>(), capped: false }
        if (bucket.unique.size < 96 || bucket.unique.has(JSON.stringify([row.proposition, row.certificate])))
          bucket.unique.set(JSON.stringify([row.proposition, row.certificate]), row)
        else if (!bucket.capped) {
          bucket.capped = true
          issues.push({ rule: row.rule, site: row.site, reason: "The reached source site exceeded 96 distinct protocol states." })
        }
        groups.set(key, bucket)
      }
    }
  }

  const input = computeDigest(
    JSON.stringify([ctx.codeFiles.toSorted((a, b) => a.path.localeCompare(b.path)), [...(opts.options ?? [])].toSorted(([a], [b]) => a.localeCompare(b))])
  )
  const incomplete = new Set(issues.map(keyFor))
  const violated = new Set<string>()
  for (const [key, bucket] of groups) {
    const rows = [...bucket.unique.values()]
    const { rule: id, site } = rows[0]!
    const result = await query(ctx, input, rows)
    const { result: decision } = result
    if (decision.status === "inconclusive") {
      issues.push({ rule: id, site, reason: decision.reason })
      continue
    }
    if (opts.signal?.aborted) {
      issues.push({ rule: id, site, reason: "The Fetch verification was cancelled." })
      continue
    }
    if (decision.status === "violated") {
      const row = result.rows[0]!
      let replay: Awaited<ReturnType<Row["replay"]>>
      try {
        replay = await row.replay()
      } catch (error) {
        const cause = error instanceof Error ? error.message : "The runtime replay failed."
        issues.push({ rule: id, site, reason: cause })
        continue
      }
      if (opts.signal?.aborted) {
        issues.push({ rule: id, site, reason: "The Fetch verification was cancelled during runtime replay." })
        continue
      }
      if (replay === undefined) {
        issues.push({ rule: id, site, reason: "The solver refutation could not be replayed with the concrete runtime values." })
        continue
      }
      ctx.coveredRuleIds.add(id)
      violated.add(key)
      const witness = {
        ...row.evidence,
        input: row.input,
        sourceDigest: input,
        replay,
        constraint: row.proposition,
        certificate: row.certificate,
        traceReceipt: result.traceReceipt,
        engine: "bayleaf",
      }
      ctx.findings.push({
        code: id,
        message: row.violation,
        severity: "error",
        level: "bounded-model-checked",
        location: location(site),
        column: site.column,
        remediation: fetchRules.find((entry) => entry.id === id)!.remediation,
        counterexample: JSON.stringify(witness),
        meta: witness,
        receipt: decision.receipt,
      })
    } else if (!bucket.capped && !incomplete.has(key)) {
      ctx.coveredRuleIds.add(id)
      ctx.proved.push({
        ruleId: id,
        file: site.file,
        line: site.line,
        subject: location(site),
        property: rows[0]!.property,
        level: "bounded-model-checked",
        detail: JSON.stringify({
          sourceDigest: input,
          boundary,
          traceReceipt: result.traceReceipt,
          projections: rows.map(({ evidence, proposition, input, certificate }) => ({ evidence, proposition, input, certificate })),
        }),
        receipt: decision.receipt,
      })
    }
  }

  const reported = new Set<string>()
  for (const issue of issues) {
    const key = keyFor(issue)
    if (reported.has(key) || violated.has(key)) continue
    reported.add(key)
    ctx.findings.push({ code: issue.rule, location: location(issue.site), column: issue.site.column, severity: "inconclusive", level: "unverified", message: issue.reason })
  }
  if (groups.size > 0 || issues.length > 0)
    ctx.trustBoundary.push({
      surface: "Browser Fetch, Streams, URL, DOM AbortSignal, and UTF-8 decoding",
      reason: boundary,
      mitigation:
        "Provide local source, exact response routes and bounded inputs for the reachable operation. Use the counterexample route and task inputs to replay browser behavior.",
    })
}
