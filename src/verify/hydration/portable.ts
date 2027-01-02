import { serverImageOutput } from "./output-flow"
import { deferredClockClaims } from "./ref-flow"
import { sourceSite } from "./render-ir"
// P28 initial hydration parity by relational execution of the same program.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../receipt"
import { compareMounts, type Comparison, type Difference } from "./compare"
import { renderDecider, formatAssignment, type Decision, type DecisionOptions } from "./decision"
import { nestingEdges } from "./nesting"
import type { RenderContext, Site } from "./render-ir"
import { entrySubject, executeRender, prepareRender, type ProjectRenderOptions, type RenderInconclusive, type RenderProof } from "./render-source"
import { replayDifference } from "./replay"
import { and, collectTerms, evaluate, objectIsNumber, equal, Terms, TRUE, type Origin, type Term } from "./terms"

export interface HydrationOptions extends ProjectRenderOptions, Omit<DecisionOptions, "replay" | "provenance"> {
  /** Separately resolved server entry when both host calls are supplied. */
  readonly serverMountExpression?: ProjectRenderOptions["mountExpression"]
  readonly pureHelpers?: readonly string[]
  /** Controls diagnostics for unresolved external render calls. Their result remains inconclusive. */
  readonly flagUnknownExternalCalls?: boolean
  readonly checkSsrDrift?: boolean
}

export type HydrationFindingCode =
  | "hydration-clock-mismatch"
  | "hydration-locale-timezone-mismatch"
  | "hydration-random-mismatch"
  | "hydration-env-branch"
  | "hydration-external-env-call"
  | "hydration-invalid-html-nesting"

export interface HydrationFinding {
  readonly code: HydrationFindingCode
  readonly subject: string
  readonly severity: "error" | "warning"
  readonly file: string
  readonly line: number
  readonly level: ProofLevel
  readonly message: string
  readonly suppressed: boolean
  readonly siteKey?: string
  readonly counterexample?: string
}

export interface HydrationReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly HydrationFinding[]
  readonly suppressedFindings: readonly HydrationFinding[]
  readonly proved: readonly RenderProof[]
  readonly inconclusive: readonly RenderInconclusive[]
  readonly smtQuery?: string
  readonly queries: readonly { readonly subject: string; readonly result: Decision["status"]; readonly query: string }[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

type RenderRule = "core/hydration-proof" | "deep/react/react-hydration-nondeterministic-render"

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Initial server and browser render",
    reason:
      "The executions receive the same typed serialized props and run before effects. The server lacks modeled browser globals; the host uses standard React and ECMAScript semantics with compatible Intl data.",
    mitigation: "Check the actual hydration entry, serialized data, host feature availability, and React runtime in the deployed environment.",
  },
  {
    surface: "Host tree and HTML parser transitions",
    reason: "The model compares rendered text, host tags, and attributes, with modeled HTML stack transitions. It propagates unknown render and parse behavior as inconclusive.",
    mitigation: "Use browser hydration checks for full platform markup, custom elements, and unknown components.",
  },
]

/** Cues select SSR inputs only. The rendered output determines the result. */
export const hasSsrCues = (source: string): boolean =>
  /["']use (?:client|server)["']/.test(source) ||
  /\b(?:hydrateRoot|renderToString|renderToPipeableStream|renderToReadableStream|getServerSideProps|getStaticProps)\b/.test(source) ||
  /(?:from|import\s*\()\s*["'](?:next\/|@remix-run\/|react-dom\/server|react-server-dom)/.test(source)

const CODES: Record<Origin["kind"], HydrationFindingCode> = {
  browser: "hydration-env-branch",
  clock: "hydration-clock-mismatch",
  locale: "hydration-locale-timezone-mismatch",
  random: "hydration-random-mismatch",
  external: "hydration-external-env-call",
}

const matchOtherSources = (diff: Difference, cause: Origin | undefined): Term[] => {
  if (!cause) return []
  const { variables } = collectTerms([...diff.conditions, diff.term])
  const shared: Term[] = []
  for (const server of variables) {
    if (server.world !== "ssr" || !server.origin || server.origin.kind === cause.kind) continue
    const client = variables.find((candidate) => candidate.world === "csr" && candidate.label === server.label)
    if (client) shared.push(server.sort === "Float64" ? objectIsNumber(server, client) : equal(server, client))
  }
  return shared
}

export const verifyHydration = async (source: string, opts: HydrationOptions = {}): Promise<HydrationReport> => analyzeHydration("core/hydration-proof", source, opts)

export const analyzeHydration = async (ruleId: RenderRule, source: string, opts: HydrationOptions): Promise<HydrationReport> => {
  const file = opts.fileName ?? opts.sourceFile?.fileName ?? "component.tsx"
  const prepared = await prepareRender(source, opts)
  const findings: HydrationFinding[] = []
  const suppressedFindings: HydrationFinding[] = []
  const proved: RenderProof[] = []
  const inconclusive: RenderInconclusive[] = []
  const receipts: EngineReceipt[] = []
  const queries: { subject: string; result: Decision["status"]; query: string }[] = []
  const issueKeys = new Set<string>()
  const findingKeys = new Set<string>()
  let proofLevel: ProofLevel = "static-ir-proved"
  let firstRenderComparison: string | undefined

  const addIssue = (site: Site, subject: string, reason: string): void => {
    const key = `${subject}:${site.key}:${reason}`
    if (issueKeys.has(key)) return
    issueKeys.add(key)
    inconclusive.push({ ruleId, file: site.file, line: site.line, subject, reason })
  }
  const addFinding = (finding: HydrationFinding): void => {
    const key = `${finding.subject}:${finding.file}:${finding.line}:${finding.code}:${finding.suppressed}:${finding.message}`
    if (findingKeys.has(key)) return
    findingKeys.add(key)
    ;(finding.suppressed ? suppressedFindings : findings).push(finding)
  }
  const seenQueries = new Map<string, Set<Decision["status"]>>()
  const remember = (subject: string, decision: Decision, complete = true): void => {
    if (decision.query) {
      const result = complete ? decision.status : "unknown"
      const outcomes = seenQueries.get(decision.query) ?? new Set<Decision["status"]>()
      if (outcomes.has(result)) return
      outcomes.add(result)
      seenQueries.set(decision.query, outcomes)
      queries.push({ subject, query: decision.query, result })
    }
    if (!complete) return
    if (decision.status !== "unknown" && decision.receipt) receipts.push(decision.receipt)
    if (decision.status !== "unknown" && decision.level === "smt-proved") proofLevel = "smt-proved"
    else if (decision.status !== "unknown" && decision.level === "bounded-model-checked" && proofLevel === "static-ir-proved") proofLevel = "bounded-model-checked"
  }
  if (!prepared) addIssue({ file, line: 1, key: file }, file, "The TypeScript render program is unavailable.")
  if (prepared?.entries.length === 0 && opts.entryPoints?.length) addIssue({ file, line: 1, key: file }, file, "No requested render entry was resolved.")

  const projectOutput = ruleId === "core/hydration-proof" && !opts.mountExpression && opts.checkSsrDrift !== false
  if (prepared && projectOutput && !opts.signal?.aborted) proved.push(...(await deferredClockClaims(prepared.program, prepared.entries, ruleId, file, prepared.inputDigest)))
  for (const entry of prepared?.entries ?? []) {
    const subject = entrySubject(file, entry.name)
    const decide = renderDecider(ruleId, { ...opts, provenance: `${prepared!.inputDigest} ${subject}` })
    const startIssues = inconclusive.length
    const startFindings = findings.length
    const startQueries = queries.length
    const terms = new Terms()
    const context: RenderContext = {
      program: prepared!.program,
      terms,
      world: "ssr",
      purpose: "hydration",
      pass: "server",
      pureHelpers: new Set(opts.pureHelpers),
      contextValues: new Map(),
      maxPaths: opts.maxPaths ?? 96,
      onPathLimit: (site, reason) => addIssue(site, subject, reason),
    }
    if (!Number.isSafeInteger(context.maxPaths) || context.maxPaths < 1) {
      addIssue(entry.site, subject, "The render path limit must be a positive safe integer.")
      continue
    }
    if (opts.signal?.aborted) {
      addIssue(entry.site, subject, "Verification was cancelled.")
      continue
    }
    if (projectOutput) {
      const image = await serverImageOutput(prepared!.program, entry, ruleId, file, prepared!.inputDigest)
      if (image) {
        proved.push(...image)
        continue
      }
    }
    const initial = opts.serverMountExpression
    const ssr = await executeRender(context, initial ? { ...entry, node: initial, module: initial.getSourceFile(), site: sourceSite(initial) } : entry)
    const csr = await executeRender({ ...context, world: "csr", pass: "client" }, entry)
    if (!ssr.length || !csr.length) {
      addIssue(entry.site, subject, "No complete pair of initial render executions was lowered.")
      continue
    }
    for (const render of [...ssr, ...csr]) {
      for (const edge of nestingEdges(render)) {
        const decided = await decide(edge.conditions, TRUE)
        remember(subject, decided)
        if (decided.status === "unknown") addIssue(edge.site, subject, decided.reason)
        if (decided.status === "sat")
          addFinding({
            code: "hydration-invalid-html-nesting",
            subject,
            severity: "error",
            file: edge.site.file,
            line: edge.site.line,
            level: decided.level,
            message: edge.description,
            suppressed: false,
            counterexample: decided.assignment?.size ? `${edge.trace}; inputs: ${formatAssignment(and(...edge.conditions), decided.assignment)}` : edge.trace,
          })
      }
    }
    const pairCount = ssr.length * csr.length
    if (pairCount > 2048) {
      addIssue(entry.site, subject, "The two initial renders exceed the 2,048-pair comparison limit.")
      continue
    }
    const checked = new Set<string>()
    for (const server of ssr) {
      for (const client of csr) {
        const comparison: Comparison = { differences: [], issues: [] }
        compareMounts(server, client, entry.site, comparison)
        let complete = true
        for (const problem of comparison.issues) {
          if (issueKeys.has(`${subject}:${problem.site.key}:${problem.reason}`)) {
            complete = false
            continue
          }
          const decision = await decide(problem.conditions, TRUE)
          remember(subject, decision)
          if (decision.status !== "unsat" || problem.reason.includes("limit exceeded")) {
            complete = false
            addIssue(problem.site, subject, problem.reason)
            if (opts.flagUnknownExternalCalls !== false && (problem.external || problem.reason.startsWith("Effects of external render call"))) {
              addFinding({
                code: "hydration-external-env-call",
                subject,
                severity: "warning",
                file: problem.site.file,
                line: problem.site.line,
                level: "unverified",
                message: problem.reason,
                suppressed: false,
              })
            }
          }
        }
        if (opts.checkSsrDrift === false) continue
        for (const diff of comparison.differences) {
          const origins = [...new Map(diff.origins.map((origin) => [origin.kind, origin])).values()]
          const causes: (Origin | undefined)[] = origins.length ? origins : [undefined]
          let decidedDrift = false
          for (const cause of causes) {
            const code = CODES[cause?.kind ?? "browser"]
            const key = `${cause?.key ?? diff.site.key}:${code}:${diff.suppressed}:${diff.path}`
            if (checked.has(key)) {
              decidedDrift = true
              continue
            }
            const aligned = matchOtherSources(diff, cause)
            const decision = await decide(
              [...diff.conditions, ...aligned],
              diff.term,
              diff.repeat ? (assignment) => replayDifference(server.value, client.value, entry.site, assignment, diff.suppressed) : undefined
            )
            remember(subject, decision, complete)
            firstRenderComparison ??= decision.query
            if (decision.status === "unknown") {
              addIssue(cause ?? diff.site, subject, decision.reason)
              continue
            }
            if (decision.status !== "sat" || !decision.assignment) continue
            checked.add(key)
            decidedDrift = true
            const where = cause ?? diff.site
            const inputs = formatAssignment(and(...diff.conditions, diff.term), decision.assignment)
            const text =
              diff.details?.server && diff.details?.client
                ? ` SSR ${JSON.stringify(evaluate(diff.details.server, decision.assignment))}, CSR ${JSON.stringify(evaluate(diff.details.client, decision.assignment))}.`
                : ""
            addFinding({
              code,
              subject,
              severity: complete ? "error" : "warning",
              file: where.file,
              line: where.line,
              siteKey: where.key,
              level: complete ? decision.level : "unverified",
              message: `${diff.description} at ${diff.path}${cause ? ` (${cause.label})` : ""}.${complete ? "" : " This difference is conditional on unresolved render behavior."}`,
              suppressed: diff.suppressed,
              counterexample: `SSR/CSR ${diff.description} at ${diff.path}.${text}${inputs ? ` Inputs: ${inputs}.` : ""}`,
            })
          }
          if (!decidedDrift && causes.length > 1) {
            // A mismatch may require independent sources to change together.
            const combined = await decide(
              diff.conditions,
              diff.term,
              diff.repeat ? (assignment) => replayDifference(server.value, client.value, entry.site, assignment, diff.suppressed) : undefined
            )
            remember(subject, combined, complete)
            firstRenderComparison ??= combined.query
            if (combined.status === "unknown") addIssue(diff.site, subject, combined.reason)
            if (combined.status === "sat" && combined.assignment)
              addFinding({
                code: CODES[causes[0]?.kind ?? "browser"],
                subject,
                severity: complete ? "error" : "warning",
                file: diff.site.file,
                line: diff.site.line,
                siteKey: diff.site.key,
                level: complete ? combined.level : "unverified",
                message: `${diff.description} at ${diff.path} with multiple environment changes.${complete ? "" : " This difference is conditional on unresolved render behavior."}`,
                suppressed: diff.suppressed,
                counterexample: formatAssignment(and(...diff.conditions, diff.term), combined.assignment),
              })
          }
        }
      }
    }
    if (startIssues === inconclusive.length && startFindings === findings.length)
      proved.push({
        ruleId,
        subject,
        property:
          opts.checkSsrDrift === false
            ? "Initial rendered tree obeys the modeled HTML nesting policy"
            : "Initial SSR and CSR host trees agree under the modeled HTML transitions and hydration suppression",
        level: queries.slice(startQueries).some((q) => q.result === "unsat") ? "smt-proved" : "static-ir-proved",
        detail: `${ssr.length} server and ${csr.length} client paths with shared typed render inputs (${prepared!.inputDigest}).`,
      })
  }

  if ((!proved.length || inconclusive.length) && !findings.some((f) => f.severity === "error")) proofLevel = "unverified"
  return {
    ok: inconclusive.length === 0 && findings.every((f) => f.severity !== "error"),
    proofLevel,
    findings,
    suppressedFindings,
    proved,
    inconclusive,
    ...((firstRenderComparison ?? queries[0]?.query) ? { smtQuery: firstRenderComparison ?? queries[0]?.query } : {}),
    queries,
    receipts,
    trustBoundary: TRUST_BOUNDARY,
  }
}
