import type { SourceBatch } from "../../../standard/define"
import type { RuleCatalogEntry } from "../../../standard/metadata"
import { decide, type Decision } from "./decision"
import { JSON_RULE, LIFECYCLE, Model, NAN, REGEXP, SORT, TEXT, type Result, type Rule, type Site } from "./model"
import { all, and, any, constant, isNaN, not, or } from "./numeric"
import { exploreSources } from "./source"

const boundary =
  "Local source entry points and resolved built-ins. Function parameter types describe the entry domain. Evidence records the executed path, library semantics, and search bounds."
const definition = (id: Rule, title: string, summary: string, remediation: string, needs: readonly string[] = ["ast", "bayleaf"]): RuleCatalogEntry => ({
  id,
  pack: "web",
  preset: "strict",
  category: "correctness",
  title,
  defaultSeverity: id === JSON_RULE || id === SORT ? "error" : "warn",
  proofLevel: "smt-proved",
  trustBoundary: boundary,
  needs,
  summary,
  remediation,
})

export const jsRules: readonly RuleCatalogEntry[] = [
  definition(
    SORT,
    "JavaScript comparator order",
    "Checks reflexive equality, opposite signs, strict transitivity, and equivalence transitivity in numeric sort comparators.",
    "Use a comparator that orders every admitted pair consistently, including exceptional Number values.",
    ["ast", "bayleaf", "smt"]
  ),
  definition(
    NAN,
    "NaN guards and integer precision",
    "Follows binary64 values through branches to detect admitted NaN and lossy integer conversions.",
    "Reject NaN explicitly before the guarded use and keep large integers exact until their range is checked.",
    ["ast", "bayleaf", "smt"]
  ),
  definition(
    REGEXP,
    "Stateful RegExp cursor",
    "Checks whether the cursor left by a previous global or sticky match changes the result of a later test or exec.",
    "Reset lastIndex, use a fresh instance, or remove the stateful flag for independent matches."
  ),
  definition(
    TEXT,
    "Regular-pattern cost and UTF-16 boundaries",
    "Explores ambiguous repeated pattern transitions and checks whether string slicing can split surrogate pairs.",
    "Use an unambiguous regular pattern and slice at code-point boundaries.",
    ["ast", "bayleaf", "model-checker"]
  ),
  definition(
    JSON_RULE,
    "JSON serialization loss or exception",
    "Follows object identity and serialization hooks to find values JSON.stringify cannot preserve.",
    "Normalize non-JSON values explicitly and remove cycles before serializing."
  ),
  definition(
    LIFECYCLE,
    "Date portability and object lifetime",
    "Checks the standard date grammar, WeakRef collection across turns, and using resource completion.",
    "Pass a standard date string, guard weak targets, and match the disposal method to the resource lifetime."
  ),
]

const location = (site: Site): string => `${site.file}:${site.line}:${site.column}`
const siteKey = (rule: Rule, site: Site): string => JSON.stringify([rule, site.file, site.offset])
const subjectKey = (row: Result): string => JSON.stringify([siteKey(row.rule, row.site), row.subject])
const json = (value: unknown): string => JSON.stringify(value, (_, v: unknown) => (typeof v === "bigint" ? String(v) : v))
const detailLength = (decision: Decision): number =>
  decision.status === "holds" || decision.status === "violated" ? json(decision.evidence.witness ?? decision.evidence).length : Infinity

const orderedEvidence = (rows: readonly Result[]): Result[] =>
  [...rows].sort((a, b) => {
    const complexity = (row: Result): number => row.reach.smt.length + (row.kind === "ground" ? row.proposition.length : row.kind === "symbolic" ? row.condition.smt.length : 0)
    return complexity(a) - complexity(b)
  })

const refineGuardCandidates = (model: Model, candidates: readonly Result[]): readonly Result[] =>
  candidates.map((row) => {
    if (row.rule !== NAN || row.kind !== "symbolic" || row.guardMeta === undefined) return row
    const { branches, valueTerm } = row.guardMeta
    if (branches.length === 0) return row
    const violations = branches.map((b) => {
      const opposite = b.side === "then" ? "else" : "then"
      const siblings = candidates.filter((other) => other !== row && other.guardMeta?.pathAtoms.some((a) => a.branchId === b.branchId && a.side === opposite) === true)
      const siblingAvoids =
        siblings.length === 0 || model.opaqueBranches.has(`${b.branchId}:${opposite}`)
          ? constant<boolean>(true)
          : (() => {
              const projected = siblings.map((sib) => ({
                resPath: all(sib.guardMeta!.pathAtoms.filter((a) => a.branchId !== b.branchId).map((a) => a.term)),
                value: sib.guardMeta!.valueTerm,
              }))
              const covered = any(projected.map((p) => p.resPath))
              const avoided = any(projected.map((p) => and(p.resPath, not(isNaN(p.value)))))
              return or(not(covered), avoided)
            })()
      return and(and(any(b.sources.map(isNaN)), isNaN(valueTerm)), siblingAvoids)
    })
    const condition = not(any(violations))
    return {
      ...row,
      condition,
      replay: async (w) => (Number.isNaN(valueTerm.eval(w)) && violations.some((v) => v.eval(w)) ? { value: "NaN", path: row.reach.smt } : undefined),
    }
  })

export const runJs = async (ctx: SourceBatch): Promise<void> => {
  const enabled = new Set(jsRules.filter((entry) => ctx.opts.enabledRuleIds.has(entry.id)).map((entry) => entry.id as Rule))
  if (enabled.size === 0) return
  const model = await Model.create(ctx, enabled)
  await exploreSources(model)
  const bySubject = new Map<string, Result[]>()
  for (const row of model.rows) {
    const key = subjectKey(row)
    const list = bySubject.get(key) ?? []
    list.push(row)
    bySubject.set(key, list)
  }
  const pendingClaims: { readonly row: Result; readonly decisions: readonly Extract<Decision, { status: "holds" | "violated" }>[] }[] = []
  for (const rawCandidates of bySubject.values()) {
    const candidates = refineGuardCandidates(model, rawCandidates)
    const row = candidates[0]!
    const seen = new Set<string>()
    const holds: Extract<Decision, { status: "holds" | "violated" }>[] = []
    let violation: Extract<Decision, { status: "holds" | "violated" }> | undefined
    for (const candidate of orderedEvidence(candidates)) {
      const constraint = candidate.kind === "ground" ? candidate.proposition : candidate.kind === "symbolic" ? candidate.condition.smt : json(candidate.evidence)
      const digest = json([candidate.kind, constraint, candidate.reach.smt, candidate.approximation])
      if (seen.has(digest)) continue
      seen.add(digest)
      let decision: Decision
      if (ctx.opts.signal?.aborted) {
        model.issue(candidate.rule, candidate.site, "JavaScript runtime verification was cancelled.")
        continue
      }
      try {
        decision = await decide(ctx, candidate)
      } catch (err) {
        decision = { status: "inconclusive", reason: err instanceof Error ? err.message : "JavaScript engine execution failed." }
      }
      if (decision.status === "inconclusive") model.issue(candidate.rule, candidate.site, decision.reason)
      else if (decision.status === "holds" && candidate.approximation !== "sample") holds.push(decision)
      else if (decision.status === "violated") {
        if (candidate.approximation === "overapproximation")
          model.issue(candidate.rule, candidate.site, "A counterexample in the abstract match-result domain has no concrete input replay.")
        else if (violation === undefined || detailLength(decision) < detailLength(violation)) violation = decision
      }
    }
    if (violation !== undefined) {
      const metadata = jsRules.find((def) => def.id === row.rule)!
      ctx.coveredRuleIds.add(row.rule)
      ctx.findings.push({
        code: row.rule,
        location: location(row.site),
        column: row.site.column,
        level: violation.level,
        message: row.violation,
        severity: metadata.defaultSeverity === "warn" ? "warning" : "error",
        remediation: metadata.remediation,
        receipt: violation.receipt,
        counterexample: json(violation.evidence),
        meta: violation.evidence,
      })
    } else if (holds.length > 0) pendingClaims.push({ row, decisions: holds })
    else if (candidates.some((candidate) => candidate.approximation === "sample"))
      model.issue(row.rule, row.site, "The string inputs at this site include replays from a bounded subset of the domain.")
  }
  const blocked = new Set(model.issues.map((issue) => siteKey(issue.rule, issue.site)))
  for (const { row, decisions } of pendingClaims) {
    if (blocked.has(siteKey(row.rule, row.site))) continue
    const first = decisions[0]!
    ctx.coveredRuleIds.add(row.rule)
    ctx.proved.push({
      ruleId: row.rule,
      file: row.site.file,
      line: row.site.line,
      subject: `${location(row.site)} ${row.subject}`,
      property: row.property,
      level: first.level,
      detail: json({
        ...first.evidence,
        ...(decisions.length > 1 ? { alternatives: decisions.map((outcome) => ({ evidence: outcome.evidence, receipt: outcome.receipt })) } : {}),
      }),
      receipt: first.receipt,
    })
  }
  const reported = new Set<string>()
  for (const item of model.issues) {
    const key = json([siteKey(item.rule, item.site), item.reason])
    if (reported.has(key)) continue
    reported.add(key)
    ctx.findings.push({ code: item.rule, location: location(item.site), column: item.site.column, severity: "inconclusive", level: "unverified", message: item.reason })
  }
  if (model.rows.length > 0 || model.issues.length > 0)
    ctx.trustBoundary.push({
      surface: "ECMAScript expressions, heap identity, and local job order",
      reason: boundary,
      mitigation: "Provide the local call paths, supported input types, and native runtime profiles for behavior outside this model.",
    })
}
