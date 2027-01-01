import {
  emitLayoutSmt2,
  evaluateExactAffine,
  lConst,
  linearConstraint,
  lVar,
  lowerLinearSpec,
  normalizeExactExpr,
  type LinearConstraint,
  type LinearSpec,
} from "../../../check/layout/constraints"
import { checkExactLayout, replayLinearWitness, type LinearWitness } from "../../../check/layout/linear-proof"
import { divRat, formatRat, parseRat, type Rational } from "../../../check/layout/rational"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../../../receipt"
import type { Geometry } from "./geometry"
import type { ClipGoal, DocumentObligations, LayoutSite, ReflowRule } from "./obligations"

type Refutation = {
  readonly kind: "refutation"
  readonly goal: ClipGoal
  readonly spec: LinearSpec
  readonly assignment: LinearWitness
  readonly constraints: string
  readonly inlineAdvances: readonly { readonly original: string; readonly expanded: string; readonly multiplier: string }[]
}
type Issue = { readonly kind: "issue"; readonly goal?: ClipGoal; readonly reason: string }

export type LayoutDecision = Refutation | Issue

interface Decisions {
  readonly findings: readonly LayoutDecision[]
  readonly verified: readonly { readonly site: LayoutSite; readonly receipt: EngineReceipt }[]
}

const inverses = { "<": ">=", "<=": ">", ">": "<=", ">=": "<" } as const
const asIntegers = (value: Rational): { readonly numerator: number; readonly denominator: number } | undefined => {
  const numerator = Number(value[0])
  const denominator = Number(value[1])
  return Number.isSafeInteger(numerator) && Number.isSafeInteger(denominator) ? { numerator, denominator } : undefined
}

const exactWitness = (witness: LinearWitness): ReadonlyMap<string, Rational> | undefined => {
  const assignment = new Map<string, Rational>()
  for (const [key, value] of Object.entries(witness)) {
    const number = parseRat(value)
    if (number === undefined) return undefined
    assignment.set(key, number)
  }
  return assignment
}

const robustRefutation = (geometry: Geometry, goal: ClipGoal, witness: LinearWitness): boolean => {
  const ambient = geometry.ambientSpec
  const assignment = exactWitness(witness)
  if (assignment === undefined) return false
  const fixed: LinearConstraint[] = []
  for (const axis of ["vw", "vh"] as const) {
    const ratio = assignment.get(axis)
    const numbers = ratio === undefined ? undefined : asIntegers(ratio)
    if (numbers === undefined) return false
    const { numerator, denominator } = numbers
    fixed.push(linearConstraint(`replay_${axis}`, { kind: "scale", factor: denominator, expr: lVar(axis) }, "=", lConst(numerator)))
  }
  for (const { base, expanded, id } of geometry.expansions) {
    const before = evaluateExactAffine(normalizeExactExpr(base), assignment)
    const after = evaluateExactAffine(normalizeExactExpr(expanded), assignment)
    if (before[0] === 0n) continue
    const numbers = asIntegers(divRat(after, before))
    if (numbers === undefined) return false
    const { numerator, denominator } = numbers
    fixed.push(linearConstraint(`replay_${id}`, { kind: "scale", factor: denominator, expr: expanded }, "=", { kind: "scale", factor: numerator, expr: base }))
  }
  const { atom } = goal
  if (atom.op === "=") return false
  const opposite: LinearConstraint = { ...atom, id: "unavoidable_violation", op: inverses[atom.op] }
  const result = checkExactLayout(
    lowerLinearSpec({
      ...ambient,
      constraints: [...ambient.constraints, ...fixed],
      properties: [...geometry.branchConstraints, opposite],
    })
  )
  return result.assumptions.status === "feasible" && result.checks.length > 0 && result.checks.every((check) => check.status === "proved")
}

export const decideLayout = (obligations: DocumentObligations, geometry: Geometry, code: ReflowRule, context: readonly unknown[]): Decisions => {
  const { goals } = obligations
  if (goals.length === 0) return { findings: [], verified: [] }
  const spec = { ...geometry.spec, properties: goals.map(({ atom }) => atom) }
  let result: ReturnType<typeof checkExactLayout>
  try {
    result = checkExactLayout(lowerLinearSpec(spec))
  } catch (error: unknown) {
    return { findings: [{ kind: "issue", reason: error instanceof Error ? error.message : "Cannot lower the affine layout case." }], verified: [] }
  }
  if (result.assumptions.status !== "feasible") {
    return {
      findings: [{ kind: "issue", reason: result.assumptions.status === "inconclusive" ? result.assumptions.reason : "A selected layout trace has inconsistent assumptions." }],
      verified: [],
    }
  }
  const findings: LayoutDecision[] = []
  const passed = new Map<LayoutSite, LinearConstraint[]>()
  for (const [index, verdict] of result.checks.entries()) {
    const goal = goals[index]!
    if (verdict.status === "proved") {
      const assertions = passed.get(goal.site) ?? []
      assertions.push(goal.atom)
      passed.set(goal.site, assertions)
      continue
    }
    if (verdict.status === "inconclusive") {
      findings.push({ kind: "issue", goal, reason: verdict.reason })
      continue
    }
    const disputed = { ...geometry.spec, properties: [goal.atom] }
    const replay = replayLinearWitness(disputed, verdict.witness)
    if (!replay.feasible || !replay.violated.includes(goal.atom.id)) {
      findings.push({ kind: "issue", goal, reason: "The candidate divergence could not replay in the exact CSS geometry." })
      continue
    }
    if (!robustRefutation(geometry, goal, verdict.witness)) {
      findings.push({ kind: "issue", goal, reason: "The witness depends on unmeasured text or font metrics. Supply the rendered metrics or an explicit text-cell contract." })
      continue
    }
    const assignment = exactWitness(verdict.witness)!
    const inlineAdvances = geometry.expansions.flatMap(({ base, expanded }) => {
      const original = evaluateExactAffine(normalizeExactExpr(base), assignment)
      if (original[0] === 0n) return []
      const next = evaluateExactAffine(normalizeExactExpr(expanded), assignment)
      return [{ original: formatRat(original), expanded: formatRat(next), multiplier: formatRat(divRat(next, original)) }]
    })
    findings.push({ kind: "refutation", goal, spec: disputed, assignment: verdict.witness, constraints: emitLayoutSmt2(disputed), inlineAdvances })
  }
  const unresolved = new Set(findings.map((finding) => finding.goal?.site))
  const verified = [...passed].flatMap(([site, properties]) =>
    unresolved.has(site)
      ? []
      : [
          {
            site,
            receipt: mintEngineReceipt({
              ruleId: code,
              engine: "interval",
              status: "proved",
              assertionCount: properties.length,
              queryDigest: computeDigest(JSON.stringify(["css-affine-layout-v1", context, { ...geometry.spec, properties }])),
            }),
          },
        ]
  )
  return { findings, verified }
}
