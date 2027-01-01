import type { RuleDiagnostic } from "../../kernel/types"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../../receipt"
import { emitLayoutAssumptionsSmt2, emitLayoutDafny, emitLayoutSmt2, linearConstraint, lowerLinearSpec, validateLinearSpec } from "./constraints"
import type { LinearConstraint, LinearExpr, LinearObligation, LinearOp, LinearSpec, LinearVar } from "./constraints"
import { checkExactLayout, formatLinearWitness, type LinearWitness } from "./linear-proof"

export type LayoutProofStatus = "proved" | "refuted" | "inconclusive" | "not-applicable"

export interface LayoutCheckResult {
  readonly ok: boolean
  readonly status: LayoutProofStatus
  readonly spec: LinearSpec
  readonly smt2: string
  readonly assumptionsSmt2: string
  readonly dafny: string
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly receipt?: EngineReceipt
  readonly checkedCount: number
  readonly obligationCount: number
  readonly assumptionWitness?: LinearWitness
  readonly witnesses: readonly { readonly id: string; readonly assignment: LinearWitness }[]
}

type Failure = Pick<RuleDiagnostic, "ruleId" | "location" | "message" | "counterexample"> & {
  readonly uncertain?: boolean
}

export interface LayoutGoal {
  readonly obligation: LinearObligation
  readonly failure: Failure
}

export const atomGoal = (id: string, lhs: LinearExpr, op: LinearOp, rhs: LinearExpr, failure: Failure): LayoutGoal => ({
  obligation: { kind: "atom", constraint: linearConstraint(id, lhs, op, rhs) },
  failure,
})

export const orGoal = (id: string, clauses: readonly LinearConstraint[], failure: Failure): LayoutGoal => ({
  obligation: { kind: "or", id, clauses },
  failure,
})

export const modelIssue = (ruleId: string, location: string, message: string): RuleDiagnostic => ({ ruleId, severity: "inconclusive", proofLevel: "unverified", location, message })

const statusOf = (diagnostics: readonly RuleDiagnostic[], count: number): LayoutProofStatus => {
  if (diagnostics.some((diagnostic) => diagnostic.severity === "error")) return "refuted"
  if (diagnostics.some((diagnostic) => diagnostic.severity === "inconclusive")) return "inconclusive"
  return count > 0 ? "proved" : "not-applicable"
}

/** Decide the emitted obligations and bind the receipt to the complete model, property, and domain. */
export const finishLayoutProof = (input: {
  readonly ruleId: string
  readonly name: string
  readonly variables?: readonly LinearVar[]
  readonly constraints?: readonly LinearConstraint[]
  readonly goals: readonly LayoutGoal[]
  readonly diagnostics?: readonly RuleDiagnostic[]
  readonly details?: unknown
}): LayoutCheckResult => {
  const atoms = input.goals.flatMap((goal) => (goal.obligation.kind === "atom" ? [{ ...goal, constraint: goal.obligation.constraint }] : []))
  const disjunctions = input.goals.filter((goal) => goal.obligation.kind === "or")
  const spec: LinearSpec = {
    name: input.name,
    logic: "QF_LRA",
    variables: input.variables ?? [],
    constraints: input.constraints ?? [],
    properties: atoms.map((goal) => goal.constraint),
    obligations: disjunctions.map((goal) => goal.obligation),
  }
  const malformed = validateLinearSpec(spec)
  const diagnostics: RuleDiagnostic[] = [...(input.diagnostics ?? []), ...malformed]
  const obligationCount = input.goals.length
  if (malformed.length > 0) {
    return { ok: false, status: statusOf(diagnostics, 0), spec, smt2: "", assumptionsSmt2: "", dafny: "", diagnostics, checkedCount: 0, obligationCount, witnesses: [] }
  }
  const smt2 = emitLayoutSmt2(spec)
  const assumptionsSmt2 = emitLayoutAssumptionsSmt2(spec)
  const dafny = emitLayoutDafny(spec)
  const result = checkExactLayout(lowerLinearSpec(spec))
  const witnesses: { id: string; assignment: LinearWitness }[] = []
  const reported = new Set<string>()
  const orderedGoals = [...atoms, ...disjunctions]
  if (result.assumptions.status === "infeasible") {
    diagnostics.push(modelIssue(input.ruleId, input.name, "No feasible assignment satisfies the layout assumptions."))
  } else if (result.assumptions.status === "inconclusive") {
    diagnostics.push(modelIssue(input.ruleId, input.name, result.assumptions.reason))
  }
  let checkedCount = 0
  for (const [index, evaluated] of result.checks.entries()) {
    const failure = orderedGoals[index]!.failure
    if (evaluated.status === "inconclusive") {
      diagnostics.push(modelIssue(failure.ruleId, failure.location, evaluated.reason))
      continue
    }
    checkedCount += 1
    if (evaluated.status === "proved") continue
    witnesses.push({ id: evaluated.id, assignment: evaluated.witness })
    const assignment = formatLinearWitness(evaluated.witness)
    const counterexample = failure.counterexample ? `${assignment}; ${failure.counterexample}` : assignment
    const { uncertain, ...finding } = failure
    const key = JSON.stringify([finding.ruleId, finding.location, finding.message, counterexample])
    if (reported.has(key)) continue
    reported.add(key)
    diagnostics.push({
      ...finding,
      severity: uncertain ? "inconclusive" : "error",
      proofLevel: uncertain ? "unverified" : "interval-proved",
      counterexample,
    })
  }
  const status = statusOf(diagnostics, checkedCount)
  const receipt =
    status === "proved" && checkedCount === obligationCount
      ? mintEngineReceipt({
          ruleId: input.ruleId,
          engine: "interval",
          status: "proved",
          assertionCount: checkedCount,
          queryDigest: computeDigest(JSON.stringify(["exact-affine-projection-v1", spec, assumptionsSmt2, smt2, input.details])),
        })
      : undefined
  return {
    ok: status === "proved" || status === "not-applicable",
    status,
    spec,
    smt2,
    assumptionsSmt2,
    dafny,
    diagnostics,
    checkedCount,
    obligationCount,
    witnesses,
    ...(result.assumptions.status === "feasible" ? { assumptionWitness: result.assumptions.witness } : {}),
    ...(receipt === undefined ? {} : { receipt }),
  }
}

export const nonnegative = (value: number): boolean => Number.isFinite(value) && value >= 0

/** Resolve a declared parent graph and report input ambiguity before any reachability rule uses it. */
export const checkHierarchy = <T extends { readonly id: string }>(
  nodes: readonly T[],
  parentId: (item: T) => string | undefined,
  ruleId: string
): { readonly byId: ReadonlyMap<string, T>; readonly diagnostics: RuleDiagnostic[] } => {
  const diagnostics: RuleDiagnostic[] = []
  const byId = new Map<string, T>()
  for (const node of nodes) {
    if (typeof node.id !== "string" || node.id.length === 0 || byId.has(node.id)) {
      diagnostics.push(modelIssue(ruleId, node.id, `Invalid or duplicate identifier '${node.id}'.`))
    }
    byId.set(node.id, node)
  }
  const visited = new Set<string>()
  for (const node of nodes) {
    const path = new Set<string>()
    let current: T | undefined = node
    while (current !== undefined && !visited.has(current.id)) {
      if (path.has(current.id)) {
        diagnostics.push(modelIssue(ruleId, node.id, `Parent references form a cycle through '${current.id}'.`))
        break
      }
      path.add(current.id)
      const parent = parentId(current)
      if (parent === undefined) break
      current = byId.get(parent)
      if (current === undefined) diagnostics.push(modelIssue(ruleId, node.id, `Unknown parent '${parent}'.`))
    }
    for (const id of path) visited.add(id)
  }
  return { byId, diagnostics }
}
