import {
  emitLayoutSmt2,
  evaluateExactAffine,
  lConst,
  lVar,
  linearConstraint,
  lowerLinearSpec,
  normalizeExactExpr,
  type LinearConstraint,
  type LinearExpr,
  type LinearObligation,
  type LinearSpec,
} from "../../../check/layout/constraints"
import { checkExactLayout, checkLinearAssumptions, replayLinearWitness, type LinearWitness } from "../../../check/layout/linear-proof"
import { formatRat, parseRat } from "../../../check/layout/rational"
import type { Rect } from "../reflow/box-model"
import { plus, type Dimension } from "../reflow/geometry"
import type { TraceResult } from "./trace"

export interface Worlds {
  readonly spec: LinearSpec
  readonly first: (expression: Dimension) => Dimension
  readonly second: (expression: Dimension) => Dimension
}

const rename = (expression: Dimension, prefix: string, shared: ReadonlyMap<string, string>): Dimension => {
  switch (expression.kind) {
    case "const":
      return expression
    case "var":
      return lVar(shared.get(expression.name) ?? `${prefix}_${expression.name}`)
    case "scale":
      return { ...expression, expr: rename(expression.expr, prefix, shared) }
    case "add":
    case "sub":
    case "mul":
      return { ...expression, left: rename(expression.left, prefix, shared), right: rename(expression.right, prefix, shared) }
  }
}

/** Relational proof over the same viewport and input metrics. Derived sizes
 * and CSS paths are independent in the two worlds. A replaced font has
 * independent metrics too. */
export const combineWorlds = (before: TraceResult<unknown>, after: TraceResult<unknown>, replacedFonts: ReadonlySet<string> = new Set()): Worlds => {
  const left = new Map([
    ["vw", "vw"],
    ["vh", "vh"],
  ])
  const right = new Map(left)
  let index = 0
  for (const [key, first] of before.trace.styles.metricReferences) {
    const second = after.trace.styles.metricReferences.get(key)
    if (first.kind !== "var" || second?.kind !== "var" || [...replacedFonts].some((font) => key.startsWith(`${font}:`))) continue
    const id = `shared_font_${index++}`
    left.set(first.name, id)
    right.set(second.name, id)
  }
  for (const { name } of before.spec.variables)
    if (name.startsWith("media_") && after.spec.variables.some((v) => v.name === name)) {
      left.set(name, `shared_${name}`)
      right.set(name, `shared_${name}`)
    }
  const variables = new Map<string, LinearSpec["variables"][number]>()
  const constraints: LinearConstraint[] = []
  for (const [result, prefix, shared] of [
    [before, "first", left],
    [after, "second", right],
  ] as const) {
    for (const variable of result.spec.variables) {
      const name = shared.get(variable.name) ?? `${prefix}_${variable.name}`
      if (!variables.has(name)) variables.set(name, { ...variable, name })
      else {
        if (variable.min !== undefined) constraints.push(linearConstraint(`${prefix}_${name}_min`, lVar(name), ">=", { kind: "const", value: variable.min }))
        if (variable.max !== undefined) constraints.push(linearConstraint(`${prefix}_${name}_max`, lVar(name), "<=", { kind: "const", value: variable.max }))
      }
    }
    for (const [i, constraint] of result.spec.constraints.entries()) {
      constraints.push({ ...constraint, id: `${prefix}_${i}_${constraint.id}`, lhs: rename(constraint.lhs, prefix, shared), rhs: rename(constraint.rhs, prefix, shared) })
    }
  }
  return {
    spec: { name: "paired_document_layout", logic: "QF_LRA", variables: [...variables.values()], constraints },
    first: (expression) => rename(expression, "first", left),
    second: (expression) => rename(expression, "second", right),
  }
}

export const mappedRect = (r: Rect, map: (expr: Dimension) => Dimension): Rect => ({ x: map(r.x), y: map(r.y), width: map(r.width), height: map(r.height) })
export const edgeX = (rect: Rect): LinearExpr => plus(rect.x, rect.width)
export const edgeY = (rect: Rect): LinearExpr => plus(rect.y, rect.height)

export const exactPoint = (expression: Dimension, witness: LinearWitness): string => {
  const values = new Map(Object.entries(witness).map(([key, value]) => [key, parseRat(value)!]))
  return formatRat(evaluateExactAffine(normalizeExactExpr(expression), values))
}

export const exactRect = (rect: Rect, witness: LinearWitness): Readonly<Record<keyof Rect, string>> => ({
  x: exactPoint(rect.x, witness),
  y: exactPoint(rect.y, witness),
  width: exactPoint(rect.width, witness),
  height: exactPoint(rect.height, witness),
})

const commonViewport = (spec: LinearSpec): LinearSpec => ({
  ...spec,
  constraints: [...spec.constraints, linearConstraint("replay_screen_width", lVar("vw"), "=", lConst(640)), linearConstraint("replay_screen_height", lVar("vh"), "=", lConst(480))],
})

export type ConditionalDecision =
  | { readonly status: "proved" | "unreachable" }
  | { readonly status: "inconclusive"; readonly reason: string }
  | { readonly status: "refuted"; readonly witness: LinearWitness; readonly constraints: string }

export const decideGeometry = (spec: LinearSpec, obligations: readonly LinearObligation[]): ConditionalDecision => {
  const checked = { ...spec, obligations }
  try {
    const result = checkExactLayout(lowerLinearSpec(checked))
    if (result.assumptions.status === "infeasible") return { status: "unreachable" }
    if (result.assumptions.status === "inconclusive") return result.assumptions
    for (const check of result.checks)
      if (check.status === "refuted") {
        const exact = lowerLinearSpec(commonViewport(checked))
        const preferred = checkExactLayout({ ...exact, obligations: exact.obligations.filter(({ id }) => id === check.id) }).checks[0]
        const witness = preferred?.status === "refuted" ? preferred.witness : check.witness
        const replay = replayLinearWitness(checked, witness)
        if (!replay.feasible || !replay.violated.includes(check.id)) return { status: "inconclusive", reason: "The counterexample could not replay against the original geometry." }
        return { status: "refuted", witness, constraints: `; Refuted obligation ${check.id}\n${emitLayoutSmt2(checked)}` }
      }
    const uncertain = result.checks.find((check) => check.status === "inconclusive")
    return uncertain ?? { status: "proved" }
  } catch (error: unknown) {
    return { status: "inconclusive", reason: error instanceof Error ? error.message : String(error) }
  }
}

export const reachable = (spec: LinearSpec, preferCommonViewport = false) => {
  if (preferCommonViewport) {
    const concrete = checkLinearAssumptions(commonViewport(spec))
    if (concrete.status === "feasible") return concrete
  }
  return checkLinearAssumptions(spec)
}
