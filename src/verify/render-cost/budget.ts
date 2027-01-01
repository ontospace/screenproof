import { lAdd, lConst, linearConstraint, lScale, lVar, type LinearSpec } from "../../check/layout/constraints"
import { solveLinearSpec, type LinearSolverBackend } from "../linear"
import type { DecisionOptions } from "../hydration/decision"
import type { RenderCostReport } from "./portable"
import { COST_RULE_ID, validCount } from "./policy"

export interface RenderCostBudgetSpec extends Omit<DecisionOptions, "replay" | "provenance" | "runZ3Smt2"> {
  readonly name: string
  readonly virtualized: boolean
  readonly minItemHeight: number
  readonly maxViewportHeight: number
  readonly maxListLength: number
  readonly maxDomNodes: number
  readonly overscan?: number
  readonly headerNodes?: number
  readonly perItemNodes?: number
  readonly solverBackend?: LinearSolverBackend
  readonly bayleafPath?: string
}

export const BUDGET_TRUST = [
  {
    surface: "Virtualized list geometry",
    reason: "The size model assumes a linear viewport over non-overlapping items with the stated minimum height, per-item node count, and bounded overscan.",
    mitigation: "Check CSS geometry and the virtualizer configuration against these declared assumptions.",
  },
] as const

const exactNumber = (value: number): readonly [bigint, bigint] => {
  const view = new DataView(new ArrayBuffer(8))
  view.setFloat64(0, value)
  const bits = view.getBigUint64(0)
  const exponent = Number((bits >> 52n) & 0x7ffn)
  const mantissa = (bits & ((1n << 52n) - 1n)) | (exponent ? 1n << 52n : 0n)
  const scale = (exponent || 1) - 1075
  return scale >= 0 ? [mantissa << BigInt(scale), 1n] : [mantissa, 1n << BigInt(-scale)]
}

const visibleLimit = (height: number, min: number, overscan: number): bigint => {
  if (height === 0) return 2n * BigInt(overscan)
  const [h, hDen] = exactNumber(height)
  const [m, mDen] = exactNumber(min)
  const top = h * mDen
  const bottom = hDen * m
  const roundedUp = (top + bottom - 1n) / bottom
  // The viewport can begin inside one item and end inside another.
  return roundedUp + 1n + 2n * BigInt(overscan)
}

export const verifyRenderCostBudget = async (spec: RenderCostBudgetSpec): Promise<RenderCostReport> => {
  const subject = spec.name
  const base = { name: subject, trustBoundary: BUDGET_TRUST, queries: [] as RenderCostReport["queries"] }
  const incomplete = (reason: string, query?: string): RenderCostReport => ({
    ...base,
    ok: false,
    proofLevel: "unverified",
    findings: [],
    proved: [],
    receipts: [],
    inconclusive: [{ ruleId: COST_RULE_ID, subject, file: subject, line: 1, reason }],
    ...(query ? { linearQuery: query, queries: [{ subject, result: "unknown", query }] } : {}),
  })
  const header = spec.headerNodes ?? 4
  const perItem = spec.perItemNodes ?? 3
  const overscan = spec.overscan ?? 2
  if (![header, perItem, overscan, spec.maxListLength, spec.maxDomNodes].every(validCount)) {
    return incomplete("List length, overscan, and DOM node bounds must be nonnegative safe integers.")
  }
  if (spec.virtualized && (!Number.isFinite(spec.minItemHeight) || spec.minItemHeight <= 0 || !Number.isFinite(spec.maxViewportHeight) || spec.maxViewportHeight < 0)) {
    return incomplete("Virtualized item height must be positive and viewport height nonnegative, with both finite.")
  }
  const cap = spec.virtualized ? visibleLimit(spec.maxViewportHeight, spec.minItemHeight, overscan) : BigInt(spec.maxListLength)
  const count = cap < BigInt(spec.maxListLength) ? Number(cap) : spec.maxListLength
  const linearSpec: LinearSpec = {
    name: "rendered_list",
    logic: "QF_LRA",
    variables: [
      { name: "listLen", min: 0, max: spec.maxListLength },
      { name: "renderedItems", min: 0, max: count },
      { name: "domNodes", min: 0 },
    ],
    constraints: [
      linearConstraint("rendered_from_list", lVar("renderedItems"), spec.virtualized ? "<=" : "=", lVar("listLen")),
      linearConstraint("mounted_nodes", lVar("domNodes"), "=", lAdd(lConst(header), lScale(perItem, lVar("renderedItems")))),
    ],
    property: linearConstraint("dom_budget", lVar("domNodes"), "<=", lConst(spec.maxDomNodes)),
  }
  if (spec.skipSmt && spec.solverBackend !== "bayleaf") return incomplete("The declared list budget requires a linear solver.")
  const solved = await solveLinearSpec(linearSpec, {
    ruleId: COST_RULE_ID,
    backend: spec.solverBackend ?? "auto",
    z3Path: spec.z3Path,
    bayleafPath: spec.bayleafPath,
    timeoutMs: spec.timeoutMs,
    cache: spec.cache,
    signal: spec.signal,
  })
  const upper = BigInt(header) + BigInt(perItem) * BigInt(count)
  if (solved.status !== "proved" && solved.status !== "refuted") return incomplete(solved.reason ?? `Linear solver status ${solved.status}.`, solved.query)
  if (solved.status === "refuted" && upper <= BigInt(spec.maxDomNodes)) {
    return incomplete("The continuous linear model did not produce a violating integral list configuration.", solved.query)
  }
  const property = `At most ${spec.maxDomNodes} DOM nodes for lists of at most ${spec.maxListLength} items under the declared geometry bounds`
  const proofLevel = "smt-proved" as const
  return {
    ...base,
    ok: solved.status === "proved",
    proofLevel,
    linearQuery: solved.query,
    queries: [{ subject, result: solved.status === "proved" ? "unsat" : "sat", query: solved.query }],
    findings:
      solved.status === "refuted"
        ? [
            {
              code: "dom-cardinality-exceeds-budget",
              subject,
              severity: "error",
              file: subject,
              line: 1,
              level: proofLevel,
              message: `List "${subject}" can mount ${upper} nodes with a budget of ${spec.maxDomNodes}.`,
              counterexample: `listLen=${spec.maxListLength}, renderedItems=${count}, domNodes=${upper}`,
            },
          ]
        : [],
    proved:
      solved.status === "proved"
        ? [
            {
              ruleId: COST_RULE_ID,
              subject,
              property,
              level: proofLevel,
              bounds: [{ dimension: "list length", min: 0, max: spec.maxListLength }, ...(spec.virtualized ? [{ dimension: "rendered items", min: 0, max: count }] : [])],
              detail: "Declared list cardinality and virtualizer geometry.",
            },
          ]
        : [],
    inconclusive: [],
    receipts: solved.receipt ? [solved.receipt] : [],
  }
}
