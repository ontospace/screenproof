import { childrenOf } from "./ir-children"
import type { IrExpr } from "./types"

// The right operand of an implication can already be under a positive
// presence test for exactly this immutable sequence and binder. Preserve
// that test in the original clause. Its separate VC, P && Q ==> P,
// would repeat once per short-circuit branch of an element refinement.
const guardedSlot = (guard: IrExpr, slot: Extract<IrExpr, { kind: "index" }>): boolean => {
  if (guard.kind === "binop" && guard.op === "&&") return guardedSlot(guard.left, slot) || guardedSlot(guard.right, slot)
  if (guard.kind !== "isVariant" || guard.ctorName !== "Some" || guard.target.kind !== "index") return false
  const sameVariable = (a: IrExpr, b: IrExpr) => a.kind === "var" && b.kind === "var" && a.name === b.name
  const sequence = guard.target.target
  const sameSequence = sameVariable(sequence, slot.target) || (sequence.kind === "result" && slot.target.kind === "result")
  return sameSequence && sameVariable(guard.target.index, slot.index)
}

/** A quantified dereference needs a presence proof even when the array is a
 * local accumulator. Emit that proof before the property that uses it, under
 * the same domain and short-circuit guards. The verifier checks each new
 * invariant at entry and at every back edge, and checks each postcondition
 * on every return. No density assumption is added to the input domain. */
export const withSlotObligations = (clauses: readonly IrExpr[]): IrExpr[] =>
  clauses.flatMap((clause) => {
    if (clause.kind !== "quant" || clause.quantifier !== "forall" || clause.body.kind !== "binop" || clause.body.op !== "==>") return [clause]
    const checks: IrExpr[] = []
    const seen = new Set<string>()
    const inspect = (expr: IrExpr, guard: IrExpr) => {
      if (expr.kind === "field" && expr.unwrapOption && expr.target.kind === "index") {
        const slot = expr.target
        if (guardedSlot(guard, slot)) return
        const key = JSON.stringify([slot, guard])
        if (!seen.has(key)) {
          seen.add(key)
          checks.push({ ...clause, body: { kind: "binop", op: "==>", left: guard, right: { kind: "isVariant", target: slot, ctorName: "Some" } } })
        }
        return
      }
      if (["let", "quant", "seqInit", "mapInit", "old"].includes(expr.kind)) return
      if (expr.kind === "binop" && ["&&", "||", "==>"].includes(expr.op)) {
        inspect(expr.left, guard)
        const path: IrExpr = expr.op === "||" ? { kind: "unop", op: "!", expr: expr.left } : expr.left
        inspect(expr.right, { kind: "binop", op: "&&", left: guard, right: path })
        return
      }
      if (expr.kind === "ternary") {
        inspect(expr.cond, guard)
        inspect(expr.thenExpr, { kind: "binop", op: "&&", left: guard, right: expr.cond })
        inspect(expr.elseExpr, { kind: "binop", op: "&&", left: guard, right: { kind: "unop", op: "!", expr: expr.cond } })
        return
      }
      for (const child of childrenOf(expr)) inspect(child, guard)
    }
    inspect(clause.body.right, clause.body.left)
    return [...checks, clause]
  })
