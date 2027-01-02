import type { IrExpr, IrFunction } from "./types"

// The source translator appends the written clauses after result refinements.
// Subsequent passes can prepend or interleave checks. Keep the position of
// each clause, including two distinct occurrences with the same expression.
export const insertPostconditionChecks = (fn: IrFunction, clauses: readonly IrExpr[], expand: (claim: IrExpr) => readonly IrExpr[], prefix: readonly IrExpr[] = []) => {
  const ensures = [...prefix]
  const positions = clauses.map((e) => {
    const checked = expand(e)
    ensures.push(...checked)
    return checked.at(-1) === e ? ensures.length - 1 : -1
  })
  const count = fn.ensuresText?.length ?? 0
  const indexes = fn.sourcePostconditions?.map((i) => positions[i] ?? -1) ?? positions.slice(-count)
  return count ? { ensures, sourcePostconditions: indexes } : { ensures }
}
