import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../../../receipt"
import type { Value } from "../../react/model"
import { concrete, valueKey } from "../../react/values"

export type Cone = { readonly op: "<=" | ">="; readonly bound: number }
type Interval = readonly [number, number]

const unbounded = (x: Interval) => !Number.isFinite(x[0]) || !Number.isFinite(x[1])
const containsZero = (x: Interval) => x[0] <= 0 && x[1] >= 0

// IEEE binary64 rounding is monotone. The extrema of each supported operation
// occur at corners, so compute the endpoints with the same rounding as JS.
// Bounds here are inclusive and make no distinction between the two zeros.
// An unordered result (including 0 * Infinity in the interior) must fall
// through to the solver. Never join NaN into an ordered interval.
const image = (v: Value, cell: Value, domain: Interval): Interval | undefined => {
  const term = concrete(v)
  if (term === cell) return domain
  if (term.kind === "literal" && typeof term.value === "number" && !Number.isNaN(term.value)) return [term.value, term.value]
  if (term.kind !== "calc") return
  const [left, right] = term.args
  if (!left) return
  const x = image(left, cell, domain)
  if (!x) return
  if (!right) {
    if (term.op === "+") return x
    if (term.op === "-") return [-x[1], -x[0]]
    if (term.op === "abs") {
      const [lo, hi] = [Math.abs(x[0]), Math.abs(x[1])]
      return [containsZero(x) ? 0 : Math.min(lo, hi), Math.max(lo, hi)]
    }
    return
  }
  const y = image(right, cell, domain)
  if (!y) return
  if (term.op !== "+" && term.op !== "-" && term.op !== "*") return
  if (term.op === "*" && ((unbounded(x) && containsZero(y)) || (unbounded(y) && containsZero(x)))) return
  const corners = x.flatMap((a) => y.map((b) => (term.op === "+" ? a + b : term.op === "-" ? a - b : a * b)))
  if (corners.some(Number.isNaN)) return
  return [Math.min(...corners), Math.max(...corners)]
}

/** Discharge an inductive step even without its path assumptions when the
 * entire image of the half-line lies on the required side of the bound. */
export const closedImage = (ruleId: string, cone: Cone, cell: Value, next: Value): EngineReceipt | undefined => {
  const { op, bound } = cone
  const domain: Interval = op === ">=" ? [bound, Infinity] : [-Infinity, bound]
  const result = image(next, cell, domain)
  if (!result || !(result[0] >= domain[0] && result[1] <= domain[1])) return
  return mintEngineReceipt({
    ruleId,
    engine: "interval",
    status: "proved",
    assertionCount: 1,
    queryDigest: computeDigest(JSON.stringify(["binary64-closure", valueKey(cell), valueKey(next), domain.map(String), result.map(String)])),
  })
}
