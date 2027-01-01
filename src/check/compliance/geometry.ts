import { lAdd, lConst, lScale, lSub, type LinearExpr } from "../layout/constraints"
import { atomGoal, finishLayoutProof, modelIssue, type LayoutGoal } from "../layout/proof-result"
import type { DarkPatternSpec, DripPricingSpec, ProminenceMetrics } from "./dark-patterns"

const dimensions = (m: ProminenceMetrics) => [lScale(m.width, lConst(m.height)), lConst(m.fontSizePx), lConst(m.contrastRatio)]
const invalid = (m: ProminenceMetrics) => [m.width, m.height, m.fontSizePx, m.contrastRatio].some((n) => !Number.isFinite(n) || n <= 0)

/** Products here are of ground measurements. Lower the original decimal
 * factors before multiplication so the emitted VC and exact check agree. */
export const checkProminence = (pair: NonNullable<DarkPatternSpec["prominencePair"]>) => {
  const ruleId = "screenproof/compliance-prominence"
  const name = "prominence_" + pair.name
  const tolerance = pair.maxRelativeDelta ?? 0.15
  if (invalid(pair.negative) || invalid(pair.positive) || !Number.isFinite(tolerance) || tolerance < 0 || tolerance >= 1)
    return finishLayoutProof({
      name,
      ruleId,
      goals: [],
      diagnostics: [modelIssue(ruleId, pair.name, "Prominence requires positive finite dimensions and a relative tolerance from 0 inclusive to 1 exclusive.")],
    })
  const positive = dimensions(pair.positive)
  const negative = dimensions(pair.negative)
  const goals = ["area", "font", "contrast"].map((metric, i) => {
    const value = positive[i]!
    return atomGoal(metric + "_parity", negative[i]!, ">=", lSub(value, lScale(tolerance, value)), {
      ruleId: ruleId + "-" + metric,
      location: pair.name,
      message: "Reject or cancel " + metric + " is below the required fraction of the positive action.",
      counterexample: JSON.stringify({ positive: pair.positive, negative: pair.negative, tolerance }),
    })
  })
  return finishLayoutProof({ name, ruleId, goals })
}

const sum = (terms: readonly LinearExpr[], start = 0, end = terms.length): LinearExpr => {
  if (end === start) return lConst(0)
  if (end - start === 1) return terms[start]!
  const mid = start + Math.floor((end - start) / 2)
  return lAdd(sum(terms, start, mid), sum(terms, mid, end))
}

/** Each amount is integer cents at the input boundary. The balanced
 * addition tree retains the exact sum through large intermediate totals. */
export const checkPricing = (p: DripPricingSpec) => {
  const ruleId = "screenproof/compliance-drip-pricing"
  const name = "pricing_" + p.name
  const values = [p.displayedTotalCents, p.chargeTotalCents, ...(p.lineItems ?? []).map((i) => i.amountCents)]
  if (values.some((cents) => !Number.isSafeInteger(cents))) {
    return finishLayoutProof({ name, ruleId, goals: [], diagnostics: [modelIssue(ruleId, p.name, "Supply exact, safe integer cents for every amount.")] })
  }
  const charge = lConst(p.chargeTotalCents)
  const goals: LayoutGoal[] = [
    atomGoal("upfront", charge, "<=", lConst(p.displayedTotalCents), {
      ruleId,
      location: p.name,
      message: "Amount charged exceeds the displayed total.",
      counterexample: "charge=" + p.chargeTotalCents + ", displayed=" + p.displayedTotalCents,
    }),
  ]
  if (p.lineItems) {
    const amounts = p.lineItems.map((item, i) => {
      const amount = lConst(item.amountCents)
      if (!item.disclosedUpfront)
        goals.push(
          atomGoal("fee_" + i, amount, "<=", lConst(0), {
            ruleId: "screenproof/compliance-hidden-fee",
            location: p.name + ":" + item.label,
            message: "Positive fee was not disclosed upfront.",
            counterexample: item.amountCents + " cents",
          })
        )
      return amount
    })
    goals.push(
      atomGoal("total", sum(amounts), "=", charge, {
        ruleId: "screenproof/compliance-price-sum-mismatch",
        location: p.name,
        message: "Line-item sum does not equal the amount charged.",
        counterexample: JSON.stringify(p),
      })
    )
  }
  return finishLayoutProof({ name, ruleId, goals })
}
