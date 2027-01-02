import { encodeFloat64Smt as fp } from "./fp-numeric"

// A chain of binary64 operations with one varying operand. Each edge is
// emitted by numeric lowering, with its actual operand order.
interface Step {
  readonly op: "*" | "/" | "MathMax" | "MathCeil"
  readonly source: string
  readonly coefficient: number
}

const integer = (x: number) => x > 0 && Number.isSafeInteger(x)
const oddPart = (x: bigint) => {
  while (x % 2n === 0n) x /= 2n
  return x
}
const le = (a: string, b: string) => `(fp.leq ${a} ${b})`

/**
 * Prove scale * x <= (ceil(x / unit) * ...factors) directly on the
 * binary64 dataflow. Maxima may raise the charge at any step.
 *
 * Let k = ceil(RN(x / unit)). For unit <= x <= N * unit, 1 <= k <= N
 * by monotonicity. Choose N so k times the unit, the full product and
 * each prefix product are exactly representable: a prefix's odd part
 * divides the full odd part. All coefficients fit in 53 bits, so these
 * products are also far from overflow.
 *
 * If x > k * unit then x >= nextUp(k * unit). For positive integers the
 * spacing above k * unit is at least 2^floor(log2(unit)) times that above
 * k, hence strictly more than half of unit times the spacing above k.
 * Division must round above k, a contradiction. Thus x <= k * unit.
 * RN(scale * x) <= RN(k * (scale * unit)), which is exactly the product.
 * A separate endpoint check handles low inputs, including underflow.
 */
export class CeilingCoverage {
  private readonly steps = new Map<string, Step>()
  private readonly comparisons = new Map<string, readonly [string, string]>()
  track(op: string, out: string, left: string, a: number | undefined, right?: string, b?: number) {
    if (op === "MathCeil") this.steps.set(out, { op, source: left, coefficient: 1 })
    if (!right || (op !== "*" && op !== "/" && op !== "MathMax")) return
    const reversed = op !== "/" && a !== undefined
    const coefficient = reversed ? a : b
    if (coefficient === undefined || (op === "MathMax" ? !Number.isFinite(coefficient) : !integer(coefficient))) return
    this.steps.set(out, { op, source: reversed ? right : left, coefficient })
  }
  compare(a: string, b: string) {
    if (this.steps.has(a)) this.comparisons.set(JSON.stringify([a, b]), [a, b])
    if (this.steps.has(b)) this.comparisons.set(JSON.stringify([b, a]), [b, a])
  }
  relations(live: ReadonlySet<string>) {
    const facts: string[] = []
    for (const [total, quantity] of this.comparisons.values()) {
      if (!live.has(total) || !live.has(quantity)) continue
      const path: Step[] = []
      let cursor = total
      let product = 1n
      let rounded = false
      let unit: number | undefined
      while (cursor !== quantity) {
        const step = this.steps.get(cursor)
        if (!step) break
        if (!unit && !rounded && step.op === "*") product *= BigInt(step.coefficient)
        else if (!rounded && step.op === "MathCeil") rounded = true
        else if (rounded && !unit && step.op === "/") unit = step.coefficient
        else if (step.op !== "MathMax") break
        if (product > BigInt(Number.MAX_SAFE_INTEGER)) break
        cursor = step.source
        path.push(step)
      }
      if (!unit || !live.has(cursor)) continue
      const rhs = this.steps.get(quantity)
      const scale = cursor === quantity ? 1 : rhs?.op === "*" && rhs.source === cursor ? rhs.coefficient : undefined
      if (!scale || BigInt(scale) * BigInt(unit) !== product) continue
      const n = (1n << 53n) / oddPart(product)
      const hi = Number(n * BigInt(unit))
      // Without a floor on the output, a positive subnormal divided
      // by the unit can become zero. Never extend below the lower cut
      // unless the entire low interval is certified by monotonicity.
      let floor = -Infinity
      for (const { op, coefficient: c } of path.reverse()) {
        if (op === "MathCeil") floor = Math.ceil(floor)
        else if (op === "MathMax") floor = Math.max(floor, c)
        else if (op === "*") floor *= c
        else floor /= c
      }
      const upper = le(cursor, fp(hi))
      const guard = floor >= Number(product) ? upper : `(and ${le(fp(unit), cursor)} ${upper})`
      facts.push(`(assert (=> ${guard} ${le(quantity, total)}))`)
    }
    return facts
  }
}
