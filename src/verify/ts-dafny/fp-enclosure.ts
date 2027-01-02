import { encodeFloat64Smt as fp, fpPredicate } from "./fp-numeric"
import { FpGrid } from "./fp-grid"
import { FpMonotone } from "./fp-monotone"
import type { FpNum } from "./fp-terms"

const zero = fp(0)
const le = (x: string, y: string) => `(fp.leq ${x} ${y})`
const finite = (x: string) => `(and (not (fp.isNaN ${x})) (not (fp.isInfinite ${x})))`
const range = (term: string, hi: string) => `(and ${le(zero, term)} ${le(term, hi)})`
const rule = (when: string, consequent: string) => `(assert (=> ${when} ${consequent}))`

// A second, weaker transition relation for proof by over-approximation. All
// guards are logical hypotheses in the query. SAT/unknown always require the
// exact IEEE-754 relation before they can affect a verdict.
export class FpEnclosures {
  private readonly products = new Map<string, readonly [FpNum, FpNum]>()
  readonly bounds = new Map<string, string>()
  readonly monotone = new FpMonotone()
  readonly grid = new FpGrid()
  summary(name: string): string | undefined {
    const basic = this.bounds.get(name)
    return basic && [basic, ...this.monotone.bounds(name)].join("\n")
  }
  track(op: string, x: FpNum, y: FpNum | undefined, result: FpNum): void {
    const a = x.text
    const b = y?.text
    const z = result.text
    if (this.bounds.has(z)) return
    this.grid.track(op, x, y, z)
    const clauses: string[] = this.monotone.track(op, x, y, z)
    if ((op === "+" || op === "*") && b) {
      // Finite operands may overflow, but cannot produce NaN. Infinite
      // operands would admit opposite infinities or a product with zero.
      clauses.push(rule(`(and ${finite(a)} ${finite(b)})`, `(not (fp.isNaN ${z}))`))
    }
    if (op === "/" && b) {
      // A finite numerator divided by a strictly positive denominator
      // is ordered, even if the quotient overflows or underflows. Use
      // ordered comparisons so that either sign of zero is admissible.
      const positive = `(and ${finite(a)} (fp.gt ${b} ${zero}))`
      clauses.push(rule(positive, `(not (fp.isNaN ${z}))`))
      clauses.push(rule(`(and ${positive} ${le(zero, a)})`, le(zero, z)))
      clauses.push(rule(`(and ${positive} ${le(a, zero)})`, le(z, zero)))
    }
    if (op === "*" && y && b) {
      this.products.set(z, [x, y])
      for (const [lhs, rhs] of [
        [a, b],
        [b, a],
      ] as const) {
        // Multiplication is monotone on nonnegative finite factors.
        clauses.push(rule(`(and ${finite(lhs)} ${le(zero, lhs)} ${range(rhs, fp(1))})`, range(z, lhs)))
      }
    } else if (op === "/" && y?.literal !== undefined && Number.isSafeInteger(y.literal) && y.literal > 0) {
      const d = y.literal
      clauses.push(rule(`(and ${finite(a)} ${le(zero, a)})`, range(z, a)))
      const product = this.products.get(a)
      if (product) {
        // For integral 0 <= n <= floor(MAX_SAFE_INTEGER / d), n*d is
        // exactly representable. For 0 <= r <= d monotonic rounding gives
        // RN(n*r) <= n*d and therefore RN(RN(n*r)/d) <= n, including zeros.
        const bound = fp(Number(BigInt(Number.MAX_SAFE_INTEGER) / BigInt(d)))
        for (const [n, r] of [product, [product[1], product[0]] as const]) {
          clauses.push(rule(`(and ${fpPredicate.IsInteger!.smt(n.text)} ${range(n.text, bound)} ${range(r.text, fp(d))})`, range(z, n.text)))
        }
      }
    } else if (op === "%" && b) {
      // The magnitude of JS truncating remainder is at most the dividend
      // and strictly less than the positive divisor. Positive infinity as
      // divisor returns the finite dividend. Both signed zeros satisfy <=.
      clauses.push(rule(`(and ${finite(a)} ${le(zero, a)} (fp.gt ${b} ${zero}))`, `(fp.lt ${z} ${b})`))
      clauses.push(rule(`(and ${finite(a)} ${le(zero, a)} (fp.gt ${b} ${zero}))`, range(z, a)))
    } else if (op === "+" && b) {
      // Binary64 round-to-nearest is monotone. Adding finite ±0 leaves
      // numeric order unchanged, including infinities and both zero signs.
      // These inequalities never assert SameValue for equal numeric zeros.
      for (const [base, delta] of [
        [a, b],
        [b, a],
      ] as const) {
        const valid = `(and (not (fp.isNaN ${base})) ${finite(delta)})`
        clauses.push(rule(`(and ${valid} ${le(zero, delta)})`, le(base, z)))
        clauses.push(rule(`(and ${valid} ${le(delta, zero)})`, le(z, base)))
      }
      clauses.push(rule(`(or (fp.isNaN ${a}) (fp.isNaN ${b}))`, `(fp.isNaN ${z})`))
    } else if (op === "MathMin" && b) {
      const ordered = `(and (not (fp.isNaN ${a})) (not (fp.isNaN ${b})))`
      clauses.push(rule(ordered, `(and ${le(z, a)} ${le(z, b)} (or ${le(a, z)} ${le(b, z)}))`))
    } else if (op === "MathMax" && b) {
      const ordered = `(and (not (fp.isNaN ${a})) (not (fp.isNaN ${b})))`
      clauses.push(rule(ordered, `(and ${le(a, z)} ${le(b, z)} (or ${le(z, a)} ${le(z, b)}))`))
    } else if (op === "-" && b) {
      clauses.push(rule(`(and ${finite(a)} ${range(b, a)})`, range(z, a)))
    } else if (op === "MathFloor" || op === "MathTrunc") {
      // Both rounds preserve nonnegative order through positive
      // infinity. Only floor is a lower bound for negative inputs.
      clauses.push(rule(le(zero, a), range(z, a)))
      clauses.push(rule(finite(a), finite(z)))
      if (op === "MathFloor") clauses.push(rule(`(not (fp.isNaN ${a}))`, le(z, a)))
    } else if (op === "MathRound") {
      clauses.push(rule(`(and ${finite(a)} ${le(zero, a)})`, `(and ${le(zero, z)} ${fpPredicate.IsInteger!.smt(z)})`))
      // Any fixed, integral upper bound on the operand is preserved by rounding.
      const product = this.products.get(a)
      for (const factor of product ?? []) {
        if (factor.literal !== undefined && Number.isSafeInteger(factor.literal) && factor.literal >= 0) {
          clauses.push(rule(range(a, factor.text), range(z, factor.text)))
        }
      }
    }
    if (clauses.length) this.bounds.set(z, clauses.join("\n"))
  }
}
