import type { Term } from "./float-terms"

type Bounds = { lo: number; hi: number; integral?: boolean }
const input = (t?: Term) => (t?.kind === "literal" && typeof t.value === "number" ? t.value : undefined)

// A positive ordered comparison rules out NaN. Negated comparisons do
// not, so they never supply a numerical bound here. The operations below
// are monotone on their admitted domains, including binary64 rounding.
const infer = (t: Term, facts: readonly Term[], cache: Map<Term, Bounds | undefined>): Bounds | undefined => {
  const literal = input(t)
  if (literal !== undefined) return Number.isFinite(literal) ? { lo: literal, hi: literal, integral: Number.isInteger(literal) } : undefined
  if (cache.has(t)) return cache.get(t)
  const calculate = (): Bounds | undefined => {
    if (t.kind === "symbol") {
      let lo = -Infinity,
        hi = Infinity
      for (const f of facts) {
        if (f.kind !== "op" || f.args[0] !== t) continue
        const k = input(f.args[1])
        if (k === undefined || !Number.isFinite(k)) continue
        if (f.op === "ge" || f.op === "gt" || f.op === "eq") lo = Math.max(k, lo)
        if (f.op === "le" || f.op === "lt" || f.op === "eq") hi = Math.min(k, hi)
      }
      return lo <= hi && (Number.isFinite(lo) || Number.isFinite(hi)) ? { lo, hi } : undefined
    }
    if (t.kind !== "op") return
    const arg = (i: number) => infer(t.args[i]!, facts, cache)
    if (t.op === "chooseNum") {
      const l = arg(1),
        r = arg(2)
      if (l && r) return { lo: Math.min(l.lo, r.lo), hi: Math.max(l.hi, r.hi), integral: !!(l.integral && r.integral) }
      return
    }
    const a = arg(0)
    if (!a || !Number.isFinite(a.lo) || !Number.isFinite(a.hi)) return
    const { lo, hi } = a
    if (t.op === "floor") return { lo: Math.floor(lo), hi: Math.floor(hi), integral: true }
    const c = input(t.args[1])
    if (c === undefined || !Number.isFinite(c)) return
    if (t.op === "plus") return { lo: lo + c, hi: hi + c }
    if (t.op === "minus") return { lo: lo - c, hi: hi - c, integral: !!a.integral && c === 0 }
    if (t.op === "divide" && c > 0) return { lo: lo / c, hi: hi / c }
    if (t.op === "mod" && c > 0 && lo >= 0) {
      // The nonnegative finite remainder is smaller than the divisor.
      const bits = new DataView(new ArrayBuffer(8))
      bits.setFloat64(0, c)
      bits.setBigUint64(0, bits.getBigUint64(0) - 1n)
      return { lo: 0, hi: Math.min(hi, bits.getFloat64(0)) }
    }
    // The shift IR stores the power of two, not the bit count.
    if ((t.op === "signedShift" || t.op === "unsignedShift") && lo >= 0 && hi <= 0x7fffffff) {
      const count = Math.log2(c)
      if (Number.isInteger(count) && count >= 0 && count <= 31) return { lo: lo >> count, hi: hi >> count, integral: true }
    }
  }
  const result = calculate()
  cache.set(t, result)
  return result
}

/** Definite consequences of the actual IEEE-754 path. An interval that
 * straddles the decision point leaves both transitions in the graph. */
export const intervalGuard = (facts: readonly Term[], test: Term): boolean | undefined => {
  const cache = new Map<Term, Bounds | undefined>()
  const known = new Map<Term, boolean | undefined>()
  const check = (t: Term): boolean | undefined => {
    if (t.kind === "literal") return t.value === true
    if (t.kind !== "op") return
    const left = t.args[0]!
    if (t.op === "not") {
      const x = visit(left)
      return x === undefined ? undefined : !x
    }
    if (t.op === "and" || t.op === "or") {
      const a = visit(left),
        b = visit(t.args[1]!)
      const either = t.op === "or"
      return a === either || b === either ? either : a === b ? a : undefined
    }
    if (!["eq", "ge", "gt", "le", "lt", "truth", "integer"].includes(t.op)) return
    const c = input(t.args[1])
    if (c === undefined && t.op !== "truth" && t.op !== "integer") return
    const a = infer(left, facts, cache)
    if (!a) return
    const { lo, hi } = a
    if (t.op === "integer") return a.integral ? true : undefined
    if (t.op === "truth") return lo > 0 || hi < 0 ? true : lo === 0 && hi === 0 ? false : undefined
    if (c === undefined || !Number.isFinite(c)) return
    if (t.op === "eq") return c < lo || c > hi ? false : lo === hi ? true : undefined
    if (t.op === "lt") return hi < c ? true : lo >= c ? false : undefined
    if (t.op === "le") return hi <= c ? true : lo > c ? false : undefined
    if (t.op === "gt") return lo > c ? true : hi <= c ? false : undefined
    if (t.op === "ge") return lo >= c ? true : hi < c ? false : undefined
  }
  const visit = (t: Term): boolean | undefined => {
    if (known.has(t)) return known.get(t)
    const v = check(t)
    known.set(t, v)
    return v
  }
  return visit(test)
}
