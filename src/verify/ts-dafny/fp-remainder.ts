// ECMAScript Number remainder on the exact binary64 significands. SMT
// fp.rem rounds the quotient to nearest. Expanding that on unrestricted
// doubles also builds a divider as wide as the entire exponent range.
// Here the widest temporary is 107 bits, independent of the exponent gap.
const bv = (n: bigint | number, width = 53) => `(_ bv${n} ${width})`
const widen = (v: string, n: number) => `((_ zero_extend ${n}) ${v})`
const cut = (v: string, hi: number, lo = 0) => `((_ extract ${hi} ${lo}) ${v})`
type Bind = (name: string, expr: string) => string

// |x| = sx * 2^(ex - 1075), with ex = max(1, biased exponent).
// When |x| >= |y|, the result magnitude in units of the divisor is
// (sx * 2^(ex-ey)) % sy. Build the scale left to right, one exponent
// bit at a time. Each step squares the previous residue and, if needed,
// doubles it. Both operands are below 2^53 and the product fits exactly.
const variableUnits = (bind: Bind): string => {
  const divisor = bind("den", widen("sy", 54))
  const reduce = (product: string) => cut(`(bvurem ${product} ${divisor})`, 52)
  let scale = bv(1)
  for (let i = 10; i >= 0; i--) {
    const a = widen(scale, 54)
    const square = bind("sq" + i, `(bvmul ${a} ${a})`)
    const twice = `(bvadd ${square} ${square})`
    scale = bind("power" + i, reduce(`(ite (= ${cut("gap", i, i)} #b1) ${twice} ${square})`))
  }
  return reduce(`(bvmul ${widen("sx", 54)} ${widen(scale, 54)})`)
}

// A literal divisor can specialize the same operation. If sy=odd*2^t,
// the low t bits pass straight through. Only the higher bits need
// division. This removes division entirely for powers of two.
const literalUnits = (bind: Bind, y: number): string => {
  const bits = new DataView(new ArrayBuffer(8))
  bits.setFloat64(0, Math.abs(y))
  const raw = bits.getBigUint64(0)
  let odd = (raw & 0xfffffffffffffn) | (raw >> 52n ? 1n << 52n : 0n)
  let t = 0
  while ((odd & 1n) === 0n) {
    odd >>= 1n
    t++
  }
  const delta = widen("gap", 42)
  const low = `(bvand (bvshl sx ${delta}) ${bv((1n << BigInt(t)) - 1n)})`
  if (odd === 1n) return low
  const large = `(bvuge gap ${bv(t, 11)})`
  const head = bind("head", `(ite ${large} sx (bvlshr sx (bvsub ${bv(t)} ${delta})))`)
  const extra = bind("extra", `(ite ${large} (bvsub gap ${bv(t, 11)}) ${bv(0, 11)})`)
  const width = odd.toString(2).length
  let upper = bind("u0", cut(`(bvurem ${head} ${bv(odd)})`, width - 1))
  let factor = 2n
  for (let i = 0; i < 11 && factor !== 1n; i++) {
    const product = `(bvmul ${widen(upper, width)} ${bv(factor, 2 * width)})`
    const next = cut(`(bvurem ${product} ${bv(odd, 2 * width)})`, width - 1)
    upper = bind("u" + (i + 1), `(ite (= ${cut(extra, i, i)} #b1) ${next} ${upper})`)
    factor = (factor * factor) % odd
  }
  return `(bvor ${low} (bvshl ${width === 53 ? upper : widen(upper, 53 - width)} ${bv(t)}))`
}

export const encodeNumberRemainder = (left: string, right: string, divisor?: number): string => {
  const bindings: string[] = []
  const bind: Bind = (name, expr) => {
    bindings.push(`(let ((${name} ${expr})) `)
    return name
  }
  for (const arg of ["x", "y"]) {
    const raw = bind(arg + "bits", `(fp.to_ieee_bv ${arg})`)
    const exp = bind(arg + "raw", cut(raw, 62, 52))
    const sub = `(= ${exp} ${bv(0, 11)})`
    bind("e" + arg, `(ite ${sub} ${bv(1, 11)} ${exp})`)
    bind("s" + arg, `(concat (ite ${sub} #b0 #b1) ${cut(raw, 51)})`)
  }
  bind("gap", "(bvsub ex ey)")
  const units = divisor !== undefined && Number.isFinite(divisor) && divisor !== 0 ? literalUnits(bind, divisor) : variableUnits(bind)
  let mantissa = bind("units", units)
  let exponent = "ey"
  // Normalize by exact shifts. Stop at exponent one, where a missing
  // leading bit denotes a subnormal. Zero retains the dividend sign.
  for (const shift of [32, 16, 8, 4, 2, 1]) {
    const can = bind("move" + shift, `(and (bvugt ${exponent} ${bv(shift, 11)}) (= ${cut(mantissa, 52, 53 - shift)} ${bv(0, shift)}))`)
    mantissa = bind("m" + shift, `(ite ${can} (bvshl ${mantissa} ${bv(shift)}) ${mantissa})`)
    exponent = bind("e" + shift, `(ite ${can} (bvsub ${exponent} ${bv(shift, 11)}) ${exponent})`)
  }
  const field = `(ite (= ${cut(mantissa, 52, 52)} #b1) ${exponent} ${bv(0, 11)})`
  const result = `(fp ${cut("xbits", 63, 63)} ${field} ${cut(mantissa, 51)})`
  const ordinary = `${bindings.join("")}${result}${")".repeat(bindings.length)}`
  return `(let ((x ${left})(y ${right}))
  (ite (or (fp.isNaN x) (fp.isNaN y) (fp.isInfinite x) (fp.isZero y)) (_ NaN 11 53)
    (ite (or (fp.isInfinite y) (fp.lt (fp.abs x) (fp.abs y))) x ${ordinary})))`
}
