// JavaScript Number operations shared by Float64 constraint generation and witness replay.
import { readSmtTerm, smtBoolean, smtFloat64 } from "../smt-output"

export const FP_SORT = "(_ FloatingPoint 11 53)"
const bits = new DataView(new ArrayBuffer(8))
export const encodeFloat64Smt = (n: number): string => {
  if (Number.isNaN(n)) return "(_ NaN 11 53)"
  if (!Number.isFinite(n)) return n > 0 ? "(_ +oo 11 53)" : "(_ -oo 11 53)"
  if (n === 0) return Object.is(n, -0) ? "(_ -zero 11 53)" : "(_ +zero 11 53)"
  bits.setFloat64(0, n)
  const raw = bits.getBigUint64(0)
  const exponent = ((raw >> 52n) & 0x7ffn).toString(2).padStart(11, "0")
  const fraction = (raw & 0xfffffffffffffn).toString(16).padStart(13, "0")
  return `(fp #b${raw >> 63n} #b${exponent} #x${fraction})`
}

/** Decode one printed Bool or Float64 solver value. */
export const decodeFloat64Smt = (raw: string): number | boolean | undefined => {
  const term = readSmtTerm(raw)
  return smtBoolean(term) ?? smtFloat64(term)
}

const zero = encodeFloat64Smt(0)
const one = encodeFloat64Smt(1)
const half = encodeFloat64Smt(0.5)

const emitRound = (x: string): string => {
  // For nonintegral x, x - trunc(x) is exact by Sterbenz's lemma or subtraction of zero.
  // Round ties toward positive infinity, preserve negative zero, and return nonfinite x unchanged.
  return `(let ((x ${x})) (let ((t (fp.roundToIntegral RTZ x))) (let ((d (fp.abs (fp.sub RNE x t))))
    (ite (fp.isNegative x) (ite (fp.gt d ${half}) (fp.sub RNE t ${one}) t) (ite (fp.geq d ${half}) (fp.add RNE t ${one}) t)))))`
}

export const emitRemainder = (x: string, y: string): string =>
  // IEEE remainder uses the nearest signed quotient. If the remainder crosses zero,
  // adding one divisor toward the dividend's sign gives the exact truncating remainder.
  `(let ((x ${x}) (y ${y})) (let ((r (fp.rem x y)))
    (ite (or (fp.isNaN r) (fp.isZero r) (= (fp.isNegative x) (fp.isNegative r))) r
      (fp.add RNE r (ite (fp.isNegative x) (fp.neg (fp.abs y)) (fp.abs y))))))`

const emitSign = (x: string): string => `(let ((x ${x})) (ite (fp.gt x ${zero}) ${one} (ite (fp.lt x ${zero}) (fp.neg ${one}) x)))`

type NumericUnary = { readonly smt: (arg: string) => string; readonly js: (arg: number) => number }
const numeric = (op: string, js: NumericUnary["js"]): NumericUnary => ({ smt: (arg) => `(${op} ${arg})`, js })
export const fpUnary: Readonly<Record<string, NumericUnary>> = {
  MathFloor: numeric("fp.roundToIntegral RTN", Math.floor),
  MathCeil: numeric("fp.roundToIntegral RTP", Math.ceil),
  MathTrunc: numeric("fp.roundToIntegral RTZ", Math.trunc),
  MathAbs: numeric("fp.abs", Math.abs),
  MathSqrt: numeric("fp.sqrt RNE", Math.sqrt),
  MathSign: { smt: emitSign, js: Math.sign },
  MathSignReal: { smt: emitSign, js: Math.sign },
  MathRound: { smt: emitRound, js: Math.round },
}

type NumericPredicate = { readonly smt: (arg: string) => string; readonly js: (arg: number) => boolean }
export const fpPredicate: Readonly<Record<string, NumericPredicate>> = {
  IsFinite: { smt: (x) => `(let ((x ${x})) (not (or (fp.isNaN x) (fp.isInfinite x))))`, js: Number.isFinite },
  IsNaN: { smt: (x) => `(fp.isNaN ${x})`, js: Number.isNaN },
  IsInteger: { smt: (x) => `(let ((x ${x})) (and (not (fp.isInfinite x)) (fp.eq x (fp.roundToIntegral RTZ x))))`, js: Number.isInteger },
  IsSafeInt: {
    smt: (x) =>
      `(let ((x ${x})) (and (fp.geq x ${encodeFloat64Smt(Number.MIN_SAFE_INTEGER)}) (fp.leq x ${encodeFloat64Smt(Number.MAX_SAFE_INTEGER)}) (fp.eq x (fp.roundToIntegral RTZ x))))`,
    js: Number.isSafeInteger,
  },
}

export const emitExtremum = (isMax: boolean, left: string, right: string): string => {
  // Select an operand exactly as the native FP helpers do. If b is NaN
  // both comparisons are false, and a NaN wins immediately. On a tie,
  // min chooses negative zero and max chooses positive zero.
  const comparison = isMax ? "fp.gt" : "fp.lt"
  const winsTie = isMax ? "(not (fp.isNegative a))" : "(fp.isNegative a)"
  return `(let ((a ${left}) (b ${right})) (ite (or (fp.isNaN a) (${comparison} a b) (and (fp.eq a b) ${winsTie})) a b))`
}
