// ECMA-262 strings are sequences of 16-bit code units. All positions below
// are Int expressions. A Float64 operand is converted only where JavaScript
// applies ToIntegerOrInfinity, never for a computed property key.
import type { FpInputs } from "./fp-inputs"
import { numberLiteral, UNDEFINED, type FpNum, type FpTerms, type FpValue } from "./fp-terms"

const OUTSIDE = 2 ** 53
const inf = numberLiteral(OUTSIDE).text
const invalid = numberLiteral(NaN).text
const length = (text: string) => "(seq.len " + text + ")"
const min = (a: string, b: string) => "(ite (< " + a + " " + b + ") " + a + " " + b + ")"
const clamp = (pos: string, end: string) => "(ite (< " + pos + " 0) 0 " + min(pos, end) + ")"
const relative = (i: string, len: string) => "(ite (< " + i + " 0) (+ " + len + " " + i + ") " + i + ")"
const valid = (i: string, len: string) => "(and (<= 0 " + i + ") (< " + i + " " + len + "))"
const fp = (value: string) => "((_ to_fp_unsigned 11 53) RNE ((_ int2bv 53) " + value + "))"
const found = (value: string) => "(let ((found " + value + ")) (ite (< found 0) " + numberLiteral(-1).text + " " + fp("found") + "))"

// The sign of zero has no effect on indexing. No invalid floating-point
// conversion can reach a live branch of this expression. The sentinels
// lie outside all ECMAScript string lengths, including for negative slice.
const position = (value: FpNum, last = false) => {
  if (value.ordinal !== undefined) return value.ordinal
  const nan = last ? OUTSIDE : 0
  const x = value.literal
  if (x !== undefined) {
    const n = Number.isNaN(x) ? nan : Math.trunc(Math.min(OUTSIDE, Math.max(-OUTSIDE, x)))
    return n < 0 ? "(- " + -n + ")" : String(n)
  }
  return (
    "(let ((p " +
    value.text +
    ")) (ite (fp.isNaN p) " +
    nan +
    " (let ((abspos (ite (fp.geq (fp.abs p) " +
    inf +
    ") " +
    OUTSIDE +
    " (bv2int ((_ fp.to_ubv 53) RTZ (fp.abs p)))))) (ite (fp.isNegative p) (- abspos) abspos))))"
  )
}
const codeUnit = (value: FpNum) => {
  // At magnitudes >= 2^68 the binary64 spacing is at least 2^16,
  // hence every finite integer there is already zero modulo 65536.
  const outside = numberLiteral(2 ** 68).text
  return "(let ((p " + value.text + ")) (ite (or (fp.isNaN p) (fp.geq (fp.abs p) " + outside + ")) #x0000 ((_ extract 15 0) ((_ fp.to_sbv 69) RTZ p))))"
}

export const fpStringLength = (terms: FpTerms, text: string) => {
  terms.useSequences()
  // An unsigned 53-bit integer is exactly representable as a
  // nonnegative safe Number, including zero. Preserve that range so a
  // numeric loop invariant need not reconstruct the conversion bitwise.
  const n = terms.lengthOf(text)
  return { ...terms.num(fp(n)), natural: true, ordinal: n } as const
}
// Share the exact ToInteger result with string indexing. For x >= 0,
// a strict comparison to an integer n can use the truncated value,
// except when the integer parts are equal and x has a fraction. The
// +/-2^53 sentinels suffice because n is at most MAX_SAFE_INTEGER.
type Op = "<" | "<=" | ">" | ">=" | "="
const reversed: Record<Op, Op> = { "<": ">", ">": "<", "<=": ">=", ">=": "<=", "=": "=" }
export const compareOrdinal = (op: Op, a: FpNum, b: FpNum): string | undefined => {
  if (!b.ordinal) return a.ordinal ? compareOrdinal(reversed[op], b, a) : undefined
  if (a.ordinal) return "(" + op + " " + a.ordinal + " " + b.ordinal + ")"
  const x = a.literal
  if (x !== undefined) {
    if (Number.isNaN(x)) return "false"
    if (x < 0) return String(op === "<" || op === "<=")
    if (x >= OUTSIDE) return String(op === ">" || op === ">=")
    if (Number.isInteger(x)) return "(" + op + " " + String(x) + " " + b.ordinal + ")"
  }
  const body: Record<Op, string> = {
    "<": "(or negative (< whole n))",
    "<=": "(or negative (< whole n) (and (= whole n) integral))",
    ">": "(and (not negative) (or (> whole n) (and (= whole n) (not integral))))",
    ">=": "(and (not negative) (>= whole n))",
    "=": "(and (not negative) integral (= whole n))",
  }
  return (
    "(let ((x " +
    a.text +
    ")(n " +
    b.ordinal +
    ")(whole " +
    position(a) +
    ")) " +
    "(let ((negative (and (fp.isNegative x) (not (fp.isZero x))))(integral (fp.eq x (fp.roundToIntegral RTZ x)))) " +
    "(and (not (fp.isNaN x)) " +
    body[op] +
    ")))"
  )
}
// Keep UTF-16 decoding entirely in the bit-vector domain. A surrogate
// pair contributes two ten-bit payloads and a bias of 0x10000.
const codePoint = (text: string, i: string) =>
  "(let ((hi (seq.nth " +
  text +
  " " +
  i +
  "))(lo (seq.nth " +
  text +
  " (+ " +
  i +
  " 1)))) " +
  "((_ to_fp_unsigned 11 53) RNE (ite (and (= ((_ extract 15 10) hi) #b110110) " +
  "(< (+ " +
  i +
  " 1) " +
  length(text) +
  ") (= ((_ extract 15 10) lo) #b110111)) " +
  "(bvadd (_ bv65536 21) (concat #b0 ((_ extract 9 0) hi) ((_ extract 9 0) lo))) " +
  "((_ zero_extend 5) hi))))"

const read = (name: string, terms: FpTerms, text: string, index: FpNum): FpValue | undefined => {
  const n = length(text)
  const pos = position(index)
  const i = name === "SpUtf16At" ? relative(pos, n) : pos
  const at = valid(i, n)
  const char = "(seq.at " + text + " " + i + ")"
  switch (name) {
    case "StrCharAt":
      return terms.utf16(char)
    case "SpUtf16At":
      return terms.select(terms.bool(at), terms.utf16(char), UNDEFINED)
    case "SpUtf16Index": {
      const key = "(fp.eq " + index.text + " (fp.roundToIntegral RTZ " + index.text + "))"
      return terms.select(terms.bool("(and " + key + " " + at + ")"), terms.utf16(char), UNDEFINED)
    }
    case "SpUtf16CharCodeAt":
      return terms.num("(ite " + at + " ((_ to_fp_unsigned 11 53) RNE (seq.nth " + text + " " + i + ")) " + invalid + ")")
    case "SpUtf16CodePointAt":
      return terms.select(terms.bool(at), terms.num(codePoint(text, i)), UNDEFINED)
  }
}

const search = (name: string, terms: FpTerms, s: string, t: string, from: FpNum | undefined): FpValue | undefined => {
  const n = length(s),
    m = length(t)
  const last = name === "StrLastIndexOfClamp" || name === "StrLastIndexOf"
  const at = from ? clamp(position(from, last), n) : last ? n : "0"
  switch (name) {
    case "StrIncludes":
      return terms.bool("(seq.contains " + s + " " + t + ")")
    case "StrStartsWith":
      return terms.bool("(seq.prefixof " + t + " " + s + ")")
    case "StrEndsWith":
      return terms.bool("(seq.suffixof " + t + " " + s + ")")
    case "StrStartsWithAt":
      return terms.bool("(seq.prefixof " + t + " (seq.extract " + s + " " + at + " " + n + "))")
    case "StrEndsWithAt":
      return terms.bool("(seq.suffixof " + t + " (seq.extract " + s + " 0 " + at + "))")
    case "StrIndexOf":
    case "StrIndexOfClamp":
      return terms.num(found("(ite (= " + m + " 0) " + at + " (seq.indexof " + s + " " + t + " " + at + "))"))
    case "StrLastIndexOf":
    case "StrLastIndexOfClamp": {
      // Keep candidates starting at the last allowed position, including
      // matches overlapping a preceding occurrence.
      const prefix = from ? "(seq.extract " + s + " 0 (+ " + at + " " + m + "))" : s
      return terms.num(found("(ite (= " + m + " 0) " + at + " (seq.last_indexof " + prefix + " " + t + "))"))
    }
  }
}

export const fpTextCall = (name: string, args: readonly FpValue[], inputs: FpInputs): FpValue | undefined => {
  const [a, b, c] = args
  const terms = inputs.terms
  if (name === "SpUtf16NumberNaN" && !args.length) return numberLiteral(NaN)
  if (!a) return
  if (name === "SpUtf16StringOrder" && b && c?.kind === "bool" && c.literal !== undefined) {
    if (a.kind === "undefined" || b.kind === "undefined") return terms.bool("false")
    const inclusive = args[3]
    if (inclusive?.kind !== "bool" || inclusive.literal === undefined) return
    const x = inputs.text(c.literal ? b : a),
      y = inputs.text(c.literal ? a : b)
    if (!x || !y) return
    terms.useSequences()
    return terms.bool(
      "(let ((u " +
        x +
        ")(v " +
        y +
        ")) (or " +
        (inclusive.literal ? "(= u v) " : "") +
        "(and (seq.prefixof u v) (< (seq.len u) (seq.len v))) " +
        "(exists ((k Int)) (and (<= 0 k) (< k (seq.len u)) (< k (seq.len v)) " +
        "(= (seq.extract u 0 k) (seq.extract v 0 k)) (bvult (seq.nth u k) (seq.nth v k))))))"
    )
  }
  if (a.kind === "num") {
    switch (name) {
      case "SpUtf16FromCharCode":
      case "SpUtf16FromCodeNumber":
        return terms.utf16("(seq.unit " + codeUnit(a) + ")")
      // These projections serve the Dafny integer/real ABI. The
      // binary64 path represents a missing code unit as NaN directly.
      case "SpUtf16Exact":
      case "SpUtf16ExactReal":
      case "SpUtf16NumberFromInt":
      case "SpUtf16IndexInput":
        return a
      case "SpUtf16IndexFromNumber":
      case "SpUtf16KeyFromNumber":
        return terms.num("(ite (fp.isNaN " + a.text + ") " + numberLiteral(name === "SpUtf16KeyFromNumber" ? -1 : 0).text + " " + a.text + ")")
      case "SpUtf16NumberIsFinite":
        return terms.bool("(not (or (fp.isNaN " + a.text + ") (fp.isInfinite " + a.text + ")))")
      case "SpUtf16NumberIsTruthy":
        return terms.bool("(not (or (fp.isNaN " + a.text + ") (fp.isZero " + a.text + ")))")
    }
    if (b?.kind === "num") {
      const op = new Map([
        ["SpUtf16NumberEq", "fp.eq"],
        ["SpUtf16NumberLe", "fp.leq"],
        ["SpUtf16NumberLt", "fp.lt"],
      ]).get(name)
      if (op) return terms.bool("(" + op + " " + a.text + " " + b.text + ")")
      if (name === "SpUtf16NumberAdd" || name === "SpUtf16NumberSub")
        return terms.num("(" + (name === "SpUtf16NumberAdd" ? "fp.add" : "fp.sub") + " RNE " + a.text + " " + b.text + ")")
    }
  }
  if (!b) return
  const s = inputs.text(a)
  if (!s) return
  terms.useSequences()
  if (b.kind === "num") {
    if (name === "SpUtf16LastPosFromNumber") return terms.num("(ite (fp.isNaN " + b.text + ") " + fp(length(s)) + " " + b.text + ")")
    if ((name === "StrSlice" || name === "StrSubstring") && c?.kind === "num") {
      const n = length(s)
      const bound = (v: FpNum) => clamp(name === "StrSlice" ? relative(position(v), n) : position(v), n)
      const start = name === "StrSlice" ? "first" : min("first", "last")
      const count = name === "StrSlice" ? "(- last first)" : "(ite (< first last) (- last first) (- first last))"
      return terms.utf16("(let ((first " + bound(b) + ")(last " + bound(c) + ")) (seq.extract " + s + " " + start + " " + count + "))")
    }
    return read(name, terms, s, b)
  }
  const t = inputs.text(b)
  if (!t || (c && c.kind !== "num")) return
  return search(name, terms, s, t, c)
}
