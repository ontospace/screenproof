// Symbolic JavaScript scalars. Each operator has both an SMT encoding and a native JS interpretation.
import { intervalGuard } from "./float-guard-range"
import { FP_SORT as floatSort, encodeFloat64Smt as float64, emitRemainder as rem, emitExtremum as extremum, fpUnary } from "../ts-dafny/fp-numeric"
export { decodeFloat64Smt as decodeScalar, encodeFloat64Smt as float64 } from "../ts-dafny/fp-numeric"

export type Scalar = number | boolean
type Sort = "Bool" | "Float64"
export type Term =
  | { readonly kind: "literal"; readonly sort: Sort; readonly value: Scalar }
  | { readonly kind: "symbol"; readonly sort: Sort; readonly id: string; readonly label: string; readonly input: boolean }
  | { readonly kind: "op"; readonly sort: Sort; readonly op: Op; readonly args: readonly Term[] }

type Op = keyof typeof operations
type Operation = { readonly sort: Sort; readonly smt: (...args: string[]) => string; readonly js: (...args: Scalar[]) => Scalar; readonly refuteOnly?: boolean }
const sexpr = (op: string, ...args: string[]): string => `(${op} ${args.join(" ")})`
const fn = (sort: Sort, op: string, js: Operation["js"]): Operation => ({ sort, smt: (...args) => sexpr(op, ...args), js })
const f = (smt: string, js: (...args: number[]) => number): Operation => fn("Float64", smt, (...args) => js(...(args as number[])))
const p = (smt: string, js: (...args: number[]) => boolean): Operation => fn("Bool", smt, (...args) => js(...(args as number[])))
// ECMAScript ToUint32 truncates and takes the low 32 bits. Extract
// these bits from the significand rather than constructing a binary64
// remainder circuit. Exponents outside [0,83] cannot contribute a bit.
// This also covers subnormals, both zero signs, NaN and infinities.
const lowWord = (x: string): string =>
  `(ite (fp.isNaN ${x}) (_ bv0 32) (let ((bits (fp.to_ieee_bv ${x})))
      (let ((e ((_ extract 62 52) bits))
            (significand (concat #b1 ((_ extract 51 0) bits))))
        (let ((word (ite (or (bvult e (_ bv1023 11)) (bvugt e (_ bv1106 11))) (_ bv0 32)
                     ((_ extract 31 0) (ite (bvuge e (_ bv1075 11))
                        (bvshl significand ((_ zero_extend 42) (bvsub e (_ bv1075 11))))
                        (bvlshr significand ((_ zero_extend 42) (bvsub (_ bv1075 11) e))))))))
          (ite (= ((_ extract 63 63) bits) #b1) (bvneg word) word)))))`
const u32 = (a: string): string => `((_ to_fp_unsigned 11 53) RNE ${lowWord(a)})`
const i32 = (a: string): string => `((_ to_fp 11 53) RNE ${lowWord(a)})`

const wrapInteger = (width: 8 | 16 | 32, signed: boolean): Operation => ({
  sort: "Float64",
  smt: (a) => `((_ ${signed ? "to_fp" : "to_fp_unsigned"} 11 53) RNE ((_ extract ${width - 1} 0) ${lowWord(a)}))`,
  js: (a) => (signed ? (Number(a) << (32 - width)) >> (32 - width) : (Number(a) << (32 - width)) >>> (32 - width)),
})
const bitwise = (op: "bvand" | "bvor" | "bvxor", fn: (a: number, b: number) => number): Operation => ({
  sort: "Float64",
  smt: (a, b) => `((_ to_fp 11 53) RNE (${op} ${lowWord(a)} ${lowWord(b)}))`,
  js: (a, b) => fn(Number(a), Number(b)),
})
const operations = {
  bitAnd: bitwise("bvand", (a, b) => a & b),
  bitOr: bitwise("bvor", (a, b) => a | b),
  bitXor: bitwise("bvxor", (a, b) => a ^ b),
  int8: wrapInteger(8, true),
  int16: wrapInteger(16, true),
  uint8: wrapInteger(8, false),
  uint16: wrapInteger(16, false),
  uint32: wrapInteger(32, false),
  clamp8: {
    sort: "Float64",
    smt: (a) => `(ite (or (fp.isNaN ${a}) (fp.leq ${a} (_ +zero 11 53))) (_ +zero 11 53) (ite (fp.geq ${a} ${float64(255)}) ${float64(255)} (fp.roundToIntegral RNE ${a})))`,
    js: (a) => new Uint8ClampedArray([Number(a)])[0]!,
  },
  float32: { sort: "Float64", smt: (a) => `((_ to_fp 11 53) RNE ((_ to_fp 8 24) RNE ${a}))`, js: (a) => Math.fround(Number(a)) },
  and: fn("Bool", "and", (a, b) => Boolean(a && b)),
  or: fn("Bool", "or", (a, b) => Boolean(a || b)),
  not: fn("Bool", "not", (a) => !a),
  same: fn("Bool", "=", Object.is),
  eq: p("fp.eq", (a, b) => a === b),
  lt: p("fp.lt", (a, b) => a! < b!),
  le: p("fp.leq", (a, b) => a! <= b!),
  gt: p("fp.gt", (a, b) => a! > b!),
  ge: p("fp.geq", (a, b) => a! >= b!),
  plus: f("fp.add RNE", (a, b) => a! + b!),
  minus: f("fp.sub RNE", (a, b) => a! - b!),
  times: f("fp.mul RNE", (a, b) => a! * b!),
  divide: f("fp.div RNE", (a, b) => a! / b!),
  mod: { sort: "Float64", smt: rem, js: (a, b) => Number(a) % Number(b) },
  square: { sort: "Float64", smt: (a) => `(fp.mul RNE ${a} ${a})`, js: (a) => Number(a) ** 2, refuteOnly: true },
  neg: f("fp.neg", (a) => -a!),
  abs: f("fp.abs", Math.abs),
  floor: f("fp.roundToIntegral RTN", Math.floor),
  round: { sort: "Float64", smt: fpUnary.MathRound!.smt, js: (a) => Math.round(Number(a)) },
  int32: { sort: "Float64", smt: i32, js: (a) => Number(a) | 0 },
  unsignedShift: { sort: "Float64", smt: (a, scale) => `(fp.roundToIntegral RTN (fp.div RNE ${u32(a)} ${scale}))`, js: (a, scale) => Number(a) >>> Math.log2(Number(scale)) },
  signedShift: { sort: "Float64", smt: (a, scale) => `(fp.roundToIntegral RTN (fp.div RNE ${i32(a)} ${scale}))`, js: (a, scale) => Number(a) >> Math.log2(Number(scale)) },
  leftShift: { sort: "Float64", smt: (a, scale) => i32(`(fp.mul RNE ${i32(a)} ${scale})`), js: (a, scale) => Number(a) << Math.log2(Number(scale)) },
  ceil: f("fp.roundToIntegral RTP", Math.ceil),
  trunc: f("fp.roundToIntegral RTZ", Math.trunc),
  sqrt: f("fp.sqrt RNE", Math.sqrt),
  nan: p("fp.isNaN", Number.isNaN),
  zero: p("fp.isZero", (a) => a === 0),
  infinite: p("fp.isInfinite", (a) => a === Infinity || a === -Infinity),
  finite: { sort: "Bool", smt: (a) => `(not (or (fp.isNaN ${a}) (fp.isInfinite ${a})))`, js: Number.isFinite },
  integer: { sort: "Bool", smt: (a) => `(and (not (fp.isInfinite ${a})) (fp.eq ${a} (fp.roundToIntegral RTZ ${a})))`, js: Number.isInteger },
  truth: { sort: "Bool", smt: (a) => `(not (or (fp.isZero ${a}) (fp.isNaN ${a})))`, js: Boolean },
  safe: {
    sort: "Bool",
    smt: (a) => `(and (fp.geq ${a} ${float64(Number.MIN_SAFE_INTEGER)}) (fp.leq ${a} ${float64(Number.MAX_SAFE_INTEGER)}) (fp.eq ${a} (fp.roundToIntegral RTZ ${a})))`,
    js: Number.isSafeInteger,
  },
  max: { sort: "Float64", smt: (a, b) => extremum(true, a, b), js: (a, b) => Math.max(Number(a), Number(b)) },
  min: { sort: "Float64", smt: (a, b) => extremum(false, a, b), js: (a, b) => Math.min(Number(a), Number(b)) },
  chooseNum: { sort: "Float64", smt: (a, b, c) => sexpr("ite", a, b, c), js: (a, b, c) => Number(a ? b : c) },
  chooseBool: { sort: "Bool", smt: (a, b, c) => sexpr("ite", a, b, c), js: (a, b, c) => Boolean(a ? b : c) },
} satisfies Record<string, Operation>

const literals = new Map<Scalar | "-0", Term>()
export const literal = (value: Scalar): Term => {
  const key = Object.is(value, -0) ? "-0" : value
  const prior = literals.get(key)
  if (prior !== undefined) return prior
  const result: Term = { kind: "literal", sort: typeof value === "boolean" ? "Bool" : "Float64", value }
  if (literals.size < 1024) literals.set(key, result)
  return result
}
export const TRUE = literal(true)
export const FALSE = literal(false)
export const ZERO = literal(0)
export const ONE = literal(1)
const identities = new WeakMap<Term, number>()
let nextIdentity = 0
export const termIdentity = (t: Term): number => {
  const id = identities.get(t) ?? nextIdentity++
  identities.set(t, id)
  return id
}
export const constOf = (t: Term | undefined): Scalar | undefined => (t?.kind === "literal" ? t.value : undefined)

interface TermTrie {
  children?: WeakMap<Term, TermTrie>
  result?: Term
}
const interned = new Map<Op, TermTrie>()
const intern = (op: Op, sort: Sort, args: readonly Term[]): Term => {
  let slot = interned.get(op)
  if (slot === undefined) interned.set(op, (slot = {}))
  for (const arg of args) {
    const children: WeakMap<Term, TermTrie> = (slot.children ??= new WeakMap())
    let next = children.get(arg)
    if (next === undefined) children.set(arg, (next = {}))
    slot = next
  }
  return (slot.result ??= { kind: "op", sort, op, args })
}

const shapes = new WeakMap<Term, Term>()
const shapeOf = (t: Term): Term => {
  if (t.kind !== "op") return t
  const prior = shapes.get(t)
  if (prior !== undefined) return prior
  const shape = intern(t.op, t.sort, t.args.map(shapeOf))
  shapes.set(t, shape)
  return shape
}

// Store keys use a compact term identity. Expanding a shared expression
// tree for each Map lookup can duplicate an entire loop history. Use
// SameValueZero for the final scalar key, and preserve signed zero inside
// the expression that computes it.
export const keyOfTerm = (t: Term): string => {
  if (t.kind === "literal") return String(t.value)
  if (t.kind === "symbol") return t.id
  return `${t.op}#${termIdentity(shapeOf(t))}`
}

export const term = (op: Op, ...args: Term[]): Term => {
  const [a, b, c] = args
  if (op === "and") {
    if (constOf(a) === false || constOf(b) === false) return FALSE
    if (constOf(a) === true || a === b) return b!
    if (constOf(b) === true) return a!
  }
  if (op === "or") {
    if (constOf(a) === true || constOf(b) === true) return TRUE
    if (constOf(a) === false || a === b) return b!
    if (constOf(b) === false) return a!
  }
  if (op === "not" && a?.kind === "op" && a.op === "not") return a.args[0]!
  if (op === "same" && a === b) return TRUE
  if (op === "lt" || op === "le" || op === "gt" || op === "ge" || op === "eq") {
    // An unordered comparison is false. Pull the definedness guard out
    // of numeric coercion so integer projections also see index bounds.
    if (a?.kind === "op" && a.op === "chooseNum" && Number.isNaN(constOf(a.args[1]))) return term("and", not(a.args[0]!), term(op, a.args[2]!, b!))
    if (b?.kind === "op" && b.op === "chooseNum" && Number.isNaN(constOf(b.args[1]))) return term("and", not(b.args[0]!), term(op, a!, b.args[2]!))
  }
  if (op === "chooseNum" || op === "chooseBool") {
    if (constOf(a) === true || b === c) return b!
    if (constOf(a) === false) return c!
    // Short-circuit joins retain the first Boolean on the skipped arm.
    // Re-expose that conjunction or disjunction to the path solver.
    if (op === "chooseBool" && (a === c || constOf(c) === false)) return term("and", a!, b!)
    if (op === "chooseBool" && (a === b || constOf(b) === true)) return term("or", a!, c!)
  }
  if (a?.kind === "op" && ["bitAnd", "bitOr", "bitXor", "int32", "signedShift", "unsignedShift", "leftShift"].includes(a.op)) {
    if (op === "integer" || op === "finite" || op === "safe") return TRUE
    if (op === "nan" || op === "infinite") return FALSE
    if (a.op === "unsignedShift" && op === "ge" && constOf(b) === 0) return TRUE
  }
  const operation: Operation = operations[op]
  if (args.every((v) => v.kind === "literal")) return literal(operation.js(...args.map((v) => v.value)))
  // Share numeric expressions, but retain distinct Boolean guard occurrences.
  // A repeated source test still contributes its own control-flow edge.
  return operation.sort === "Float64" ? intern(op, operation.sort, args) : { kind: "op", sort: operation.sort, op, args }
}
/** A Boolean term is immutable and scoped by its input symbol identity.
 * Coalesce repeated guards and discard contradictory path partitions. */
export const all = (terms: readonly Term[]): Term => {
  if (terms.length < 2) return terms[0] ?? TRUE
  const polarity = new Map<Term, boolean>()
  let combined = TRUE
  for (const t of terms) {
    if (t.kind === "literal") {
      if (t.value === false) return FALSE
      continue
    }
    const negated = t.kind === "op" && t.op === "not"
    const key = negated ? t.args[0]! : t
    const seen = polarity.get(key)
    if (seen === negated) continue
    if (seen !== undefined) return FALSE
    polarity.set(key, negated)
    combined = term("and", combined, t)
  }
  return combined
}

export const knownGuard = (facts: readonly Term[], test: Term): boolean | undefined => {
  if (test.kind === "literal") return test.value === true
  const negated = test.kind === "op" && test.op === "not"
  const key = negated ? test.args[0] : test
  for (const t of facts) {
    if (t === key) return !negated
    if (t.kind === "op" && t.op === "not" && t.args[0] === key) return negated
  }
  if (test.kind === "op" && facts.length) return intervalGuard(facts, test)
  return undefined
}
export const any = (terms: readonly Term[]): Term => terms.reduce((a, b) => term("or", a, b), FALSE)
export const not = (t: Term): Term => term("not", t)
export const choose = (c: Term, a: Term, b: Term): Term => term(a.sort === "Bool" ? "chooseBool" : "chooseNum", c, a, b)
export const validIndex = (index: Term, length: Term): Term => all([term("ge", index, ZERO), term("lt", index, length), term("integer", index)])
export const validLength = (length: Term): Term => all([term("ge", length, ZERO), term("le", length, literal(0xffff_ffff)), term("integer", length)])

export const evalTerm = (t: Term, model: ReadonlyMap<string, Scalar>, memo = new Map<Term, Scalar | undefined>()): Scalar | undefined => {
  if (t.kind === "literal") return t.value
  if (t.kind === "symbol") return model.get(t.id)
  if (memo.has(t)) return memo.get(t)
  const first = evalTerm(t.args[0]!, model, memo)
  let result: Scalar | undefined
  if (t.op === "and" && first === false) result = false
  else if (t.op === "or" && first === true) result = true
  else if ((t.op === "or" || t.op === "and") && first === undefined) {
    const second = evalTerm(t.args[1]!, model, memo)
    if (t.op === "or" && second === true) result = true
    if (t.op === "and" && second === false) result = false
  } else if ((t.op === "chooseNum" || t.op === "chooseBool") && first !== undefined) {
    result = evalTerm(t.args[first ? 1 : 2]!, model, memo)
  } else {
    const args = t.args.map((a) => evalTerm(a, model, memo))
    result = args.every((a) => a !== undefined) ? (operations[t.op] as Operation).js(...args) : undefined
  }
  memo.set(t, result)
  return result
}

export type SymbolTerm = Extract<Term, { kind: "symbol" }>
export type FloatLogic = "QF_FP" | "QF_FPBV"
interface FloatEncoding {
  readonly script: (pins?: ReadonlyMap<string, Scalar>, model?: boolean) => string
  readonly symbols: ReadonlyMap<string, SymbolTerm>
  readonly refuteOnly: boolean
  readonly logic: FloatLogic
  readonly projectedWords: boolean
}
const sortName = (sort: Sort): string => (sort === "Bool" ? sort : floatSort)
export const smtLiteral = (v: Scalar): string => (typeof v === "boolean" ? String(v) : float64(v))

// The JavaScript operators first take the low 32 bits, shift inside that
// word and only then convert the result back to binary64. A 32-bit result
// converts exactly. Avoid constructing an intermediate FP product or quotient.
const wordShift = (op: Op, args: readonly Term[], a: string): string | undefined => {
  if (op !== "leftShift" && op !== "signedShift" && op !== "unsignedShift") return
  const scale = constOf(args[1])
  const count = typeof scale === "number" ? Math.log2(scale) : NaN
  if (!Number.isInteger(count) || count < 0 || count > 31) return
  const shift = op === "leftShift" ? "bvshl" : op === "signedShift" ? "bvashr" : "bvlshr"
  const conversion = op === "unsignedShift" ? "to_fp_unsigned" : "to_fp"
  return `((_ ${conversion} 11 53) RNE (${shift} ${lowWord(a)} (_ bv${count} 32)))`
}

// A bitwise result stays in its output word range. For a nonnegative input
// that cannot wrap, truncation and rounding down cannot increase the scaled
// input. This overapproximation can prove UNSAT without bit-blasting. A
// satisfying assignment to it never provides a concrete witness.
const projectedWord = (op: Op, args: readonly Term[], x: string, result: string): string[] | undefined => {
  if (op !== "int32" && op !== "leftShift" && op !== "signedShift" && op !== "unsignedShift") return
  const scale = op === "int32" ? 1 : constOf(args[1])
  if (typeof scale !== "number" || !Number.isInteger(Math.log2(scale)) || scale < 1 || scale > 2 ** 31) return
  const unsigned = op === "unsignedShift"
  const min = unsigned ? 0 : -(2 ** 31)
  const max = unsigned ? 2 ** 32 - 1 : 2 ** 31 - 1
  const within = (s: string, lo: number, hi: number) => `(and (fp.geq ${s} ${float64(lo)}) (fp.leq ${s} ${float64(hi)}))`
  const left = op === "leftShift"
  const scaled = scale === 1 ? x : `(fp.${left ? "mul" : "div"} RNE ${x} ${float64(scale)})`
  return [
    within(result, left ? min : Math.floor(min / scale), left ? max + 1 - scale : Math.floor(max / scale)),
    `(=> ${within(x, 0, left ? max / scale : max)} (fp.leq ${result} ${scaled}))`,
  ]
}

export const encodeTerms = (facts: readonly Term[], goal: Term, projectWords = false): FloatEncoding => {
  const symbols = new Map<string, SymbolTerm>()
  const known = new Map<Term, string>()
  const definitions: (string | ((pins?: ReadonlyMap<string, Scalar>) => string))[] = []
  const words: string[] = []
  const restrictions: string[] = []
  let refuteOnly = false
  let logic: FloatLogic = "QF_FP"
  const encode = (t: Term): string => {
    if (t.kind === "literal") return smtLiteral(t.value)
    if (t.kind === "symbol") {
      symbols.set(t.id, t)
      return t.id
    }
    const cached = known.get(t)
    if (cached !== undefined) return cached
    const operation: Operation = operations[t.op]
    refuteOnly ||= operation.refuteOnly === true
    const args = t.args.map(encode)
    const word = `projectedWord${words.length}`
    const projected = projectWords ? projectedWord(t.op, t.args, args[0]!, word) : undefined
    if (projected !== undefined) {
      words.push(`(declare-const ${word} ${floatSort})`)
      restrictions.push(...projected)
      known.set(t, word)
      return word
    }
    if (["mod", "int8", "int16", "uint8", "uint16", "uint32", "bitAnd", "bitOr", "bitXor", "int32", "leftShift", "signedShift", "unsignedShift"].includes(t.op)) logic = "QF_FPBV"
    const id = `v${definitions.length}`
    const define = (body: string) => `(define-fun ${id} () ${sortName(t.sort)} ${body})`
    if (t.op === "mod") {
      // Substitute only operands constrained by an asserted SMT equality.
      // Z3 can then simplify the exact significand arithmetic before bit
      // blasting. An unrestricted retry always uses the original terms.
      definitions.push((pins) => {
        const operand = (index: number) => {
          const value = t.args[index]!
          const n = value.kind === "symbol" ? pins?.get(value.id) : constOf(value)
          return typeof n === "number" ? n : args[index]!
        }
        const left = operand(0)
        return define(rem(typeof left === "number" ? smtLiteral(left) : left, operand(1)))
      })
    } else {
      definitions.push(define(wordShift(t.op, t.args, args[0]!) ?? operation.smt(...args)))
    }
    known.set(t, id)
    return id
  }
  const assumptions = facts.map(encode)
  const target = encode(goal)
  const prefix = [`(set-logic ${logic})`, ...[...symbols.values()].map((s) => `(declare-const ${s.id} ${sortName(s.sort)})`), ...words]
  const script = (pins?: ReadonlyMap<string, Scalar>, model = true) =>
    [
      ...prefix,
      ...definitions.map((d) => (typeof d === "string" ? d : d(pins))),
      ...restrictions.map((p) => `(assert ${p})`),
      ...assumptions.map((x) => `(assert ${x})`),
      "; @goal",
      `(assert ${target})`,
      ...[...(pins ?? [])].map(([id, v]) => `(assert (= ${id} ${smtLiteral(v)}))`),
      "(check-sat)",
      ...(model ? ["(get-model)"] : []),
    ].join("\n")
  return { script, symbols, refuteOnly, logic, projectedWords: words.length !== 0 }
}
