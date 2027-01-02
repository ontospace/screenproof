// A checked fast path for proofs over the exact-integer subset of Float64.
// Each numeric operation must preserve integers or have an explicit JS rounding model.
import { projectGuardedNumbers, squareLimit } from "./float-products"
import { constOf, literal, type Term } from "./float-terms"

type Symbol = Extract<Term, { kind: "symbol" }>
type Bounds = { readonly lo: number; readonly hi: number }
const MAX_EXACT = 2 ** 53
const FIRST_TIE = BigInt(MAX_EXACT) + 1n
const exact = ({ lo, hi }: Bounds): boolean => Number.isInteger(lo) && Number.isInteger(hi) && lo >= -MAX_EXACT && hi <= MAX_EXACT
const smtNumber = (n: number): string => (n < 0 ? `(- ${-n})` : String(n))
const interests = new Set(["ge", "gt", "le", "lt", "eq"])

const wordBounds = (t: Term): Bounds | undefined => {
  if (t.kind !== "op") return
  if (t.op === "int32") return { lo: -(2 ** 31), hi: 2 ** 31 - 1 }
  if (t.op !== "leftShift" && t.op !== "unsignedShift" && t.op !== "signedShift") return
  const scale = constOf(t.args[1])
  if (typeof scale !== "number" || !Number.isInteger(Math.log2(scale)) || scale < 1 || scale > 2 ** 31) return
  if (t.op === "leftShift") return { lo: -(2 ** 31), hi: 2 ** 31 - scale }
  if (t.op === "unsignedShift") return { lo: 0, hi: Math.floor((2 ** 32 - 1) / scale) }
  return { lo: Math.floor(-(2 ** 31) / scale), hi: Math.floor((2 ** 31 - 1) / scale) }
}

export const encodeIntegerFragment = (inputs: readonly Term[], targetTerm: Term) => {
  const projection = projectGuardedNumbers(inputs, targetTerm)
  const direct = encodeProjection(projection)
  if (direct || !projection.arithmeticGuard) return direct
  // A prior operation may round or overflow before a new integer guard.
  // Abstract its *result* under that guard. This drops equations, so a
  // satisfying assignment requires replay in the original Float64 model.
  return encodeProjection(projectGuardedNumbers(inputs, targetTerm, true))
}

const encodeProjection = ({
  facts,
  goal,
  changed,
}: ReturnType<typeof projectGuardedNumbers>): { readonly script: string; readonly exact: boolean; readonly logic: "QF_LIA" | "QF_NIA" } | undefined => {
  let nonlinear = false
  const known = new Map<string, { lo: number; hi: number; integral: boolean }>()
  const symbols = new Map<string, Symbol>()
  const comparisons: { a: Term; b: Term; op: string; ordered: boolean }[] = []
  const lookup = (id: string) => {
    const prev = known.get(id) ?? { lo: -Infinity, hi: Infinity, integral: false }
    if (!known.has(id)) known.set(id, prev)
    return prev
  }
  const visitedPremises = [new Set<Term>(), new Set<Term>()] as const
  const premises = (t: Term, negated = false): void => {
    if (t.kind !== "op") return
    const seen = visitedPremises[negated ? 1 : 0]
    if (seen.has(t)) return
    seen.add(t)
    const [a, b] = t.args
    if (t.op === "not") return premises(a!, !negated)
    if ((t.op === "and" && !negated) || (t.op === "or" && negated)) {
      for (const c of t.args) premises(c, negated)
    }
    if (!negated && a?.kind === "symbol" && a.sort === "Float64" && (t.op === "integer" || t.op === "safe")) {
      const entry = lookup(a.id)
      entry.integral = true
      if (t.op === "safe") {
        entry.lo = Math.max(entry.lo, Number.MIN_SAFE_INTEGER)
        entry.hi = Math.min(entry.hi, Number.MAX_SAFE_INTEGER)
      }
    }
    if (!negated && t.op === "safe" && a?.kind === "op" && a.op === "times") comparisons.push({ a, b: literal(Number.MAX_SAFE_INTEGER), op: "le", ordered: true })
    if (a !== undefined && b !== undefined && interests.has(t.op)) {
      const inverse: Readonly<Record<string, string>> = { ge: "lt", gt: "le", le: "gt", lt: "ge" }
      const op = negated ? inverse[t.op] : t.op
      if (op !== undefined) comparisons.push({ a, b, op, ordered: !negated })
    }
  }
  for (const fact of facts) premises(fact)

  const ranges = new Map<Term, Bounds | undefined>()
  const bounds = (t: Term): Bounds | undefined => {
    if (ranges.has(t)) return ranges.get(t)
    const found = computeBounds(t)
    ranges.set(t, found)
    return found
  }
  const computeBounds = (t: Term): Bounds | undefined => {
    if (t.kind === "symbol") {
      const proof = known.get(t.id)
      return proof?.integral && exact(proof) ? proof : undefined
    }
    if (t.kind === "literal") return typeof t.value === "number" && Number.isInteger(t.value) && Math.abs(t.value) <= MAX_EXACT ? { lo: t.value, hi: t.value } : undefined
    const word = wordBounds(t)
    if (word !== undefined) return word
    const [a, b, c] = t.args
    if (t.op === "chooseNum" && b !== undefined && c !== undefined) {
      const x = bounds(b),
        y = bounds(c)
      return x !== undefined && y !== undefined ? { lo: Math.min(x.lo, y.lo), hi: Math.max(x.hi, y.hi) } : undefined
    }
    if (a === undefined) return undefined
    if ((t.op === "floor" || t.op === "ceil" || t.op === "trunc") && a.kind === "op" && a.op === "divide") {
      const n = bounds(a.args[0]!)
      const d = constOf(a.args[1])
      if (n !== undefined && typeof d === "number" && d > 0 && Number.isInteger(Math.log2(d)) && d <= 2 ** 32) {
        const convert = t.op === "floor" ? Math.floor : t.op === "ceil" ? Math.ceil : Math.trunc
        return { lo: convert(n.lo / d), hi: convert(n.hi / d) }
      }
    }
    const x = bounds(a)
    const y = b !== undefined ? bounds(b) : undefined
    if (x === undefined) return undefined
    if (t.op === "neg") return { lo: -x.hi, hi: -x.lo }
    if (t.op === "abs") return { lo: 0, hi: Math.max(-x.lo, x.hi) }
    if (t.op === "trunc" || t.op === "floor" || t.op === "ceil" || t.op === "round") return x
    if (y === undefined) return undefined
    let range: Bounds | undefined
    switch (t.op) {
      case "plus":
      case "minus": {
        // Beyond the consecutive integers, ±(2^53 + 1) are halfway
        // between two binary64 values. Round-to-nearest-even maps them
        // back to ±2^53. BigInt distinguishes these ties from larger
        // results. The conversion below and the SMT clamp agree.
        const lo = BigInt(x.lo) + (t.op === "plus" ? BigInt(y.lo) : -BigInt(y.hi))
        const hi = BigInt(x.hi) + (t.op === "plus" ? BigInt(y.hi) : -BigInt(y.lo))
        if (lo < -FIRST_TIE || hi > FIRST_TIE) return undefined
        return { lo: Number(lo), hi: Number(hi) }
      }
      case "times": {
        if (!Number.isSafeInteger(x.lo) || !Number.isSafeInteger(x.hi) || !Number.isSafeInteger(y.lo) || !Number.isSafeInteger(y.hi)) return undefined
        const candidates = [x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi]
        // At the 2^53 boundary a mathematical result of 2^53+1 could round to 2^53.
        range = { lo: Math.min(...candidates), hi: Math.max(...candidates) }
        break
      }
      case "mod": {
        if (y.lo !== y.hi || y.lo <= 0) return undefined
        range = { lo: x.lo >= 0 ? 0 : 1 - y.lo, hi: x.hi <= 0 ? 0 : y.lo - 1 }
        break
      }
      case "min":
        range = { lo: Math.min(x.lo, y.lo), hi: Math.min(x.hi, y.hi) }
        break
      case "max":
        range = { lo: Math.max(x.lo, y.lo), hi: Math.max(x.hi, y.hi) }
        break
      default:
        return undefined
    }
    return range !== undefined && Number.isSafeInteger(range.lo) && Number.isSafeInteger(range.hi) ? range : undefined
  }

  const tighten = (a: Term, b: Term, op: string): void => {
    const bc = constOf(b)
    const range = typeof bc === "number" && Number.isFinite(bc) ? { lo: bc, hi: bc } : bounds(b)
    if (range === undefined) return
    // A negated comparison can include NaNs. Require integrality from a
    // positive premise and finite bounds on the other operand. For affine
    // guards the preimage must account for rounding at the binade boundary.
    if (a.kind === "op" && (a.op === "plus" || a.op === "minus")) {
      const [left, right] = a.args
      const offset = constOf(right)
      if (left?.kind !== "symbol" || typeof offset !== "number" || !Number.isFinite(offset)) return
      const x = lookup(left.id)
      if (!x.integral || !exact(x) || x.lo > x.hi) return
      const shift = a.op === "plus" ? offset : -offset
      // Binary64 addition is monotone in its first operand. Retain every
      // integer whose rounded sum can meet the comparison, including ties.
      const first = (test: (sum: number) => boolean) => {
        let low = BigInt(x.lo),
          high = BigInt(x.hi) + 1n
        while (low < high) {
          const mid = (low + high) >> 1n
          if (test(Number(mid) + shift)) high = mid
          else low = mid + 1n
        }
        return low
      }
      if (op === "le" || op === "lt" || op === "eq") x.hi = Number(first((v) => (op === "lt" ? v >= range.hi : v > range.hi)) - 1n)
      if (op === "ge" || op === "gt" || op === "eq") x.lo = Number(first((v) => (op === "gt" ? v > range.lo : v >= range.lo)))
      ranges.clear()
      return
    }
    if (a.kind !== "symbol" || a.sort !== "Float64") return
    const aInfo = lookup(a.id)
    if (!aInfo.integral) return
    const beforeLo = aInfo.lo
    const beforeHi = aInfo.hi
    if (op === "le" || op === "lt" || op === "eq") aInfo.hi = Math.min(aInfo.hi, op === "lt" ? Math.ceil(range.hi) - 1 : Math.floor(range.hi))
    if (op === "ge" || op === "gt" || op === "eq") aInfo.lo = Math.max(aInfo.lo, op === "gt" ? Math.floor(range.lo) + 1 : Math.ceil(range.lo))
    if (beforeLo !== aInfo.lo || beforeHi !== aInfo.hi) ranges.clear()
  }
  const flipped: Readonly<Record<string, string>> = { ge: "le", gt: "lt", le: "ge", lt: "gt", eq: "eq" }
  // If fl(i + p) < length and p is nonnegative or NaN, the ordered
  // comparison excludes NaN and monotonicity gives i < length. The same
  // inference would be invalid for !(fl(i + p) >= length).
  const nonnegative = new Set<Term>()
  const larger = new Map<Term, Term[]>()
  const rememberSign = (a: Term, b: Term, op: string) => {
    if (op !== "ge" && op !== "gt" && op !== "eq") return
    const c = constOf(b)
    if (typeof c === "number" && c >= 0) nonnegative.add(a)
    else {
      const list = larger.get(b)
      if (list) list.push(a)
      else larger.set(b, [a])
    }
  }
  for (const { a, b, op, ordered } of comparisons)
    if (ordered) {
      rememberSign(a, b, op)
      rememberSign(b, a, flipped[op]!)
    }
  // A cursor bounded below by zero also bounds its stride when the
  // guard says cursor < stride. Set iteration visits each new fact once.
  for (const term of nonnegative) for (const above of larger.get(term) ?? []) nonnegative.add(above)
  const nonnegativeOrNaN = (t: Term): boolean => {
    const c = constOf(t)
    if (typeof c === "number") return !(c < 0)
    if (nonnegative.has(t)) return true
    if (t.kind !== "op") return false
    if (t.op === "abs") return true
    if (t.op !== "times") return false
    return t.args.some((arg) => constOf(arg) === 0) || t.args.every((arg) => nonnegative.has(arg) || Number(constOf(arg)) >= 0)
  }
  const upper = (a: Term, b: Term, op: string) => {
    if (a.kind !== "op" || (op !== "lt" && op !== "le" && op !== "eq")) return
    if (a.op === "times") {
      const cap = bounds(b)?.hi
      const square = cap === undefined ? undefined : squareLimit(a, cap)
      if (square) {
        tighten(square.base, literal(-square.bound), "ge")
        tighten(square.base, literal(square.bound), "le")
      }
      return
    }
    if (a.op !== "plus") return
    const [x, y] = a.args
    const bound = op === "lt" ? "lt" : "le"
    if (nonnegativeOrNaN(x!)) tighten(y!, b, bound)
    if (nonnegativeOrNaN(y!)) tighten(x!, b, bound)
  }
  for (let i = 0; i < 3; i++) {
    for (const { a, b, op, ordered } of comparisons) {
      tighten(a, b, op)
      tighten(b, a, flipped[op]!)
      if (ordered) {
        upper(a, b, op)
        upper(b, a, flipped[op]!)
      }
    }
  }

  const cache = new Map<Term, string>()
  const abstractWords: { name: string; range: Bounds; scale: number }[] = []
  const signTests: string[] = []
  // Linear-size sharing is essential for versioned array writes. Repeating
  // an inlined length at every min/max operand grows exponentially.
  const definitions: string[] = []
  const define = (t: Term, body: string) => {
    const id = "iv" + definitions.length
    definitions.push(`(define-fun ${id} () ${t.sort === "Float64" ? "Int" : "Bool"} ${body})`)
    cache.set(t, id)
    return id
  }
  const encode = (t: Term): string | undefined => {
    if (t.kind === "literal") {
      if (typeof t.value === "boolean") return String(t.value)
      return bounds(t) === undefined ? undefined : smtNumber(t.value)
    }
    if (t.kind === "symbol") {
      if (t.sort === "Float64" && bounds(t) === undefined) return undefined
      symbols.set(t.id, t)
      return t.id
    }
    const cached = cache.get(t)
    if (cached !== undefined) return cached
    const [a, b] = t.args
    if (a === undefined) return undefined
    if (t.sort === "Float64" && bounds(t) === undefined) return undefined
    let text: string | undefined
    if ((t.op === "floor" || t.op === "ceil" || t.op === "trunc") && a.kind === "op" && a.op === "divide") {
      const numerator = encode(a.args[0]!)
      const divisor = encode(a.args[1]!)
      if (numerator === undefined || divisor === undefined) return undefined
      const lower = `(div ${numerator} ${divisor})`
      const upper = `(- (div (- ${numerator}) ${divisor}))`
      const converted = t.op === "floor" ? lower : t.op === "ceil" ? upper : `(ite (>= ${numerator} 0) ${lower} ${upper})`
      return define(t, converted)
    }
    const args = t.args.map(encode)
    if (!args.every((c): c is string => c !== undefined)) {
      const range = wordBounds(t)
      if (range === undefined) return undefined
      // A bitwise result is an integer even when ToInt32 on its input
      // cannot be projected into LIA. Model every possible output value;
      // left shifts additionally guarantee the low bits are zero.
      const name = "word" + abstractWords.length
      abstractWords.push({ name, range, scale: t.op === "leftShift" ? Number(constOf(b)) : 1 })
      cache.set(t, name)
      return name
    }
    const [x, y, z] = args
    switch (t.op) {
      case "plus":
      case "minus": {
        const range = bounds(t)!
        const sum = `(${t.op === "plus" ? "+" : "-"} ${x} ${y})`
        text = sum
        if (range.hi === MAX_EXACT) text = `(ite (> ${sum} ${MAX_EXACT}) ${MAX_EXACT} ${text})`
        if (range.lo === -MAX_EXACT) text = `(ite (< ${sum} (- ${MAX_EXACT})) (- ${MAX_EXACT}) ${text})`
        break
      }
      case "times": {
        // bounds(t) checked every endpoint of this bilinear product.
        // Both operands and every rounded result are exact integers.
        if (constOf(a) === undefined && constOf(b) === undefined) nonlinear = true
        text = `(* ${x} ${y})`
        break
      }
      case "int32":
        text = `(- (mod (+ ${x} 2147483648) 4294967296) 2147483648)`
        break
      case "unsignedShift":
        text = `(div (mod ${x} 4294967296) ${y})`
        break
      case "signedShift":
        text = `(div (- (mod (+ ${x} 2147483648) 4294967296) 2147483648) ${y})`
        break
      case "leftShift":
        text = `(- (mod (+ (* ${x} ${y}) 2147483648) 4294967296) 2147483648)`
        break
      case "mod":
        text = `(ite (>= ${x} 0) (mod ${x} ${y}) (- (mod (- ${x}) ${y})))`
        break
      case "lt":
        text = `(< ${x} ${y})`
        break
      case "le":
        text = `(<= ${x} ${y})`
        break
      case "gt":
        text = `(> ${x} ${y})`
        break
      case "ge":
        text = `(>= ${x} ${y})`
        break
      case "same": {
        if (a.sort !== "Float64") {
          text = `(= ${x} ${y})`
          break
        }
        // Forget only the sign of zero. A fresh, unconstrained sign
        // agreement at every comparison includes both IEEE outcomes,
        // even under negation. Only UNSAT transfers to the concrete model.
        const sign = `signAgree${signTests.length}`
        signTests.push(sign)
        text = `(and (= ${x} ${y}) (or (distinct ${x} 0) ${sign}))`
        break
      }
      case "eq":
        text = `(= ${x} ${y})`
        break
      case "zero":
        text = `(= ${x} 0)`
        break
      case "truth":
        text = `(distinct ${x} 0)`
        break
      case "neg":
        text = `(- ${x})`
        break
      case "not":
        text = `(not ${x})`
        break
      case "and":
        text = `(and ${x} ${y})`
        break
      case "or":
        text = `(or ${x} ${y})`
        break
      case "nan":
      case "infinite":
        text = "false"
        break
      case "finite":
      case "integer":
        text = "true"
        break
      case "safe":
        text = `(and (<= ${smtNumber(Number.MIN_SAFE_INTEGER)} ${x}) (<= ${x} ${Number.MAX_SAFE_INTEGER}))`
        break
      case "max":
        text = `(ite (>= ${x} ${y}) ${x} ${y})`
        break
      case "min":
        text = `(ite (<= ${x} ${y}) ${x} ${y})`
        break
      case "abs":
        text = `(ite (>= ${x} 0) ${x} (- ${x}))`
        break
      case "floor":
      case "ceil":
      case "round":
      case "trunc":
        text = x
        break
      case "chooseNum":
      case "chooseBool":
        text = `(ite ${x} ${y} ${z})`
        break
      default:
        return undefined
    }
    return text === undefined ? undefined : define(t, text)
  }
  const seen = new Set<Term>()
  const atoms: Term[] = []
  const split = (t: Term): void => {
    if (seen.has(t)) return
    seen.add(t)
    if (t.kind === "op" && t.op === "and") {
      for (const child of t.args) split(child)
    } else atoms.push(t)
  }
  for (const fact of facts) split(fact)
  const allAssumptions = atoms.map(encode)
  const assumptions = allAssumptions.filter((a): a is string => a !== undefined)
  const target = encode(goal)
  if (target === undefined || (symbols.size === 0 && abstractWords.length === 0)) return undefined
  const constraints = [...symbols.values()].flatMap((s) => {
    if (s.sort !== "Float64") return []
    const interval = known.get(s.id)!
    return [`(assert (<= ${smtNumber(interval.lo)} ${s.id}))`, `(assert (<= ${s.id} ${smtNumber(interval.hi)}))`]
  })
  const logic = nonlinear ? "QF_NIA" : "QF_LIA"
  const script = [
    `(set-logic ${logic})`,
    ...[...symbols.values()].map((s) => `(declare-const ${s.id} ${s.sort === "Float64" ? "Int" : "Bool"})`),
    ...signTests.map((name) => `(declare-const ${name} Bool)`),
    ...abstractWords.map(({ name }) => `(declare-const ${name} Int)`),
    ...definitions,
    ...constraints,
    ...abstractWords.flatMap(({ name, range, scale }) => [
      `(assert (and (<= ${smtNumber(range.lo)} ${name}) (<= ${name} ${smtNumber(range.hi)})))`,
      ...(scale === 1 ? [] : [`(assert (= (mod ${name} ${scale}) 0))`]),
    ]),
    ...assumptions.map((a) => `(assert ${a})`),
    "; @goal",
    `(assert ${target})`,
    "(check-sat)",
  ].join("\n")
  return { script, logic, exact: !changed && abstractWords.length === 0 && signTests.length === 0 && assumptions.length === allAssumptions.length }
}
