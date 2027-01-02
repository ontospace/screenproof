// A term records both its SMT semantics and the JavaScript operation used to replay a model.
export type Sort = "Bool" | "String" | "Float64" | "Int"
export type Scalar = boolean | string | number | bigint

export interface Origin {
  readonly key: string
  readonly file: string
  readonly line: number
  readonly kind: "browser" | "clock" | "random" | "locale" | "external"
  readonly label: string
  readonly differing?: boolean
}

export interface Constant {
  readonly kind: "constant"
  readonly sort: Sort
  readonly value: Scalar
}

export interface Variable {
  readonly kind: "variable"
  readonly sort: Sort
  readonly id: string
  readonly label: string
  readonly domain?: readonly Scalar[]
  readonly samples?: readonly Scalar[]
  readonly accepts?: (value: Scalar) => boolean
  readonly range?: readonly [number, number]
  readonly world?: "ssr" | "csr"
  readonly origin?: Origin
}

export interface Operation {
  readonly kind: "operation"
  readonly sort: Sort
  readonly code: string
  readonly args: readonly Term[]
  readonly evaluate: (...args: Scalar[]) => Scalar
}

export type Term = Constant | Variable | Operation

export class Terms {
  private readonly variables = new Map<string, Variable>()

  variable(sort: Sort, label: string, options: Pick<Variable, "world" | "origin" | "domain" | "range" | "samples" | "accepts"> = {}): Variable {
    const key = JSON.stringify([sort, label, options.world])
    const known = this.variables.get(key)
    if (known) return known
    const variable: Variable = { kind: "variable", sort, id: `v${this.variables.size}`, label, ...options }
    this.variables.set(key, variable)
    return variable
  }
}

export const literal = (value: Scalar): Constant => ({
  kind: "constant",
  sort: typeof value === "boolean" ? "Bool" : typeof value === "string" ? "String" : typeof value === "bigint" ? "Int" : "Float64",
  value,
})

export const TRUE = literal(true)
export const FALSE = literal(false)
export const ZERO = literal(0n)
export const ONE = literal(1n)

export const asConstant = (term: Term | undefined): Scalar | undefined => (term?.kind === "constant" ? term.value : undefined)
export const op = (sort: Sort, code: string, evaluate: Operation["evaluate"], ...args: Term[]): Term =>
  args.every((a) => a.kind === "constant") ? literal(evaluate(...args.map((a) => (a as Constant).value))) : { kind: "operation", sort, code, args, evaluate }

// Sources of this conversion are JavaScript safe-integer domains: Date.now,
// array lengths and indices, and UTF-16 string lengths.
export const representedInteger = (term: Term): Term | undefined => {
  if (term.kind === "operation" && term.code === "int_as_number") return term.args[0]
  if (term.kind === "constant" && typeof term.value === "number" && Number.isSafeInteger(term.value)) return literal(BigInt(term.value))
  return undefined
}

export const equal = (a: Term, b: Term): Term => {
  if (a.sort !== b.sort) return FALSE
  if (a === b && a.sort !== "Float64") return TRUE
  if (a.sort === "Float64") {
    const x = representedInteger(a)
    const y = representedInteger(b)
    if (x && y) return op("Bool", "=", (l, r) => l === r, x, y)
  }
  return op("Bool", a.sort === "Float64" ? "fp.eq" : "=", (l, r) => l === r, a, b)
}
export const not = (a: Term): Term => (a.kind === "operation" && a.code === "not" ? a.args[0]! : op("Bool", "not", (x) => !x, a))

export const and = (...terms: Term[]): Term => {
  const xs = terms.filter((t) => asConstant(t) !== true)
  if (xs.some((x) => asConstant(x) === false)) return FALSE
  return xs.length < 2 ? (xs[0] ?? TRUE) : op("Bool", "and", (...values) => values.every(Boolean), ...xs)
}
export const or = (...terms: Term[]): Term => {
  const xs = terms.filter((t) => asConstant(t) !== false)
  if (xs.some((x) => asConstant(x) === true)) return TRUE
  return xs.length < 2 ? (xs[0] ?? FALSE) : op("Bool", "or", (...values) => values.some(Boolean), ...xs)
}

export const ite = (condition: Term, yes: Term, no: Term): Term => {
  const known = asConstant(condition)
  if (known !== undefined) return known ? yes : no
  return yes === no ? yes : op(yes.sort, "ite", (b, a, c) => (b ? a : c), condition, yes, no)
}

export const integerSum = (...terms: Term[]): Term => {
  const xs = terms.filter((t) => asConstant(t) !== 0n)
  return xs.length < 2 ? (xs[0] ?? ZERO) : op("Int", "+", (...values) => values.reduce<bigint>((x, y) => x + (y as bigint), 0n), ...xs)
}
export const integerMultiply = (a: Term, b: Term): Term => {
  if (asConstant(a) === 0n || asConstant(b) === 0n) return ZERO
  if (asConstant(a) === 1n) return b
  if (asConstant(b) === 1n) return a
  return op("Int", "*", (x, y) => (x as bigint) * (y as bigint), a, b)
}
export const integerDifference = (a: Term, b: Term): Term => op("Int", "-", (x, y) => (x as bigint) - (y as bigint), a, b)
export const integerAtLeast = (a: Term, b: Term): Term => op("Bool", ">=", (x, y) => (x as bigint) >= (y as bigint), a, b)
export const integerGreater = (a: Term, b: Term): Term => op("Bool", ">", (x, y) => (x as bigint) > (y as bigint), a, b)

export const floatIsNaN = (value: Term): Term => op("Bool", "fp.isNaN", (v) => Number.isNaN(v), value)
export const objectIsNumber = (a: Term, b: Term): Term => (a === b ? TRUE : op("Bool", "=", Object.is, a, b))
const renderedInteger = (term: Term): Term | undefined => {
  const known = representedInteger(term)
  if (known) return known
  if (term.kind === "operation" && term.code === "fp.mul") {
    const [left, right] = term.args
    // The two possible signed zeros have the same rendered string.
    if ((asConstant(left) === 0 && right && representedInteger(right)) || (asConstant(right) === 0 && left && representedInteger(left))) return ZERO
  }
  return undefined
}
export const renderedNumberEqual = (a: Term, b: Term): Term => {
  if (a === b) return TRUE
  const x = renderedInteger(a)
  const y = renderedInteger(b)
  if (x && y) return equal(x, y)
  return or(equal(a, b), and(floatIsNaN(a), floatIsNaN(b)))
}

export const intToNumber = (t: Term): Term => op("Float64", "int_as_number", (v) => Number(v), t)
export const jsNumberToString = (t: Term): Term => op("String", "number_as_text", (value) => String(value), t)

export const appendText = (...terms: Term[]): Term => {
  const xs = terms.filter((t) => asConstant(t) !== "")
  return xs.length < 2 ? (xs[0] ?? literal("")) : op("String", "str.++", (...values) => values.join(""), ...xs)
}

export const textEqual = (a: Term, b: Term): Term => {
  const formatted = (t: Term): boolean => t.kind === "operation" && (t.code.startsWith("uf_format_") || t.code.startsWith("uf_date_iso_"))
  if ((asConstant(a) === "" && formatted(b)) || (asConstant(b) === "" && formatted(a))) return FALSE
  const leftNumber = a.kind === "operation" && a.code === "number_as_text" ? a.args[0] : undefined
  const rightNumber = b.kind === "operation" && b.code === "number_as_text" ? b.args[0] : undefined
  if (leftNumber && rightNumber) return renderedNumberEqual(leftNumber, rightNumber)
  const symbolic = leftNumber ?? rightNumber
  const known = asConstant(leftNumber ? b : a)
  if (symbolic && typeof known === "string") {
    const number = Number(known)
    return String(number) === known ? renderedNumberEqual(symbolic, literal(number)) : FALSE
  }
  return equal(a, b)
}

const encodeString = (value: string): string => {
  let encoded = '"'
  // SMT characters are encoded as individual UTF-16 units to retain JS string equality and concatenation.
  for (let i = 0; i < value.length; i++) {
    const code = value.charCodeAt(i)
    encoded += code >= 32 && code < 127 && code !== 34 && code !== 92 ? value.charAt(i) : `\\u{${code.toString(16)}}`
  }
  return encoded + '"'
}

export const encodeSort = (sort: Sort): string => (sort === "Float64" ? "(_ FloatingPoint 11 53)" : sort)
const encodeConstant = ({ value }: Constant): string => {
  if (typeof value === "string") return encodeString(value)
  if (typeof value === "number") {
    const bytes = new DataView(new ArrayBuffer(8))
    bytes.setFloat64(0, value, false)
    return `((_ to_fp 11 53) #x${bytes.getBigUint64(0, false).toString(16).padStart(16, "0")})`
  }
  if (typeof value === "bigint" && value < 0n) return `(- ${-value})`
  return String(value)
}

export const encode = (term: Term): string => {
  if (term.kind === "constant") return encodeConstant(term)
  if (term.kind === "variable") return term.id
  switch (term.code) {
    case "slice_index": {
      const [arg, size] = term.args
      const x = encode(arg!)
      const n = encode(size!)
      return `(ite (fp.isNaN ${x}) 0 (ite (fp.isInfinite ${x}) (ite (fp.isNegative ${x}) 0 ${n}) (let ((r (fp.to_real ${x}))) (let ((i (ite (< r 0) (- (to_int (- r))) (to_int r)))) (ite (< i 0) (ite (< (+ ${n} i) 0) 0 (+ ${n} i)) (ite (> i ${n}) ${n} i))))))`
    }
    case "int_as_number":
      return `((_ to_fp 11 53) RNE (to_real ${encode(term.args[0]!)}))`
    case "fp.add":
    case "fp.sub":
    case "fp.mul":
    case "fp.div":
      return `(${term.code} RNE ${term.args.map(encode).join(" ")})`
    default:
      return `(${term.code} ${term.args.map(encode).join(" ")})`
  }
}

// Compare lowered expressions without expanding shared subterms into
// SMT text. A render loop can share the prior guard on both sides of a
// conditional, so unfolding it just to compare two guards is exponential.
export const equalTerms = (a: Term, b: Term): boolean => {
  if (a === b) return true
  if (a.kind !== b.kind || a.sort !== b.sort) return false
  const seen = new Map<Operation, Set<Operation>>()
  const pairs: [Term, Term][] = [[a, b]]
  while (pairs.length) {
    const [left, right] = pairs.pop()!
    if (left === right) continue
    if (left.sort !== right.sort) return false
    if (left.kind === "constant") {
      if (right.kind !== "constant" || !Object.is(left.value, right.value)) return false
    } else if (left.kind === "variable") {
      // Variable IDs are local to a Terms instance. Two independent
      // executions may both allocate v0 for different source inputs.
      return false
    } else {
      if (right.kind !== "operation" || left.code !== right.code || left.args.length !== right.args.length) return false
      const prior = seen.get(left)
      if (prior?.has(right)) continue
      seen.set(left, (prior ?? new Set()).add(right))
      for (let i = left.args.length - 1; i >= 0; i--) pairs.push([left.args[i]!, right.args[i]!])
    }
  }
  return true
}

export const collectTerms = (roots: readonly Term[]): { readonly variables: readonly Variable[]; readonly operations: readonly Operation[] } => {
  const visited = new Set<Term>()
  const variables = new Map<string, Variable>()
  const operations: Operation[] = []
  const visit = (term: Term): void => {
    if (visited.has(term)) return
    visited.add(term)
    if (term.kind === "variable") variables.set(term.id, term)
    if (term.kind === "operation") {
      operations.push(term)
      term.args.forEach(visit)
    }
  }
  roots.forEach(visit)
  return { variables: [...variables.values()], operations }
}

export const evaluate = (term: Term, assignment: ReadonlyMap<string, Scalar>): Scalar | undefined => {
  if (term.kind === "constant") return term.value
  if (term.kind === "variable") return assignment.get(term.id)
  if (term.code === "ite") {
    const test = evaluate(term.args[0]!, assignment)
    if (test === undefined) return undefined
    return evaluate(term.args[test ? 1 : 2]!, assignment)
  }
  const values = term.args.map((arg) => evaluate(arg, assignment))
  if (values.includes(undefined)) return undefined
  try {
    return term.evaluate(...(values as Scalar[]))
  } catch {
    return undefined
  }
}

export const domainConditions = (variable: Variable): Term[] => {
  if (variable.domain) return [or(...variable.domain.map((value) => equal(variable, literal(value))))]
  if (!variable.range) return []
  const [min, max] = variable.range
  if (variable.sort === "Int") return [integerAtLeast(variable, literal(BigInt(min))), integerAtLeast(literal(BigInt(max)), variable)]
  return [
    op("Bool", "fp.leq", (a, b) => (a as number) <= (b as number), literal(min), variable),
    op("Bool", "fp.leq", (a, b) => (a as number) <= (b as number), variable, literal(max)),
  ]
}
