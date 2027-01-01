import { decodeFloat64Smt, emitRemainder, encodeFloat64Smt, FP_SORT, fpPredicate, fpUnary } from "../../../verify/ts-dafny/fp-numeric"

export type Scalar = number | boolean | bigint
export type Witness = ReadonlyMap<string, Scalar>
interface Input {
  readonly id: string
  readonly name: string
  readonly sort: "bool" | "number" | "integer"
  readonly textId?: string
  readonly stringLength?: boolean
  readonly text?: "Number" | "parseFloat" | "parseInt"
}
export interface Term<T extends Scalar> {
  readonly smt: string
  readonly eval: (inputs: Witness) => T
  readonly inputs: ReadonlyMap<string, Input>
  readonly literal?: T
  readonly dependencies: ReadonlySet<Num>
  readonly exactInteger?: bigint
  readonly relational?: boolean
  readonly lengthOf?: string
}
export type Num = Term<number>
export type Bool = Term<boolean>
export type Integer = Term<bigint>
export type Arithmetic = "+" | "-" | "*" | "/" | "%"
export type Comparison = "<" | "<=" | ">" | ">=" | "==" | "!="

const atom = (value: Scalar): string => {
  if (typeof value === "number") return encodeFloat64Smt(value)
  if (typeof value === "bigint" && value < 0n) return `(- ${-value})`
  return String(value)
}
export const constant = <T extends Scalar>(value: T): Term<T> => ({ smt: atom(value), eval: () => value, literal: value, inputs: new Map(), dependencies: new Set() })
export const inputTerm = <T extends Scalar>(input: Input): Term<T> => ({
  smt: input.id,
  inputs: new Map([[input.id, input]]),
  dependencies: new Set(),
  eval: (values) => (values.get(input.id) ?? (input.sort === "number" ? 0 : input.sort === "integer" ? 0n : false)) as T,
})
const booleans = { and: (a: boolean, b: boolean) => a && b, or: (a: boolean, b: boolean) => a || b, xor: (a: boolean, b: boolean) => a !== b }
const term = <T extends Scalar>(smt: string, evalTerm: (w: Witness) => T, args: readonly Term<Scalar>[]): Term<T> => {
  const inputs = new Map<string, Input>()
  const dependencies = new Set<Num>()
  for (const arg of args) {
    for (const [id, input] of arg.inputs) inputs.set(id, input)
    for (const dependency of arg.dependencies) dependencies.add(dependency)
  }
  const literal = inputs.size === 0 ? evalTerm(new Map()) : undefined
  return {
    smt: literal === undefined ? smt : atom(literal),
    inputs,
    dependencies,
    eval: evalTerm,
    ...(literal === undefined ? {} : { literal }),
    ...(args.some((arg) => arg.relational) ? { relational: true } : {}),
  }
}
export const not = (a: Bool): Bool => term(`(not ${a.smt})`, (w) => !a.eval(w), [a])
const logic = (op: keyof typeof booleans, a: Bool, b: Bool): Bool => {
  if (op === "and") {
    if (a.literal === true) return b
    if (b.literal === true || a.literal === false) return a
    if (b.literal === false) return b
  }
  if (op === "or") {
    if (a.literal === false) return b
    if (b.literal === false || a.literal === true) return a
    if (b.literal === true) return b
  }
  return term(`(${op} ${a.smt} ${b.smt})`, (w) => booleans[op](a.eval(w), b.eval(w)), [a, b])
}
export const and = (a: Bool, b: Bool): Bool => logic("and", a, b)
export const or = (a: Bool, b: Bool): Bool => logic("or", a, b)
export const xor = (a: Bool, b: Bool): Bool => logic("xor", a, b)
export const implies = (a: Bool, b: Bool): Bool => or(not(a), b)
export const all = (args: readonly Bool[]): Bool => args.reduce(and, constant<boolean>(true))
export const any = (args: readonly Bool[]): Bool => args.reduce(or, constant<boolean>(false))
export const choose = <T extends Scalar>(cond: Bool, yes: Term<T>, no: Term<T>): Term<T> =>
  cond.literal === undefined ? term(`(ite ${cond.smt} ${yes.smt} ${no.smt})`, (w) => (cond.eval(w) ? yes.eval(w) : no.eval(w)), [cond, yes, no]) : cond.literal ? yes : no

const arithmeticOps: Record<Exclude<Arithmetic, "%">, readonly [string, (x: number, y: number) => number]> = {
  "+": ["add", (x, y) => x + y],
  "-": ["sub", (x, y) => x - y],
  "*": ["mul", (x, y) => x * y],
  "/": ["div", (x, y) => x / y],
}
const comparisonOps: Record<Exclude<Comparison, "!=">, readonly [string, (x: number, y: number) => boolean]> = {
  "<": ["lt", (x, y) => x < y],
  "<=": ["leq", (x, y) => x <= y],
  ">": ["gt", (x, y) => x > y],
  ">=": ["geq", (x, y) => x >= y],
  "==": ["eq", (x, y) => x === y],
}
const withDeps = <T extends Scalar>(base: Term<T>, args: readonly Num[]): Term<T> => ({ ...base, dependencies: new Set([...base.dependencies, ...args]) })
const exactIntegerOf = (n: Num): bigint | undefined => n.exactInteger ?? (n.literal !== undefined && Number.isSafeInteger(n.literal) ? BigInt(n.literal) : undefined)
const trackInteger = (op: Arithmetic, a: Num, b: Num, result: Num): Num => {
  if (result.literal === undefined) return result
  const x = exactIntegerOf(a),
    y = exactIntegerOf(b)
  if (x === undefined || y === undefined) return result
  let exact: bigint | undefined
  if (op === "+") exact = x + y
  else if (op === "-") exact = x - y
  else if (op === "*") exact = x * y
  else if (y !== 0n && op === "%") exact = x % y
  else if (y !== 0n && x % y === 0n) exact = x / y
  return exact === undefined || (Number.isSafeInteger(result.literal) && BigInt(result.literal) === exact) ? result : { ...result, exactInteger: exact }
}
export const arithmetic = (op: Arithmetic, a: Num, b: Num): Num => {
  if (op === "%")
    return trackInteger(
      op,
      a,
      b,
      withDeps(
        term(emitRemainder(a.smt, b.literal ?? b.smt), (w) => a.eval(w) % b.eval(w), [a, b]),
        [a, b]
      )
    )
  const [smt, js] = arithmeticOps[op]
  return trackInteger(
    op,
    a,
    b,
    withDeps(
      term(`(fp.${smt} RNE ${a.smt} ${b.smt})`, (w) => js(a.eval(w), b.eval(w)), [a, b]),
      [a, b]
    )
  )
}
export const compare = (op: Comparison, a: Num, b: Num, isGuard = false): Bool => {
  if (op === "!=") return not(compare("==", a, b))
  const [smt, js] = comparisonOps[op]
  const base = term(`(fp.${smt} ${a.smt} ${b.smt})`, (w) => js(a.eval(w), b.eval(w)), [a, b])
  return isGuard ? { ...withDeps(base, [a, b]), relational: true } : base
}
export const negate = (x: Num): Num =>
  withDeps(
    term(`(fp.neg ${x.smt})`, (w) => -x.eval(w), [x]),
    [x]
  )
export const unary = (name: string, x: Num): Num | undefined => {
  const op = fpUnary[name]
  return op === undefined
    ? undefined
    : withDeps(
        term(op.smt(x.smt), (w) => op.js(x.eval(w)), [x]),
        [x]
      )
}
export const predicate = (name: string, x: Num): Bool | undefined => {
  const op = fpPredicate[name]
  return op === undefined ? undefined : term(op.smt(x.smt), (w) => op.js(x.eval(w)), [x])
}
export const isNaN = (x: Num): Bool => predicate("IsNaN", x)!
export const truthNumber = (x: Num): Bool => and(not(isNaN(x)), compare("!=", x, constant<number>(0)))
export const sign = (x: Num): Num =>
  choose(compare("<", x, constant<number>(0)), constant<number>(-1), choose(compare(">", x, constant<number>(0)), constant<number>(1), constant<number>(0)))

export const integerCompare = (op: Comparison, a: Integer, b: Integer): Bool => {
  if (op === "!=") return not(integerCompare("==", a, b))
  return term(
    `(${op === "==" ? "=" : op} ${a.smt} ${b.smt})`,
    (w) => {
      const x = a.eval(w),
        y = b.eval(w)
      if (op === "<") return x < y
      if (op === "<=") return x <= y
      if (op === ">") return x > y
      if (op === ">=") return x >= y
      return x === y
    },
    [a, b]
  )
}
export const integerArithmetic = (op: "+" | "-" | "*", a: Integer, b: Integer): Integer =>
  term(
    `(${op} ${a.smt} ${b.smt})`,
    (w) => {
      const x = a.eval(w),
        y = b.eval(w)
      return op === "+" ? x + y : op === "-" ? x - y : x * y
    },
    [a, b]
  )

export const within64BitInteger = (value: Integer): Bool =>
  and(integerCompare(">=", value, constant<bigint>(-(2n ** 63n))), integerCompare("<", value, constant<bigint>(2n ** 64n)))
export const converted64BitInteger = (value: Integer): Num => term(`((_ to_fp 11 53) RNE ((_ int2bv 65) ${value.smt}))`, (w) => Number(value.eval(w)), [value])
export const precise64BitInteger = (value: Integer): Bool => {
  // An integer in [2^k, 2^(k+1)) has binary64 spacing 2^(k-52).
  // The unknown here is the original integer, before any Number conversion.
  const bins = Array.from({ length: 11 }, (_, i) => {
    const k = BigInt(i + 53)
    return `(and (<= ${2n ** k} mag) (< mag ${2n ** (k + 1n)}) (= (mod mag ${2n ** (k - 52n)}) 0))`
  })
  return term(
    `(let ((mag (ite (< ${value.smt} 0) (- ${value.smt}) ${value.smt}))) (or (< mag ${2n ** 53n}) ${bins.join(" ")}))`,
    (w) => BigInt(Number(value.eval(w))) === value.eval(w),
    [value]
  )
}

export const inputDeclarations = (expr: Bool): string[] =>
  [...expr.inputs.values()].map((input) => `(declare-const ${input.id} ${input.sort === "number" ? FP_SORT : input.sort === "integer" ? "Int" : "Bool"})`)
export const inputConstraints = (expr: Bool): string[] => {
  const constraints: string[] = []
  for (const input of expr.inputs.values()) {
    if (input.stringLength) {
      const max = encodeFloat64Smt(Number.MAX_SAFE_INTEGER),
        zero = encodeFloat64Smt(0)
      constraints.push(`(assert (and (fp.geq ${input.id} ${zero}) (fp.leq ${input.id} ${max}) (fp.eq ${input.id} (fp.roundToIntegral RTZ ${input.id}))))`)
      const nonempty = [...expr.inputs.values()].find((other) => other.sort === "bool" && other.textId === input.textId)
      if (nonempty !== undefined) constraints.push(`(assert (= ${nonempty.id} (fp.gt ${input.id} ${zero})))`)
      const parsed = [...expr.inputs.values()].find((other) => other.text !== undefined && other.textId === input.textId)
      if (parsed !== undefined) constraints.push(`(assert (=> (fp.isZero ${input.id}) ${parsed.text === "Number" ? `(= ${parsed.id} ${zero})` : `(fp.isNaN ${parsed.id})`}))`)
      continue
    }
    if (input.text === undefined) continue
    if (input.text === "parseInt") constraints.push(`(assert (or (fp.isNaN ${input.id}) (fp.isInfinite ${input.id}) (fp.eq ${input.id} (fp.roundToIntegral RTZ ${input.id}))))`)
    const size = [...expr.inputs.values()].find((other) => other.sort === "bool" && other.textId === input.textId)
    if (size !== undefined) constraints.push(`(assert (=> (not ${size.id}) ${input.text === "Number" ? `(= ${input.id} (_ +zero 11 53))` : `(fp.isNaN ${input.id})`}))`)
  }
  return constraints
}

// Z3's get-value response is a list of pairs. Read balanced values so floats
// with separate sign/exponent/fraction and special constructors survive intact.
export const decodeWitness = (result: string | undefined, expr: Bool): Witness | undefined => {
  if (expr.inputs.size === 0) return new Map()
  if (result === undefined) return undefined
  const values = new Map<string, Scalar>()
  for (const id of expr.inputs.keys()) {
    const definition = `(define-fun ${id} ()`
    const bound = result.indexOf(definition)
    const index = result.indexOf(`(${id} `)
    let start: number
    if (bound >= 0) {
      const sort = expr.inputs.get(id)?.sort === "number" ? FP_SORT : expr.inputs.get(id)?.sort === "integer" ? "Int" : "Bool"
      const after = result.indexOf(sort, bound + definition.length)
      if (after < 0) return undefined
      start = after + sort.length
    } else if (index >= 0) start = index + id.length + 2
    else return undefined
    let end = start,
      depth = 0
    for (; end < result.length; end++) {
      const c = result[end]
      if (c === "(") depth++
      else if (c === ")") {
        if (depth === 0) break
        depth--
      }
    }
    const raw = result.slice(start, end).trim()
    let value: Scalar | undefined
    if (expr.inputs.get(id)?.sort === "integer") {
      try {
        value = raw.startsWith("(- ") && raw.endsWith(")") ? -BigInt(raw.slice(3, -1).trim()) : BigInt(raw)
      } catch {
        return undefined
      }
    } else value = decodeFloat64Smt(raw)
    if (value === undefined) return undefined
    values.set(id, value)
  }
  return values
}
export const printNumber = (value: number): number | string => (Object.is(value, -0) ? "-0" : Number.isFinite(value) ? value : String(value))
export const describeInputs = (expr: Bool, values: Witness): Record<string, string | boolean | number> =>
  Object.fromEntries(
    [...expr.inputs].flatMap(([id, input]) => {
      const value = values.get(id)
      if (input.stringLength || value === undefined) return []
      if (typeof value === "boolean" && input.textId !== undefined) {
        const numeric = [...expr.inputs.values()].find((other) => other.sort === "number" && other.textId === input.textId)
        return numeric === undefined ? [[input.name, value ? "a" : ""]] : []
      }
      if (typeof value === "number" && input.text !== undefined) {
        const size = [...expr.inputs.values()].find((other) => other.sort === "bool" && other.textId === input.textId)
        if (size !== undefined && values.get(size.id) === false) return [[input.name, ""]]
        const text =
          value === Infinity && input.text === "parseInt"
            ? "1" + "0".repeat(309)
            : value === -Infinity && input.text === "parseInt"
              ? "-1" + "0".repeat(309)
              : input.text === "parseInt" && Number.isFinite(value) && !Object.is(value, -0)
                ? String(BigInt(value))
                : String(printNumber(value))
        return [[input.name, text]]
      }
      return [[input.name, typeof value === "number" ? printNumber(value) : typeof value === "bigint" ? String(value) : value]]
    })
  )

// Validate lexical views of one source string together before publishing an
// SMT witness. A relaxed string relation can establish a proof on an
// overapproximation, but cannot produce a spurious concrete example.
export const replayInputs = (expr: Bool, values: Witness): Record<string, string | boolean | number> | undefined => {
  const result = new Map(Object.entries(describeInputs(expr, values)))
  for (const input of expr.inputs.values()) {
    if (input.textId === undefined) continue
    const actual = values.get(input.id)
    let text = result.get(input.name)
    if (input.stringLength && typeof actual === "number" && actual >= 0 && actual <= 320 && typeof text !== "string") {
      text = "a".repeat(actual)
      result.set(input.name, text)
    }
    if (typeof text !== "string") return undefined
    if (input.stringLength && text.length !== actual) return undefined
    if (input.sort === "bool" && Boolean(text) !== actual) return undefined
    if (input.text !== undefined) {
      const n = input.text === "Number" ? Number(text) : input.text === "parseInt" ? Number.parseInt(text, 10) : Number.parseFloat(text)
      if (!Object.is(n, actual)) return undefined
    }
  }
  return Object.fromEntries(result)
}
