import type { IrBinOp, IrExpr } from "./types"
import { addAffine, affineKey, affineRange, constant, symbol, type Affine, type Range } from "./utf16-affine"

export interface IndexDomainOptions {
  readonly stringBindings?: ReadonlySet<string>
  readonly callRange?: (call: Extract<IrExpr, { kind: "call" }>, caller: Facts) => Range | undefined
  readonly ignoreLoopContracts?: true
}

export interface Facts {
  readonly options: IndexDomainOptions
  readonly ranges: ReadonlyMap<string, Range>
  readonly payloads: ReadonlyMap<string, Range>
  readonly definitions: ReadonlyMap<string, Affine>
  readonly comparisons: ReadonlyMap<string, Affine>
}
export type Reachable = Facts | undefined

const MAX = BigInt(Number.MAX_SAFE_INTEGER)
const MAX_EXACT = MAX + 1n
export const SAFE: Range = [-MAX, MAX]
export const EXACT: Range = [-MAX_EXACT, MAX_EXACT]
export const LENGTH: Range = [0n, MAX]
const CODE_UNIT: Range = [0n, 65535n]
const min = (a: bigint, b: bigint): bigint => (a < b ? a : b)
const max = (a: bigint, b: bigint): bigint => (a > b ? a : b)
const exact = (low: bigint, high: bigint): Range | undefined => (low >= -MAX_EXACT && high <= MAX_EXACT ? [low, high] : undefined)
const union = (a: Range, b: Range): Range => [min(a[0], b[0]), max(a[1], b[1])]

export const emptyFacts = (options: IndexDomainOptions): Facts => ({
  options,
  ranges: new Map(),
  payloads: new Map(),
  definitions: new Map(),
  comparisons: new Map(),
})

const merge = <T>(left: ReadonlyMap<string, T>, right: ReadonlyMap<string, T>, combine: (a: T, b: T) => T | undefined): ReadonlyMap<string, T> => {
  const merged = new Map<string, T>()
  for (const [key, a] of left) {
    const b = right.get(key)
    const value = b === undefined ? undefined : combine(a, b)
    if (value !== undefined) merged.set(key, value)
  }
  return merged
}

export const join = (left: Reachable, right: Reachable): Reachable => {
  if (left === undefined || right === undefined) return left ?? right
  return {
    options: left.options,
    ranges: merge(left.ranges, right.ranges, union),
    payloads: merge(left.payloads, right.payloads, union),
    definitions: merge(left.definitions, right.definitions, (a, b) => (a.constant === b.constant && affineKey(a) === affineKey(b) ? a : undefined)),
    comparisons: merge(left.comparisons, right.comparisons, (a, b) => (a.constant < b.constant ? a : b)),
  }
}

const lengthKey = (name: string): string => `length:${name}`
const dependsOn = (form: Affine, name: string): boolean => form.terms.has(name) || form.terms.has(lengthKey(name))

const replace = <T>(map: ReadonlyMap<string, T>, key: string, value: T | undefined): ReadonlyMap<string, T> => {
  if (value === undefined && !map.has(key)) return map
  const next = new Map(map)
  if (value === undefined) next.delete(key)
  else next.set(key, value)
  return next
}

export const forget = (env: Facts, names: ReadonlySet<string>): Facts => {
  const keep = (form: Affine): boolean => ![...names].some((name) => dependsOn(form, name))
  return {
    ...env,
    ranges: new Map([...env.ranges].filter(([key]) => !names.has(key))),
    payloads: new Map([...env.payloads].filter(([key]) => !names.has(key))),
    definitions: new Map([...env.definitions].filter(([key, form]) => !names.has(key) && keep(form))),
    comparisons: new Map([...env.comparisons].filter(([, form]) => keep(form))),
  }
}

export const setRange = (env: Facts, key: string, value: Range | undefined): Facts => ({ ...env, ranges: replace(env.ranges, key, value) })
export const setPayload = (env: Facts, key: string, value: Range | undefined): Facts => ({ ...env, payloads: replace(env.payloads, key, value) })

export const bindValue = (env: Facts, name: string, value?: IrExpr): Facts => {
  const v = value === undefined ? undefined : numeric(value, env)
  const payload = value === undefined ? undefined : payloadOf(value, env)
  const next = forget(env, new Set([name]))
  return {
    ...setRange(next, name, v?.range),
    payloads: replace(next.payloads, name, payload),
    definitions: replace(next.definitions, name, v?.affine !== undefined && !dependsOn(v.affine, name) ? v.affine : undefined),
  }
}

const exprKey = (e: IrExpr): string | undefined => {
  if (e.kind === "var") return e.name
  if (e.kind === "result") return "\\result"
  return undefined
}

interface Numeric {
  readonly range: Range
  readonly affine?: Affine
}

const interval = (range: Range): Numeric => ({ range })
const atomRange = (env: Facts, key: string): Range => env.ranges.get(key) ?? (key.startsWith("length:") ? LENGTH : EXACT)
const projectRange = (form: Affine, env: Facts): Range => affineRange(form, (key) => atomRange(env, key), [...env.comparisons.values()])
const narrow = (a: Range, b: Range): Range => {
  const lo = max(a[0], b[0]),
    hi = min(a[1], b[1])
  return lo <= hi ? [lo, hi] : a
}
const observed = (form: Affine | undefined, baseline: Range, env: Facts): Numeric =>
  form === undefined ? interval(baseline) : { range: narrow(baseline, projectRange(form, env)), affine: form }

const exactBinary = (left: Numeric, right: Numeric, scale: bigint, env: Facts): Numeric | undefined => {
  const [a, b] = [left.range, right.range]
  const fromIntervals: Range = scale > 0n ? [a[0] + b[0], a[1] + b[1]] : [a[0] - b[1], a[1] - b[0]]
  const form = left.affine === undefined || right.affine === undefined ? undefined : addAffine(left.affine, right.affine, scale)
  const candidate = observed(form, fromIntervals, env)
  return exact(...candidate.range) === undefined ? undefined : candidate
}

const arithmetic = (op: IrBinOp, a: Numeric, b: Numeric, env: Facts): Numeric | undefined => {
  if (op === "+" || op === "-") return exactBinary(a, b, op === "+" ? 1n : -1n, env)
  const [l, r] = [a.range, b.range]
  if (op === "*") {
    const products = [l[0] * r[0], l[0] * r[1], l[1] * r[0], l[1] * r[1]]
    const range = exact(products.reduce(min), products.reduce(max))
    return range === undefined ? undefined : interval(range)
  }
  if (op === "%" && (r[0] > 0n || r[1] < 0n)) {
    const remainder = max(r[1], -r[0]) - 1n
    return interval([l[0] >= 0n ? 0n : -remainder, l[1] <= 0n ? 0n : remainder])
  }
  return undefined
}

const length = (target: IrExpr, env: Facts): Numeric => {
  if (target.kind === "string") {
    const value = BigInt(target.value.length)
    return { range: [value, value], affine: constant(value) }
  }
  const key = exprKey(target)
  const form = key !== undefined && env.options.stringBindings?.has(key) ? symbol(lengthKey(key)) : undefined
  return observed(form, LENGTH, env)
}

/** A tagged Number contains either NaN or an integer in this range.
 * The caller must still check the tag before using an exact projection.
 */
const payloadOf = (e: IrExpr, env: Facts): Range | undefined => {
  const key = exprKey(e)
  if (key !== undefined) return env.payloads.get(key)
  if (e.kind !== "call") return undefined
  if (e.name === "SpUtf16CharCodeAt") return CODE_UNIT
  if (e.name === "SpUtf16NumberFromInt") return rangeOf(e.args[0]!, env)
  if (e.name === "SpUtf16NumberAdd" || e.name === "SpUtf16NumberSub") {
    const a = payloadOf(e.args[0]!, env)
    const b = payloadOf(e.args[1]!, env)
    // The prelude checks the safe-integer bound on the actual arithmetic.
    if (a !== undefined && b !== undefined) {
      const computed = exactBinary(interval(a), interval(b), e.name === "SpUtf16NumberAdd" ? 1n : -1n, env)
      return computed === undefined ? SAFE : narrow(computed.range, SAFE)
    }
  }
  return undefined
}

const intrinsicNumber = (e: Extract<IrExpr, { kind: "call" }>, env: Facts): Numeric | undefined => {
  if (e.name === "SpUtf16IndexInput") return numeric(e.args[0]!, env)
  if (e.name === "SpUtf16Exact" || e.name === "SpUtf16IndexFromNumber" || e.name === "SpUtf16KeyFromNumber") {
    const payload = payloadOf(e.args[0]!, env)
    if (payload === undefined) return undefined
    if (e.name === "SpUtf16Exact") return interval(payload)
    return interval(union(payload, e.name === "SpUtf16IndexFromNumber" ? [0n, 0n] : [-1n, -1n]))
  }
  if (e.name === "StrIndexOf" || e.name === "StrIndexOfClamp" || e.name === "StrLastIndexOf" || e.name === "StrLastIndexOfClamp") {
    const [text, needle] = e.args
    const available = text === undefined ? MAX : length(text, env).range[1]
    const width = needle === undefined ? 0n : length(needle, env).range[0]
    return interval([-1n, max(-1n, available - width)])
  }
  if ((e.name === "MathMin" || e.name === "MathMax") && e.args.length === 2) {
    const a = rangeOf(e.args[0]!, env)
    const b = rangeOf(e.args[1]!, env)
    if (a !== undefined && b !== undefined) {
      const combine = e.name === "MathMin" ? min : max
      return interval([combine(a[0], b[0]), combine(a[1], b[1])])
    }
  }
  const inferred = env.options.callRange?.(e, env)
  return inferred === undefined ? undefined : interval(inferred)
}

const numeric = (e: IrExpr, env: Facts): Numeric | undefined => {
  switch (e.kind) {
    case "var":
    case "result": {
      const key = exprKey(e)!
      const range = env.ranges.get(key)
      return range === undefined ? undefined : observed(env.definitions.get(key) ?? symbol(key), range, env)
    }
    case "int":
    case "real": {
      if ((e.kind === "int" && e.raw !== undefined) || !Number.isInteger(e.value) || Math.abs(e.value) > Number(MAX_EXACT)) return undefined
      const value = BigInt(e.value)
      return { range: [value, value], affine: constant(value) }
    }
    case "len":
      return length(e.target, env)
    case "unop": {
      const v = numeric(e.expr, env)
      return e.op === "-" && v !== undefined ? exactBinary({ range: [0n, 0n], affine: constant(0n) }, v, -1n, env) : undefined
    }
    case "ternary": {
      const yes = refine(env, e.cond, true, false, true)
      const no = refine(env, e.cond, false, false, true)
      if (yes === undefined) return no === undefined ? undefined : numeric(e.elseExpr, no)
      if (no === undefined) return numeric(e.thenExpr, yes)
      const a = numeric(e.thenExpr, yes)
      const b = numeric(e.elseExpr, no)
      return a === undefined || b === undefined ? undefined : interval(union(a.range, b.range))
    }
    case "let": {
      const scope = bindValue(env, e.name, e.value)
      // The body's affine form may mention the local binder, which cannot
      // be substituted outside this expression.
      const body = numeric(e.body, scope)
      return body === undefined ? undefined : interval(body.range)
    }
    case "binop": {
      const a = numeric(e.left, env)
      const b = numeric(e.right, env)
      return a === undefined || b === undefined ? undefined : arithmetic(e.op, a, b, env)
    }
    case "call":
      return intrinsicNumber(e, env)
    default:
      return undefined
  }
}

export const rangeOf = (e: IrExpr, env: Facts): Range | undefined => numeric(e, env)?.range

const NEGATED: Readonly<Partial<Record<IrBinOp, IrBinOp>>> = { "<": ">=", ">": "<=", "<=": ">", ">=": "<", "==": "!=", "!=": "==" }
const FLIPPED: Readonly<Partial<Record<IrBinOp, IrBinOp>>> = { "<": ">", ">": "<", "<=": ">=", ">=": "<=" }

const indexWithOffset = (e: IrExpr, env: Facts): { readonly key: string; readonly offset: bigint } | undefined => {
  const key = exprKey(e)
  if (key !== undefined) return { key, offset: 0n }
  if (e.kind !== "binop" || (e.op !== "+" && e.op !== "-") || rangeOf(e, env) === undefined) return undefined
  const right = rangeOf(e.right, env)
  if (right === undefined || right[0] !== right[1]) return undefined
  const left = indexWithOffset(e.left, env)
  return left === undefined ? undefined : { key: left.key, offset: left.offset + (e.op === "+" ? right[0] : -right[0]) }
}

const refineBound = (env: Facts, lhs: IrExpr, op: IrBinOp, rhs: IrExpr, assumeDomain: boolean): Reachable => {
  const position = indexWithOffset(lhs, env)
  if (position === undefined) return env
  const { key, offset } = position
  const r = rangeOf(rhs, env)
  if (r === undefined) return env
  // Equality to a known integer implies integrality only for a strict
  // source comparison or a typed entry contract.
  const existing = env.ranges.get(key) ?? (assumeDomain && op === "==" ? EXACT : undefined)
  if (existing === undefined) return env
  let [low, high] = existing
  if (op === "<" || op === "<=" || op === "==") high = min(high, r[1] - offset - (op === "<" ? 1n : 0n))
  if (op === ">" || op === ">=" || op === "==") low = max(low, r[0] - offset + (op === ">" ? 1n : 0n))
  if (op === "!=" && low === high && r[0] === r[1] && low === r[0] - offset) return undefined
  return low <= high ? setRange(env, key, [low, high]) : undefined
}

const addComparison = (env: Facts, left: IrExpr, right: IrExpr, strict: boolean): Facts => {
  const a = numeric(left, env)?.affine,
    b = numeric(right, env)?.affine
  if (a === undefined || b === undefined) return env
  const difference = addAffine(a, b, -1n)
  if (difference.terms.size === 0 || difference.terms.size > 8) return env
  // For integer operands a < b is equivalent to a - b + 1 <= 0.
  const row = strict ? addAffine(difference, constant(1n)) : difference
  const key = affineKey(row)
  const prev = env.comparisons.get(key)
  if (prev !== undefined && prev.constant >= row.constant) return env
  if (prev === undefined && env.comparisons.size >= 32) return env
  return { ...env, comparisons: replace(env.comparisons, key, row) }
}

const compare = (input: Facts, left: IrExpr, op: IrBinOp, right: IrExpr, assumeDomain: boolean): Reachable => {
  const lhs = refineBound(input, left, op, right, assumeDomain)
  if (lhs === undefined) return undefined
  const bounded = refineBound(lhs, right, FLIPPED[op] ?? op, left, assumeDomain)
  if (bounded === undefined) return undefined
  if (op === "==" || op === "<" || op === "<=") {
    const compared = addComparison(bounded, left, right, op === "<")
    return op === "==" ? addComparison(compared, right, left, false) : compared
  }
  if (op === ">" || op === ">=") return addComparison(bounded, right, left, op === ">")
  return bounded
}

const refineFiniteCodeRead = (env: Reachable, e: IrExpr): Reachable => {
  if (env === undefined || e.kind !== "call" || e.name !== "SpUtf16CharCodeAt") return env
  const [text, pos] = e.args
  // A finite result implies that the index in this evaluation is in range.
  if (!text || pos?.kind !== "call" || pos.name !== "SpUtf16IndexInput" || pos.args[0] === undefined) return env
  const low = compare(env, pos.args[0], ">=", { kind: "int", value: 0 }, false)
  return low === undefined ? undefined : compare(low, pos.args[0], "<", { kind: "len", target: text }, false)
}

export const refine = (input: Reachable, e: IrExpr, truth: boolean, assumeDomain: boolean, tested = false): Reachable => {
  if (input === undefined) return undefined
  if (e.kind === "bool") return e.value === truth ? input : undefined
  if (e.kind === "unop" && e.op === "!") return refine(input, e.expr, !truth, assumeDomain, tested)
  if (e.kind === "call" && e.name === "IsSafeInt" && truth && e.args.length === 1) {
    const key = exprKey(e.args[0]!)
    if (key === undefined || (!assumeDomain && !tested && !input.ranges.has(key))) return input
    const bounds = input.ranges.get(key) ?? SAFE
    const [lo, hi] = [max(bounds[0], SAFE[0]), min(bounds[1], SAFE[1])]
    return lo <= hi ? setRange(input, key, [lo, hi]) : undefined
  }
  if (
    e.kind === "call" &&
    truth &&
    (e.name === "SpUtf16NumberIsFinite" || e.name === "SpUtf16NumberIsTruthy" || e.name === "SpUtf16NumberEq" || e.name === "SpUtf16NumberLe" || e.name === "SpUtf16NumberLt")
  )
    return e.args.reduce<Reachable>(refineFiniteCodeRead, input)
  if (e.kind !== "binop") return input
  if (e.op === "&&" || e.op === "||") {
    if ((e.op === "&&") === truth) return refine(refine(input, e.left, truth, assumeDomain, tested), e.right, truth, assumeDomain, tested)
    return join(refine(input, e.left, truth, assumeDomain, tested), refine(input, e.right, truth, assumeDomain, tested))
  }
  const op = truth ? e.op : NEGATED[e.op]
  if (op === undefined) return input
  // The negation of an ordered comparison also admits NaN unless both
  // operands are known integers.
  if (!truth && op !== "==" && op !== "!=" && (rangeOf(e.left, input) === undefined || rangeOf(e.right, input) === undefined)) return input
  return compare(input, e.left, op, e.right, assumeDomain || e.strict === true)
}
