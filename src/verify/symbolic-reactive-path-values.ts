import { all, any, constOf, literal, not, term, type Term } from "./auto-proof/float-terms"
import type { Atom, Binary, ReactiveFunction, Unary } from "./symbolic-reactive-program"
import { binary, unary } from "./symbolic-reactive-primitives"

export const TYPEOF_TAGS = ["undefined", "object", "boolean", "number", "string", "symbol", "bigint", "function"] as const
const TYPEOF_INDEX: Readonly<Record<string, number>> = {
  undefined: 0,
  object: 1,
  boolean: 2,
  number: 3,
  string: 4,
  symbol: 5,
  bigint: 6,
  function: 7,
}
const implies = (a: Term, b: Term): Term => any([not(a), b])
const iff = (a: Term, b: Term): Term => all([implies(a, b), implies(b, a)])

export interface ValueEnv {
  readonly symbols: Map<string, Term>
  readonly state?: { readonly facts: Term[]; readonly axiomKeys: Set<string> }
}

const envSymbol = (env: ValueEnv, id: string, sort: "Bool" | "Float64", label = id): Term => {
  const existing = env.symbols.get(id)
  if (existing !== undefined) return existing
  const t: Term = { kind: "symbol", id: `p${env.symbols.size}`, sort, label, input: true }
  env.symbols.set(id, t)
  return t
}

export const ensureValueAxioms = (env: ValueEnv, id: string, knownString = false): void => {
  const state = env.state
  if (state === undefined) return
  const needVal = !state.axiomKeys.has(`val:${id}`)
  const needStr = knownString && !state.axiomKeys.has(`str:${id}`)
  if (!needVal && !needStr) return
  const label = id.split(":").at(-1) ?? id
  const tag = envSymbol(env, `typeof:${id}`, "Float64", `typeof ${label}`)
  const isNull = envSymbol(env, `isNull:${id}`, "Bool", `${label} === null`)
  const isUndefined = envSymbol(env, `isUndefined:${id}`, "Bool", `${label} === undefined`)
  const nullish = envSymbol(env, `nullish:${id}`, "Bool", `${label} == null`)
  const isArray = envSymbol(env, `isArray:${id}`, "Bool", `Array.isArray(${label})`)
  const truth = envSymbol(env, `truth:${id}`, "Bool", `${label} is truthy`)
  if (needVal) {
    state.axiomKeys.add(`val:${id}`)
    state.facts.push(
      any(TYPEOF_TAGS.map((_, k) => term("same", tag, literal(k)))),
      iff(term("same", tag, literal(0)), isUndefined),
      implies(isNull, term("same", tag, literal(1))),
      iff(nullish, any([isNull, isUndefined])),
      implies(isArray, all([term("same", tag, literal(1)), not(nullish)])),
      implies(truth, not(nullish)),
      implies(isArray, truth),
      implies(all([term("same", tag, literal(1)), not(isNull)]), truth),
      implies(term("same", tag, literal(5)), truth),
      implies(term("same", tag, literal(7)), truth)
    )
  }
  if (needStr) {
    state.axiomKeys.add(`str:${id}`)
    state.facts.push(term("same", tag, literal(4)), not(nullish), not(isArray))
    const emptyKey = `lit:${id.length}:${id}:str:""`
    const emptySym = env.symbols.get(emptyKey)
    if (emptySym !== undefined && state.axiomKeys.has(emptyKey)) state.facts.push(iff(emptySym, not(truth)))
  }
}

const primitiveLiteralKey = (value: boolean | number | string): string => {
  if (typeof value === "boolean") return `bool:${value}`
  if (typeof value === "string") return `str:${JSON.stringify(value)}`
  return `num:${Object.is(value, -0) ? "-0" : Number.isNaN(value) ? "NaN" : String(value)}`
}

const litSameSymbol = (env: ValueEnv, id: string, value: boolean | number | string, knownString: boolean): Term => {
  ensureValueAxioms(env, id, knownString)
  const label = id.split(":").at(-1) ?? id
  const k = primitiveLiteralKey(value)
  const fullKey = `lit:${id.length}:${id}:${k}`
  const display = typeof value === "string" ? JSON.stringify(value) : Object.is(value, -0) ? "-0" : String(value)
  const sym = envSymbol(env, fullKey, "Bool", `${label} is ${display}`)
  const state = env.state
  if (state !== undefined && !state.axiomKeys.has(fullKey)) {
    const prefix = `lit:${id.length}:${id}:`
    for (const existing of state.axiomKeys) {
      if (!existing.startsWith(prefix)) continue
      const prev = env.symbols.get(existing)
      if (prev !== undefined) state.facts.push(not(all([sym, prev])))
    }
    state.axiomKeys.add(fullKey)
    const tag = envSymbol(env, `typeof:${id}`, "Float64", `typeof ${label}`)
    const truth = envSymbol(env, `truth:${id}`, "Bool", `${label} is truthy`)
    const tagIdx = typeof value === "boolean" ? 2 : typeof value === "number" ? 3 : 4
    state.facts.push(implies(sym, term("same", tag, literal(tagIdx))), implies(sym, value ? truth : not(truth)))
    if (value === "" && state.axiomKeys.has(`str:${id}`)) state.facts.push(iff(sym, not(truth)))
    if (typeof value === "boolean") state.facts.push(implies(term("same", tag, literal(2)), iff(value ? truth : not(truth), sym)))
  }
  return sym
}

export const valueNullish = (env: ValueEnv, id: string, knownString = false): Term => {
  ensureValueAxioms(env, id, knownString)
  return envSymbol(env, `nullish:${id}`, "Bool", `${id.split(":").at(-1) ?? id} == null`)
}

export interface PathFrame {
  readonly id: number
  readonly parent?: PathFrame
}

export type PathValue =
  | { readonly kind: "scalar"; readonly term: Term }
  | { readonly kind: "literal"; readonly value: string | null | undefined }
  | { readonly kind: "event-target"; readonly id: number | string }
  | { readonly kind: "closure"; readonly token: number; readonly fn: ReactiveFunction; readonly frame: PathFrame }
  | { readonly kind: "record"; readonly id: number; readonly array: boolean; readonly fields: ReadonlyMap<string, PathValue>; readonly mutableLength?: true }
  | { readonly kind: "observable"; readonly id: number; readonly synchronous: boolean; readonly managed: boolean; readonly notifier?: number; readonly flatten?: RxPlan }
  | { readonly kind: "rx-operator"; readonly name: string; readonly args: readonly PathValue[] }
  | { readonly kind: "destroy-ref"; readonly id: number }
  | { readonly kind: "resource"; readonly id: number; readonly name: string }
  | { readonly kind: "controller" | "signal" | "response"; readonly id: number }
  | { readonly kind: "promise"; readonly value: PathValue; readonly controller?: number; readonly rejected?: true }
  | { readonly kind: "prototype"; readonly name: "Object" | "Array" | "Function" | "String" | "Number" | "Boolean" }
  | { readonly kind: "cleanup-argument" }
  | {
      readonly kind: "unknown"
      readonly reason: string
      readonly jsonRoot?: number
      readonly truthTest?: Term
      readonly stringId?: string
      readonly valueId?: string
      readonly typeofOf?: string
      readonly typeofKnownString?: boolean
    }

export interface RxPlan {
  readonly op: "SwitchMap" | "MergeMap" | "ConcatMap" | "ExhaustMap"
  readonly project: Extract<PathValue, { kind: "closure" }>
  readonly limit?: number
}
export const pathValue = (v: Atom): PathValue => (typeof v === "number" || typeof v === "boolean" ? { kind: "scalar", term: literal(v) } : { kind: "literal", value: v })
export const scalar = (t: Term): PathValue => ({ kind: "scalar", term: t })
export const unknown = (reason: string): PathValue => ({ kind: "unknown", reason })

export const constantValue = (v: PathValue): { readonly value: Atom } | undefined => {
  if (v.kind === "literal") return v
  if (v.kind === "scalar") {
    const value = constOf(v.term)
    return value !== undefined ? { value } : undefined
  }
  return undefined
}

export const truthy = (v: PathValue, env?: ValueEnv): Term | undefined => {
  if (v.kind === "scalar") return v.term.sort === "Bool" ? v.term : term("truth", v.term)
  if (v.kind === "literal") return literal(Boolean(v.value))
  if (v.kind === "unknown") {
    if (v.typeofOf !== undefined) return literal(true)
    if (v.truthTest !== undefined) return v.truthTest
    if (env !== undefined && v.stringId !== undefined) {
      ensureValueAxioms(env, v.stringId, true)
      return envSymbol(env, `truth:${v.stringId}`, "Bool", `${v.stringId.split(":").at(-1) ?? v.stringId} is truthy`)
    }
    if (env !== undefined && v.valueId !== undefined) {
      ensureValueAxioms(env, v.valueId, false)
      return envSymbol(env, `truth:${v.valueId}`, "Bool", `${v.valueId.split(":").at(-1) ?? v.valueId} is truthy`)
    }
    return undefined
  }
  return literal(true)
}

const abstractNumeric = (v: PathValue): Term | undefined => {
  const c = constantValue(v)
  if (c !== undefined) return literal(Number(c.value))
  if (v.kind !== "scalar") return undefined
  return v.term.sort === "Float64" ? v.term : term("chooseNum", v.term, literal(1), literal(0))
}

const abstractTypeof = (v: PathValue): string | undefined => {
  switch (v.kind) {
    case "closure":
    case "cleanup-argument":
      return "function"
    case "literal":
      return typeof v.value
    case "scalar":
      return v.term.sort === "Float64" ? "number" : "boolean"
    case "unknown":
      return v.typeofOf !== undefined || v.stringId !== undefined ? "string" : undefined
    default:
      return "object"
  }
}

export const pathUnary = (op: Unary, x: PathValue, env?: ValueEnv): PathValue => {
  if (op === "void") return pathValue(undefined)
  if (op === "typeof") {
    const type = abstractTypeof(x)
    if (type !== undefined) return pathValue(type)
    if (x.kind === "unknown" && x.valueId !== undefined) {
      return { kind: "unknown", typeofOf: x.valueId, ...(x.stringId !== undefined ? { typeofKnownString: true } : {}), reason: "Symbolic typeof result" }
    }
    return unknown("Unresolved typeof operand")
  }
  if (op === "!") {
    const pred = truthy(x, env)
    return pred === undefined ? unknown("Unresolved Boolean negation") : scalar(not(pred))
  }
  const v = constantValue(x)
  if (v !== undefined) return pathValue(unary(op, v.value))
  const num = abstractNumeric(x)
  if (num !== undefined && (op === "-" || op === "+")) return scalar(op === "-" ? term("neg", num) : num)
  return unknown(`Unsupported operand for ${op}`)
}

export const compareIdentity = (a: PathValue, b: PathValue, jsStrict: boolean, env?: ValueEnv): Term | undefined => {
  if (a.kind === "prototype" && b.kind === "prototype") return literal(a.name === b.name)
  if (env !== undefined && a.kind === "unknown" && b.kind === "unknown" && a.typeofOf !== undefined && b.typeofOf !== undefined) {
    ensureValueAxioms(env, a.typeofOf, a.typeofKnownString)
    ensureValueAxioms(env, b.typeofOf, b.typeofKnownString)
    return term("same", envSymbol(env, `typeof:${a.typeofOf}`, "Float64"), envSymbol(env, `typeof:${b.typeofOf}`, "Float64"))
  }
  if (env !== undefined) {
    const typeofEq = (u: Extract<PathValue, { kind: "unknown" }>, other: PathValue): Term | undefined => {
      if (u.typeofOf === undefined) return undefined
      const c = constantValue(other)
      if (c === undefined) return undefined
      if (typeof c.value !== "string") return literal(false)
      const idx = TYPEOF_INDEX[c.value]
      if (idx === undefined) return literal(false)
      ensureValueAxioms(env, u.typeofOf, u.typeofKnownString)
      return term("same", envSymbol(env, `typeof:${u.typeofOf}`, "Float64", `typeof ${u.typeofOf.split(":").at(-1) ?? u.typeofOf}`), literal(idx))
    }
    const nullishLitEq = (u: Extract<PathValue, { kind: "unknown" }>, other: PathValue): Term | undefined => {
      if (other.kind !== "literal" || (other.value !== null && other.value !== undefined)) return undefined
      const id = u.valueId ?? u.stringId
      if (id === undefined) return undefined
      if (u.stringId !== undefined) return literal(false)
      ensureValueAxioms(env, id, false)
      return envSymbol(env, other.value === null ? `isNull:${id}` : `isUndefined:${id}`, "Bool")
    }
    const primLitEq = (u: Extract<PathValue, { kind: "unknown" }>, other: PathValue): Term | undefined => {
      if (env.state === undefined) return undefined
      const id = u.valueId ?? u.stringId
      if (id === undefined || u.typeofOf !== undefined) return undefined
      const c = constantValue(other)
      if (c === undefined || c.value === null || c.value === undefined) return undefined
      const isStr = u.stringId !== undefined
      if (isStr && typeof c.value !== "string") return literal(false)
      if (jsStrict && typeof c.value === "number" && Number.isNaN(c.value)) return literal(false)
      if (jsStrict && typeof c.value === "number" && c.value === 0) return any([litSameSymbol(env, id, 0, isStr), litSameSymbol(env, id, -0, isStr)])
      return litSameSymbol(env, id, c.value, isStr)
    }
    if (a.kind === "unknown") {
      const r = typeofEq(a, b) ?? nullishLitEq(a, b) ?? primLitEq(a, b)
      if (r !== undefined) return r
    }
    if (b.kind === "unknown") {
      const r = typeofEq(b, a) ?? nullishLitEq(b, a) ?? primLitEq(b, a)
      if (r !== undefined) return r
    }
  }
  if (a.kind === "unknown" || b.kind === "unknown") return undefined
  if (a.kind !== b.kind) return literal(false)
  if (a.kind === "scalar" && b.kind === "scalar") {
    if (a.term.sort !== b.term.sort) return literal(false)
    return term(jsStrict && a.term.sort === "Float64" ? "eq" : "same", a.term, b.term)
  }
  if (a.kind === "literal" && b.kind === "literal") return literal(Object.is(a.value, b.value))
  if ("id" in a && "id" in b) return literal(a.id === b.id)
  return literal(a === b)
}
const COMPARE = { "<": "lt", "<=": "le", ">": "gt", ">=": "ge" } as const
const ARITHMETIC = { "+": "plus", "-": "minus", "*": "times", "/": "divide", "%": "mod" } as const

export const pathBinary = (op: Binary, a: PathValue, b: PathValue, env?: ValueEnv): PathValue => {
  if (op === ",") return b
  const av = constantValue(a)
  const bv = constantValue(b)
  if (av !== undefined && bv !== undefined) return pathValue(binary(op, av.value, bv.value))
  if (op === "===" || op === "!==") {
    const equal = compareIdentity(a, b, true, env)
    return equal === undefined ? unknown("Unresolved equality") : scalar(op === "===" ? equal : not(equal))
  }
  if ((op === "==" || op === "!=") && (av?.value === null || bv?.value === null || av?.value === undefined || bv?.value === undefined)) {
    const other = av?.value == null ? b : a
    if (other.kind === "unknown") {
      const id = other.valueId ?? other.stringId
      if (env !== undefined && id !== undefined) {
        const eq = other.stringId !== undefined ? literal(false) : valueNullish(env, id, false)
        return scalar(op === "==" ? eq : not(eq))
      }
      return unknown("Unresolved nullish equality")
    }
    const equal = other.kind === "literal" && other.value == null
    return pathValue(op === "==" ? equal : !equal)
  }
  const x = abstractNumeric(a)
  const y = abstractNumeric(b)
  if (x === undefined || y === undefined) return unknown(`Unresolved operands for ${op}`)
  if (op === "==" || op === "!=") return scalar(op === "==" ? term("eq", x, y) : not(term("eq", x, y)))
  if (op in COMPARE) return scalar(term(COMPARE[op as keyof typeof COMPARE], x, y))
  if (op in ARITHMETIC) {
    if (op === "+" && (typeof av?.value === "string" || typeof bv?.value === "string")) return unknown("Symbolic string concatenation")
    return scalar(term(ARITHMETIC[op as keyof typeof ARITHMETIC], x, y))
  }
  return unknown(`Unsupported symbolic ${op}`)
}

export const pathIntrinsic = (kind: string, args: readonly PathValue[], env?: ValueEnv): PathValue => {
  const a = args[0] ?? pathValue(undefined)
  const b = args[1] ?? pathValue(undefined)
  if (kind === "Object.is") {
    const eq = compareIdentity(a, b, false, env)
    return eq !== undefined ? scalar(eq) : unknown("Unresolved Object.is operands")
  }
  if (kind === "Array.isArray") {
    if (a.kind === "record") return pathValue(a.array)
    if (a.kind === "unknown") {
      if (a.stringId !== undefined || a.typeofOf !== undefined) return pathValue(false)
      if (env !== undefined && a.valueId !== undefined) {
        ensureValueAxioms(env, a.valueId, false)
        return scalar(envSymbol(env, `isArray:${a.valueId}`, "Bool", `Array.isArray(${a.valueId.split(":").at(-1) ?? a.valueId})`))
      }
      return unknown("Unknown Array.isArray operand")
    }
    return pathValue(false)
  }
  if (kind === "Object.getPrototypeOf") {
    if (a.kind === "record") return { kind: "prototype", name: a.array ? "Array" : "Object" }
    if (a.kind === "closure" || a.kind === "cleanup-argument") return { kind: "prototype", name: "Function" }
    if (a.kind === "scalar") return { kind: "prototype", name: a.term.sort === "Float64" ? "Number" : "Boolean" }
    if (a.kind === "literal" && typeof a.value === "string") return { kind: "prototype", name: "String" }
    if (a.kind === "unknown" && a.stringId !== undefined) return { kind: "prototype", name: "String" }
    if (a.kind === "unknown" && a.typeofOf !== undefined) return { kind: "prototype", name: "String" }
    return unknown("Unmodeled Object.getPrototypeOf operand")
  }
  if (kind === "Boolean") {
    const pred = truthy(a, env)
    return pred !== undefined ? scalar(pred) : unknown("Unresolved Boolean operand")
  }
  if (kind === "String") {
    const value = constantValue(a)
    return args.length === 0 ? pathValue("") : value !== undefined ? pathValue(String(value.value)) : unknown("String conversion of symbolic value")
  }
  if (kind === "Number.isNaN" || kind === "Number.isFinite") {
    if (a.kind === "unknown") return unknown("Unknown numeric predicate operand")
    return a.kind === "scalar" && a.term.sort === "Float64" ? scalar(term(kind === "Number.isNaN" ? "nan" : "finite", a.term)) : pathValue(false)
  }
  if (kind === "Math.min" || kind === "Math.max") {
    let value = literal(kind === "Math.min" ? Infinity : -Infinity)
    for (const arg of args) {
      const num = abstractNumeric(arg)
      if (num === undefined) return unknown("Symbolic Math.min/max coercion")
      value = term(kind === "Math.min" ? "min" : "max", value, num)
    }
    return scalar(value)
  }
  if (args.length === 0 && kind === "Number") return pathValue(0)
  const num = abstractNumeric(a)
  if (num === undefined) return unknown(`Unknown numeric conversion for ${kind}`)
  return scalar(kind === "Math.abs" ? term("abs", num) : kind === "Math.round" ? term("round", num) : num)
}
