import { constOf, literal, not, term, type Term } from "./auto-proof/float-terms"
import type { Atom, Binary, ReactiveFunction, Unary } from "./symbolic-reactive-program"
import { binary, unary } from "./symbolic-reactive-primitives"

export interface PathFrame {
  readonly id: number
  readonly parent?: PathFrame
}

export type PathValue =
  | { readonly kind: "scalar"; readonly term: Term }
  | { readonly kind: "literal"; readonly value: string | null | undefined }
  | { readonly kind: "event-target"; readonly id: number | string }
  | { readonly kind: "closure"; readonly token: number; readonly fn: ReactiveFunction; readonly frame: PathFrame }
  | { readonly kind: "record"; readonly id: number; readonly array: boolean; readonly fields: ReadonlyMap<string, PathValue> }
  | { readonly kind: "observable"; readonly id: number; readonly synchronous: boolean; readonly managed: boolean; readonly notifier?: number; readonly flatten?: RxPlan }
  | { readonly kind: "rx-operator"; readonly name: string; readonly args: readonly PathValue[] }
  | { readonly kind: "destroy-ref"; readonly id: number }
  | { readonly kind: "resource"; readonly id: number; readonly name: string }
  | { readonly kind: "controller" | "signal" | "response"; readonly id: number }
  | { readonly kind: "promise"; readonly value: PathValue; readonly controller?: number; readonly rejected?: true }
  | { readonly kind: "cleanup-argument" }
  | { readonly kind: "unknown"; readonly reason: string; readonly jsonRoot?: number; readonly truthTest?: Term; readonly stringId?: string }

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

export const truthy = (v: PathValue): Term | undefined => {
  if (v.kind === "scalar") return v.term.sort === "Bool" ? v.term : term("truth", v.term)
  if (v.kind === "literal") return literal(Boolean(v.value))
  return v.kind === "unknown" ? v.truthTest : literal(true)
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
      return undefined
    default:
      return "object"
  }
}

export const pathUnary = (op: Unary, x: PathValue): PathValue => {
  if (op === "void") return pathValue(undefined)
  if (op === "typeof") {
    const type = abstractTypeof(x)
    return type === undefined ? unknown("Unresolved typeof operand") : pathValue(type)
  }
  if (op === "!") {
    const pred = truthy(x)
    return pred === undefined ? unknown("Unresolved Boolean negation") : scalar(not(pred))
  }
  const v = constantValue(x)
  if (v !== undefined) return pathValue(unary(op, v.value))
  const num = abstractNumeric(x)
  if (num !== undefined && (op === "-" || op === "+")) return scalar(op === "-" ? term("neg", num) : num)
  return unknown(`Unsupported operand for ${op}`)
}

export const compareIdentity = (a: PathValue, b: PathValue, jsStrict: boolean): Term | undefined => {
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

export const pathBinary = (op: Binary, a: PathValue, b: PathValue): PathValue => {
  if (op === ",") return b
  const av = constantValue(a)
  const bv = constantValue(b)
  if (av !== undefined && bv !== undefined) return pathValue(binary(op, av.value, bv.value))
  if (op === "===" || op === "!==") {
    const equal = compareIdentity(a, b, true)
    return equal === undefined ? unknown("Unresolved equality") : scalar(op === "===" ? equal : not(equal))
  }
  if ((op === "==" || op === "!=") && (av?.value === null || bv?.value === null)) {
    const other = av?.value === null ? b : a
    if (other.kind === "unknown") return unknown("Unresolved nullish equality")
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

export const pathIntrinsic = (kind: string, args: readonly PathValue[]): PathValue => {
  const a = args[0] ?? pathValue(undefined)
  const b = args[1] ?? pathValue(undefined)
  if (kind === "Object.is") {
    const eq = compareIdentity(a, b, false)
    return eq !== undefined ? scalar(eq) : unknown("Unresolved Object.is operands")
  }
  if (kind === "Boolean") {
    const pred = truthy(a)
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
