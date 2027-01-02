import { concreteValue, nullish, OBJECT, textValue, UNDEF, value, type ExprFlow, type FloatModel, type FlowState, type Value } from "./float-model"
import { constOf } from "./float-terms"
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"
import type { Identifier } from "../../lang/ts"

export type JsPropertyKey = string | symbol
export const keyValue = (key: JsPropertyKey): Value => (typeof key === "symbol" ? value({ kind: "symbol", key }) : textValue(key))
export const nonNullSymbol = (item: Value): boolean => item.kind === "symbol" && constOf(nullish(item)) === false
const symbolCoercingOperators = new Set(["+", "-", "*", "/", "%", "**", ">", "<", ">=", "<=", "|", "&", "^", "<<", ">>", ">>>"])
export const rejectsSymbolOperands = (op: string, a: Value, b: Value): boolean => symbolCoercingOperators.has(op) && (nonNullSymbol(a) || nonNullSymbol(b))

const SYMBOL_CTOR = "@intrinsic:Symbol"
export const isSymbolGlobal = async (m: FloatModel, node: Identifier): Promise<boolean> => {
  if (node.text !== "Symbol") return false
  const binding = await m.prog.checker.getSymbolAtLocation(node)
  return binding === undefined || Boolean(binding.declarations?.length && binding.declarations.every((d) => d.getSourceFile().fileName === SYNTHETIC_LIB_PATH))
}
const wellKnown = new Map<JsPropertyKey, symbol>(
  [
    "asyncIterator",
    "asyncDispose",
    "dispose",
    "hasInstance",
    "isConcatSpreadable",
    "iterator",
    "match",
    "matchAll",
    "replace",
    "search",
    "species",
    "split",
    "toPrimitive",
    "toStringTag",
    "unscopables",
  ].flatMap((name) => {
    const key: unknown = Reflect.get(Symbol, name)
    return typeof key === "symbol" ? [[name, key] as const] : []
  })
)
export const symbolProperty = (name: JsPropertyKey): Value | undefined => {
  const key = wellKnown.get(name)
  return key === undefined ? undefined : keyValue(key)
}
export const symbolReadOnly = (name: JsPropertyKey): boolean => name === "name" || name === "length" || name === "prototype" || wellKnown.has(name)
export const symbolConstructorId = (s: FlowState): number | undefined => {
  const ctor = s.cells.get(SYMBOL_CTOR)
  return ctor?.kind === "ref" ? ctor.id : undefined
}
export const symbolReceiver = (s: FlowState, id: number): boolean => symbolConstructorId(s) === id
export const symbolConstructor = (m: FloatModel, s: FlowState): Value => {
  const prior = s.cells.get(SYMBOL_CTOR)
  if (prior) return prior
  const fields = new Map<JsPropertyKey, Value>(Array.from(wellKnown, ([name, key]) => [name, keyValue(key)]))
  for (const name of ["for", "keyFor"] as const) fields.set(name, value({ kind: "known-object", callable: true, symbolMethod: name }))
  const result = m.allocate(s, "record", "Symbol constructor", { fields, openFields: true })
  s.cells.set(SYMBOL_CTOR, result)
  return result
}

type Registry = { readonly byText: Map<string, symbol>; readonly byKey: Map<symbol, string> }
const registries = new WeakMap<FloatModel, Registry>()
const registry = (m: FloatModel): Registry => {
  let map = registries.get(m)
  if (!map) {
    map = { byText: new Map(), byKey: new Map() }
    registries.set(m, map)
  }
  return map
}

const isPrimitive = (v: Value): boolean => v.kind === "number" || v.kind === "bool" || v.kind === "nil" || v.kind === "string" || v.kind === "symbol"

/** Symbol allocation and the registry use distinct identities. The registry
 * is local to this analysis and uses runtime string values as its keys. */
export const callSymbol = async (m: FloatModel, s: FlowState, target: Value, argument = UNDEF): Promise<ExprFlow[] | undefined> => {
  const op = target.kind === "ref" && symbolReceiver(s, target.id) ? "allocate" : target.kind === "known-object" ? target.symbolMethod : undefined
  if (op === undefined) return
  const map = registry(m)
  const thrown: ExprFlow = { state: s, value: OBJECT, thrown: true }
  if (op === "keyFor") {
    if (argument.kind === "symbol" && constOf(nullish(argument)) === false) {
      if (argument.key === undefined) return [{ state: s, value: argument.registryText ?? m.unknown("unresolved symbol registry membership") }]
      const text = map.byKey.get(argument.key)
      return [{ state: s, value: text === undefined ? UNDEF : textValue(text) }]
    }
    if (argument.kind !== "opaque" && argument.kind !== "symbol") return [thrown]
    s.gaps.add("Symbol.keyFor argument identity is unresolved")
    return [{ state: s, value: m.unknown("Symbol.keyFor result") }, thrown]
  }
  if (argument.kind === "symbol") {
    if (constOf(nullish(argument)) === false) return [thrown]
    s.gaps.add("Symbol description can be a symbol or nullish")
    return [{ state: s, value: m.unknown("Symbol conversion result") }, thrown]
  }
  if (!isPrimitive(argument)) {
    s.gaps.add("Symbol argument conversion is unmodelled")
    await m.opaqueEffects(s, "Symbol argument conversion", [argument], false)
    return [{ state: s, value: m.unknown("Symbol conversion result") }, thrown]
  }
  const primitive = concreteValue(argument)
  const text = primitive !== undefined ? String(primitive) : constOf(argument.undef) === true ? "undefined" : undefined
  if (op === "allocate") return [{ state: s, value: keyValue(Symbol(constOf(argument.undef) === true ? undefined : text)) }]
  if (text === undefined) {
    const registryText = argument.kind === "string" && constOf(nullish(argument)) === false ? argument : undefined
    return [{ state: s, value: value({ kind: "symbol", registryText }) }]
  }
  let key = map.byText.get(text)
  if (key === undefined) {
    key = Symbol(text)
    map.byText.set(text, key)
    map.byKey.set(key, text)
  }
  return [{ state: s, value: value({ kind: "symbol", key, registryText: textValue(text) }) }]
}
