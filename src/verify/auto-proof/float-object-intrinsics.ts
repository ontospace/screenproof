// The intrinsic is attached to the evaluated value, not to a spelling at
// the call site. Alias reads and lexical shadowing therefore use the store.
import { libraryProperty, type LibraryValue } from "./float-input-library"
import type { CallExpression } from "../../lang/ts"
import { hasIndex } from "./float-array"
import { observe } from "./float-demand"
import { choosePath, one, step, type ExprHost } from "./float-expr"
import { bool, cloneFlow, nullish, OBJECT, UNDEF, value, type ExprFlow, type FloatModel, type FlowState, type Frame, type Value } from "./float-model"
import { convertPropertyKey } from "./float-property-key"
import { literalKey } from "./float-records"
import type { JsPropertyKey } from "./float-symbols"
import { literal, validIndex, type Term } from "./float-terms"

type Identity = "Object" | "prototype" | "hasOwn" | "hasOwnProperty" | "call"
export type KnownObject = LibraryValue & {
  readonly kind: "known-object"
  readonly callable?: boolean
  readonly symbolMethod?: "for" | "keyFor"
  readonly defaultHasInstance?: true
  readonly dateTime?: true
  readonly intrinsic?: Identity
}
export const intrinsic = (name: Identity) => value({ kind: "known-object", intrinsic: name, callable: name !== "prototype" })

export const objectProperty = (s: FlowState, v: Value, key: JsPropertyKey): Value | undefined => {
  if (v.kind !== "known-object" || s.effects) return
  if (v.library) return libraryProperty(s, v, key)
  if (v.intrinsic === "Object" && (key === "prototype" || key === "hasOwn")) return intrinsic(key)
  if (v.intrinsic === "prototype" && key === "constructor") return intrinsic("Object")
  if (v.intrinsic === "prototype" && key === "hasOwnProperty") return intrinsic("hasOwnProperty")
  if (v.intrinsic === "hasOwnProperty" && key === "call") return intrinsic("call")
}

// ECMAScript requires these descriptors. Other own names, including legacy
// Annex B extensions, and key order can depend on the host.
const required = new Set(["constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable", "toLocaleString", "toString", "valueOf"])
const own = (m: FloatModel, s: FlowState, target: Value, key: Value): Term | undefined => {
  const name = literalKey(key)
  if (name === undefined) return
  if (target.kind === "known-object" && target.intrinsic === "prototype" && !s.effects && typeof name === "string" && required.has(name)) return literal(true)
  const index = typeof name === "string" && String(Number(name)) === name && Number.isSafeInteger(Number(name)) && Number(name) >= 0 ? Number(name) : undefined
  if (target.kind === "string") return index === undefined ? literal(name === "length") : validIndex(literal(index), target.length)
  if (target.kind === "number" || target.kind === "bool" || target.kind === "symbol") return literal(false)
  const o = target.kind === "ref" ? s.heap.get(target.id) : undefined
  if (!o || o.external || o.openFields || o.computed || o.namespace || o.classObject || o.type) return
  if (o.kind === "array") {
    if (name === "length") return literal(!o.typedArrayKind)
    if (index !== undefined && (index < 0xffff_ffff || o.typedArrayKind)) return hasIndex(m, s, target, literal(index))
  }
  if (!o.epoch && (o.kind === "record" || o.kind === "array")) return literal(o.fields.has(name))
}

export const callOwn = async (
  host: ExprHost,
  node: CallExpression,
  s: FlowState,
  fn: Value,
  recv: Value | undefined,
  args: readonly Value[],
  frame?: Frame
): Promise<ExprFlow[] | undefined> => {
  if (fn.kind !== "known-object" || !fn.intrinsic) return
  const staticCall = fn.intrinsic === "hasOwn"
  const method = fn.intrinsic === "hasOwnProperty"
  if (!staticCall && !method && !(fn.intrinsic === "call" && recv?.kind === "known-object" && recv.intrinsic === "hasOwnProperty")) return
  const target = observe((method ? recv : args[0]) ?? UNDEF)
  const key = args[method ? 0 : 1] ?? UNDEF
  const thrown = async (state: FlowState): Promise<ExprFlow[]> => [{ state, value: OBJECT, thrown: true }]
  const inspect = async (state: FlowState, converted: Value) => {
    const m = host.model
    const found = own(m, state, target, converted)
    if (found) return await one(state, bool(found))
    const result = bool(m.fresh("unresolved own descriptor", "Bool", false))
    if (target.kind === "opaque" || (target.kind === "ref" && state.heap.get(target.id)?.external)) {
      await m.opaqueEffects(state, "unresolved own descriptor lookup", [target], false)
      state.concrete = false
      return [...(await one(state, result)), ...(await thrown(cloneFlow(state)))]
    }
    return await one(state, result)
  }
  const convert = async (state: FlowState) =>
    await step(await convertPropertyKey(host, node, state, key, frame), async (at, k) =>
      staticCall ? await inspect(at, k) : await choosePath(at, nullish(target), thrown, async (ready) => await inspect(ready, k))
    )
  // Object.hasOwn applies ToObject before ToPropertyKey. The prototype
  // method has the opposite order, observable when the key has hooks.
  return staticCall ? await choosePath(s, nullish(target), thrown, convert) : await convert(s)
}
