import type { ComputedPropertyName, CallExpression } from "../../lang/ts"
import { classAt, classMember, classKeyGap } from "./float-classes"
import { observe } from "./float-demand"
import { evaluate, one, readProperty, step, type ExprHost } from "./float-expr"
import { applyFunction } from "./float-functions"
import { NULL, nullish, OBJECT, textValue, UNDEF, type ExprFlow, type FlowState, type Frame, type Value } from "./float-model"
import { callSymbol, type JsPropertyKey } from "./float-symbols"
import { constOf } from "./float-terms"

export const primitiveKey = (v: Value): boolean => v.kind === "nil" || v.kind === "bool" || v.kind === "number" || v.kind === "string" || v.kind === "symbol"

/** ToPropertyKey first applies ToPrimitive with the string hint. Accessors
 * and calls run before the class installs any static fields or blocks. */
export const computedKey = async (host: ExprHost, node: ComputedPropertyName, s: FlowState, frame?: Frame): Promise<ExprFlow[]> => {
  return await step(await evaluate(host, node.expression, s, frame), async (state, object) => await convertPropertyKey(host, node, state, object, frame))
}

export const convertPropertyKey = async (host: ExprHost, node: ComputedPropertyName | CallExpression, state: FlowState, object: Value, frame?: Frame): Promise<ExprFlow[]> => {
  const m = host.model
  const thrown = async (state: FlowState): Promise<ExprFlow[]> => [{ state, value: OBJECT, thrown: true }]
  const unresolved = async (state: FlowState, object: Value): Promise<ExprFlow[]> => {
    state.gaps.add("computed member key ToPrimitive effects are unmodelled")
    await m.opaqueEffects(state, "computed member key conversion", [object], false)
    return [...(await one(state, m.unknown("computed member key conversion"))), ...(await thrown(state))]
  }
  observe(object)
  if (primitiveKey(object)) return await one(state, object)
  if (constOf(object.nil) === true) return await one(state, NULL)
  if (constOf(object.undef) === true) return await one(state, UNDEF)
  if (object.kind !== "ref" || constOf(nullish(object)) !== false) return await unresolved(state, object)
  const cls = classAt(state, object)
  const store = state.heap.get(object.id)
  if (
    !store ||
    store.kind !== "record" ||
    store.external ||
    store.openFields ||
    store.epoch > 0 ||
    store.computed ||
    store.namespace ||
    store.classInvalidated ||
    store.classOpenDispatch ||
    cls?.definition.reason
  )
    return await unresolved(state, object)

  const builtinPrototype = cls?.role === "instance" ? state.heap.get(cls.definition.prototype) : undefined
  if (builtinPrototype?.classInvalidated) return await unresolved(state, object)
  const ownOrInherited = (at: FlowState, key: JsPropertyKey): boolean => {
    const own = at.heap.get(object.id)
    const proto = builtinPrototype && cls ? at.heap.get(cls.definition.prototype) : undefined
    return Boolean(own?.fields.has(key) || own?.getters?.has(key) || proto?.fields.has(key) || classMember(at, object, key) || classKeyGap(at, object, key))
  }
  const read = async (at: FlowState, key: JsPropertyKey) => await readProperty(host, at, object, key, node, frame)
  const call = async (at: FlowState, method: Value, args: readonly Value[]): Promise<ExprFlow[] | undefined> => {
    if (method.kind === "fn") return [...(await applyFunction(host, method, node, args, at, frame, object))]
    const native = await callSymbol(m, at, method, args[0])
    if (native) return native
    if (classAt(at, method)?.role === "constructor") return await thrown(at)
    if (method.kind === "opaque" || (method.kind === "known-object" && method.callable) || (method.kind === "ref" && at.heap.get(method.id)?.external))
      return await unresolved(at, object)
  }
  const finish = async (at: FlowState, result: Value, next: (state: FlowState) => ExprFlow[] | Promise<ExprFlow[]>): Promise<ExprFlow[]> => {
    if (primitiveKey(result)) return await one(at, result)
    if (result.kind === "opaque" || constOf(nullish(result)) === undefined) return await unresolved(at, object)
    if (constOf(result.nil) === true) return await one(at, NULL)
    if (constOf(result.undef) === true) return await one(at, UNDEF)
    return await next(at)
  }
  const ordinary = async (at: FlowState): Promise<ExprFlow[]> => {
    const valueOf = async (end: FlowState) => {
      if (!ownOrInherited(end, "valueOf")) return await thrown(end)
      return await step(await read(end, "valueOf"), async (ready, method) => {
        const applied = await call(ready, method, [])
        return applied ? await step(applied, async (done, item) => await finish(done, item, thrown)) : await thrown(ready)
      })
    }
    if (ownOrInherited(at, "toString"))
      return await step(await read(at, "toString"), async (ready, method) => {
        const applied = await call(ready, method, [])
        return applied ? await step(applied, async (done, item) => await finish(done, item, valueOf)) : await valueOf(ready)
      })
    return await step(await read(at, Symbol.toStringTag), async (ready, tag) => {
      if (tag.kind === "string" && tag.text !== undefined && constOf(nullish(tag)) === false) return await one(ready, textValue(`[object ${tag.text}]`))
      if (tag.kind === "opaque" || tag.kind === "string")
        return await one(ready, await m.fromType(ready, await m.prog.checker.getStringType(), "dynamic object property tag", false))
      return await one(ready, textValue(cls?.role === "constructor" ? "[object Function]" : "[object Object]"))
    })
  }
  return await step(await read(state, Symbol.toPrimitive), async (at, method) => {
    const nil = constOf(nullish(method))
    if (nil === true) return await ordinary(at)
    if (nil === undefined) return await unresolved(at, object)
    const applied = await call(at, method, [textValue("string")])
    return applied ? await step(applied, async (ready, item) => await finish(ready, item, thrown)) : await thrown(at)
  })
}
