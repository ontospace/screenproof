import type { ComputedPropertyName } from "typescript"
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
export const computedKey = (host: ExprHost, node: ComputedPropertyName, s: FlowState, frame?: Frame): ExprFlow[] => {
  const m = host.model
  const thrown = (state: FlowState): ExprFlow[] => [{ state, value: OBJECT, thrown: true }]
  const unresolved = (state: FlowState, object: Value): ExprFlow[] => {
    state.gaps.add("computed member key ToPrimitive effects are unmodelled")
    m.opaqueEffects(state, "computed member key conversion", [object], false)
    return [...one(state, m.unknown("computed member key conversion")), ...thrown(state)]
  }
  return step(evaluate(host, node.expression, s, frame), (state, object) => {
    observe(object)
    if (primitiveKey(object)) return one(state, object)
    if (constOf(object.nil) === true) return one(state, NULL)
    if (constOf(object.undef) === true) return one(state, UNDEF)
    if (object.kind !== "ref" || constOf(nullish(object)) !== false) return unresolved(state, object)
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
      return unresolved(state, object)

    const builtinPrototype = cls?.role === "instance" ? state.heap.get(cls.definition.prototype) : undefined
    if (builtinPrototype?.classInvalidated) return unresolved(state, object)
    const ownOrInherited = (at: FlowState, key: JsPropertyKey): boolean => {
      const own = at.heap.get(object.id)
      const proto = builtinPrototype && cls ? at.heap.get(cls.definition.prototype) : undefined
      return Boolean(own?.fields.has(key) || own?.getters?.has(key) || proto?.fields.has(key) || classMember(at, object, key) || classKeyGap(at, object, key))
    }
    const read = (at: FlowState, key: JsPropertyKey) => readProperty(host, at, object, key, node, frame)
    const call = (at: FlowState, method: Value, args: readonly Value[]): ExprFlow[] | undefined => {
      if (method.kind === "fn") return [...applyFunction(host, method, node, args, at, frame, object)]
      const native = callSymbol(m, at, method, args[0])
      if (native) return native
      if (classAt(at, method)?.role === "constructor") return thrown(at)
      if (method.kind === "opaque" || (method.kind === "known-object" && method.callable) || (method.kind === "ref" && at.heap.get(method.id)?.external))
        return unresolved(at, object)
    }
    const finish = (at: FlowState, result: Value, next: (state: FlowState) => ExprFlow[]): ExprFlow[] => {
      if (primitiveKey(result)) return one(at, result)
      if (result.kind === "opaque" || constOf(nullish(result)) === undefined) return unresolved(at, object)
      if (constOf(result.nil) === true) return one(at, NULL)
      if (constOf(result.undef) === true) return one(at, UNDEF)
      return next(at)
    }
    const ordinary = (at: FlowState): ExprFlow[] => {
      const valueOf = (end: FlowState) => {
        if (!ownOrInherited(end, "valueOf")) return thrown(end)
        return step(read(end, "valueOf"), (ready, method) => {
          const applied = call(ready, method, [])
          return applied ? step(applied, (done, item) => finish(done, item, thrown)) : thrown(ready)
        })
      }
      if (ownOrInherited(at, "toString"))
        return step(read(at, "toString"), (ready, method) => {
          const applied = call(ready, method, [])
          return applied ? step(applied, (done, item) => finish(done, item, valueOf)) : valueOf(ready)
        })
      return step(read(at, Symbol.toStringTag), (ready, tag) => {
        if (tag.kind === "string" && tag.text !== undefined && constOf(nullish(tag)) === false) return one(ready, textValue(`[object ${tag.text}]`))
        if (tag.kind === "opaque" || tag.kind === "string") return one(ready, m.fromType(ready, m.prog.checker.getStringType(), "dynamic object property tag", false))
        return one(ready, textValue(cls?.role === "constructor" ? "[object Function]" : "[object Object]"))
      })
    }
    return step(read(state, Symbol.toPrimitive), (at, method) => {
      const nil = constOf(nullish(method))
      if (nil === true) return ordinary(at)
      if (nil === undefined) return unresolved(at, object)
      const applied = call(at, method, [textValue("string")])
      return applied ? step(applied, (ready, item) => finish(ready, item, thrown)) : thrown(at)
    })
  })
}
