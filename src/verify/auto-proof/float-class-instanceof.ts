import type { BinaryExpression } from "typescript"
import { classAt } from "./float-classes"
import { evaluate, one, readProperty, step, type ExprHost } from "./float-expr"
import { applyFunction } from "./float-functions"
import { bool, nullish, OBJECT, truthOf, type ExprFlow, type FlowState, type Frame } from "./float-model"
import { constOf, literal, not, term } from "./float-terms"

export const classInstanceof = (host: ExprHost, node: BinaryExpression, s: FlowState, frame?: Frame): ExprFlow[] => {
  const m = host.model
  return step(evaluate(host, node.left, s, frame), (at, candidate) =>
    step(evaluate(host, node.right, at, frame), (end, constructor) => {
      const cls = classAt(end, constructor)
      const target = constructor.kind === "ref" ? end.heap.get(constructor.id) : undefined
      if (cls?.role !== "constructor" || constOf(nullish(constructor)) !== false || cls.definition.reason || target?.classInvalidated || target?.classOpenDispatch)
        return one(end, m.unknown("instanceof target or prototype"))
      return step(readProperty(host, end, constructor, Symbol.hasInstance, node, frame), (ready, method) => {
        if (method.kind === "fn") return step(applyFunction(host, method, node, [candidate], ready, frame, constructor), (done, accepted) => one(done, bool(truthOf(accepted))))
        if ((method.kind === "known-object" && method.defaultHasInstance) || constOf(nullish(method)) === true) {
          const ref = candidate.kind === "ref" ? ready.heap.get(candidate.id) : undefined
          const derived = ref?.classObject
          if (candidate.kind === "opaque" || ref?.external || ref?.classInvalidated || derived?.definition.reason || ref?.epoch)
            return one(ready, m.unknown("instanceof receiver or prototype"))
          const match = derived?.role === "instance" && derived.definition.prototype === cls.definition.prototype
          return one(ready, bool(term("and", not(nullish(candidate)), literal(match))))
        }
        if (constOf(nullish(method)) === false && (method.kind === "number" || method.kind === "bool" || method.kind === "string" || method.kind === "symbol"))
          return [{ state: ready, value: OBJECT, thrown: true }]
        ready.gaps.add("custom Symbol.hasInstance dispatch is unresolved")
        m.opaqueEffects(ready, "custom Symbol.hasInstance", [constructor, candidate, method], false)
        return one(ready, m.unknown("custom instanceof result"))
      })
    })
  )
}
