import { slotCases } from "./float-slots"
// Binding evaluation is a sequence of reads and conditional expressions.
// Every position sees previous assignments and initializer side effects.
import type { BindingName, BindingElement } from "typescript"
import { projectedArray, readIndexed } from "./float-array"
import { choosePath, evaluate, one, readProperty, step, type ExprHost } from "./float-expr"
import { enumerableClassFields } from "./float-classes"
import { nullish, OBJECT, symbolCell, value, type ExprFlow, type FlowState, type Frame, type Value } from "./float-model"
import { literalKey } from "./float-records"
import type { JsPropertyKey } from "./float-symbols"
import { FALSE, literal, term, ZERO } from "./float-terms"

const readBinding = (host: ExprHost, s: FlowState, source: Value, part: BindingElement, index: number, frame?: Frame): ExprFlow[] => {
  const m = host.model,
    { ts } = m
  const array = ts.isArrayBindingPattern(part.parent)
  const object = source.kind === "ref" ? s.heap.get(source.id) : undefined
  if (part.dotDotDotToken) {
    if (array && object?.kind === "array" && object.length) {
      const start = literal(index)
      const length = term("max", ZERO, term("minus", object.length, start))
      const copy = projectedArray(m, s, part.getText(), object, start, length)
      return one(s, copy)
    }
    if (!array && object?.kind === "record" && !object.external && !object.classObject?.definition.reason && !object.classObject?.definition.unknownKeys.length) {
      const fields = enumerableClassFields(object)
      for (const sibling of part.parent.elements) {
        if (ts.isOmittedExpression(sibling) || sibling === part) continue
        const name = sibling.propertyName ?? sibling.name
        if (!ts.isIdentifier(name) && !ts.isStringLiteral(name) && !ts.isNumericLiteral(name)) return one(s, m.unknown("dynamic keys in object rest"))
        fields.delete(name.text)
      }
      return one(s, m.allocate(s, "record", part.getText(), { fields }))
    }
    return one(s, m.unknown("object rest with unknown own keys"))
  }
  if (array) return slotCases(m, s, () => readIndexed(m, s, source, literal(index)))
  const key = part.propertyName ?? part.name
  const read = (st: FlowState, name: JsPropertyKey) => readProperty(host, st, source, name, part, frame)
  if (ts.isIdentifier(key) || ts.isStringLiteral(key) || ts.isNumericLiteral(key)) return read(s, key.text)
  if (ts.isComputedPropertyName(key))
    return step(evaluate(host, key.expression, s, frame), (st, item) => {
      const k = literalKey(item)
      if (k !== undefined) return read(st, k)
      return one(st, m.unknown("dynamic binding key"))
    })
  return one(s, m.unknown("binding key"))
}

export const bindPattern = (host: ExprHost, s: FlowState, name: BindingName, v: Value, frame?: Frame): ExprFlow[] => {
  const m = host.model,
    { ts } = m
  if (ts.isIdentifier(name)) {
    const id = symbolCell(m, name)
    if (id !== undefined) s.cells.set(id, v)
    return one(s, v)
  }
  return choosePath(
    s,
    nullish(v),
    (st) => [{ state: st, value: OBJECT, thrown: true }],
    (present) => {
      let paths = one(present, v)
      for (const [i, part] of name.elements.entries()) {
        if (ts.isOmittedExpression(part)) continue
        paths = step(paths, (st) =>
          step(readBinding(host, st, v, part, i, frame), (read, item) => {
            const init = part.initializer
            const assign = (out: FlowState, result: Value) => bindPattern(host, out, part.name, result, frame)
            if (!init) return assign(read, item)
            return choosePath(
              read,
              item.undef,
              (fallback) => step(evaluate(host, init, fallback, frame), assign),
              (defined) => assign(defined, value(item, item.nil, FALSE))
            )
          })
        )
        if (paths.length > 128) {
          const incomplete = paths[0]!.state
          incomplete.gaps.add("binding alias and default evaluation path budget exhausted")
          return one(incomplete, m.unknown("incomplete binding"))
        }
      }
      return paths
    }
  )
}
