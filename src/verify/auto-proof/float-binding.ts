import { slotCases } from "./float-slots"
// Binding evaluation is a sequence of reads and conditional expressions.
// Every position sees previous assignments and initializer side effects.
import type { BindingName, BindingElement } from "../../lang/ts"
import { projectedArray, readIndexed } from "./float-array"
import { choosePath, evaluate, one, readProperty, step, type ExprHost } from "./float-expr"
import { enumerableClassFields } from "./float-classes"
import { nullish, OBJECT, symbolCell, value, type ExprFlow, type FlowState, type Frame, type Value } from "./float-model"
import { literalKey } from "./float-records"
import type { JsPropertyKey } from "./float-symbols"
import { FALSE, literal, term, ZERO } from "./float-terms"

const readBinding = async (host: ExprHost, s: FlowState, source: Value, part: BindingElement, index: number, frame?: Frame): Promise<ExprFlow[]> => {
  const m = host.model,
    { ts } = m
  const array = ts.isArrayBindingPattern(part.parent)
  const object = source.kind === "ref" ? s.heap.get(source.id) : undefined
  if (part.dotDotDotToken) {
    if (array && object?.kind === "array" && object.length) {
      const start = literal(index)
      const length = term("max", ZERO, term("minus", object.length, start))
      const copy = projectedArray(m, s, part.getText(), object, start, length)
      return await one(s, copy)
    }
    if (!array && object?.kind === "record" && !object.external && !object.classObject?.definition.reason && !object.classObject?.definition.unknownKeys.length) {
      const fields = enumerableClassFields(object)
      for (const sibling of part.parent.elements) {
        if (ts.isOmittedExpression(sibling) || sibling === part) continue
        const name = sibling.propertyName ?? sibling.name!
        if (!ts.isIdentifier(name) && !ts.isStringLiteral(name) && !ts.isNumericLiteral(name)) return await one(s, m.unknown("dynamic keys in object rest"))
        fields.delete(name.text)
      }
      return await one(s, m.allocate(s, "record", part.getText(), { fields }))
    }
    return await one(s, m.unknown("object rest with unknown own keys"))
  }
  if (array) return await slotCases(m, s, async () => await readIndexed(m, s, source, literal(index)))
  const key = part.propertyName ?? part.name!
  const read = async (st: FlowState, name: JsPropertyKey) => await readProperty(host, st, source, name, part, frame)
  if (ts.isIdentifier(key) || ts.isStringLiteral(key) || ts.isNumericLiteral(key)) return await read(s, key.text)
  if (ts.isComputedPropertyName(key))
    return await step(await evaluate(host, key.expression, s, frame), async (st, item) => {
      const k = literalKey(item)
      if (k !== undefined) return await read(st, k)
      return await one(st, m.unknown("dynamic binding key"))
    })
  return await one(s, m.unknown("binding key"))
}

export const bindPattern = async (host: ExprHost, s: FlowState, name: BindingName, v: Value, frame?: Frame): Promise<ExprFlow[]> => {
  const m = host.model,
    { ts } = m
  if (ts.isIdentifier(name)) {
    const id = await symbolCell(m, name)
    if (id !== undefined) s.cells.set(id, v)
    return await one(s, v)
  }
  return await choosePath(
    s,
    nullish(v),
    async (st) => [{ state: st, value: OBJECT, thrown: true }],
    async (present) => {
      let paths = await one(present, v)
      for (const [i, part] of name.elements.entries()) {
        if (ts.isOmittedExpression(part)) continue
        paths = await step(
          paths,
          async (st) =>
            await step(await readBinding(host, st, v, part as BindingElement, i, frame), async (read, item) => {
              const init = part.initializer
              const assign = async (out: FlowState, result: Value) => await bindPattern(host, out, part.name!, result, frame)
              if (!init) return await assign(read, item)
              return await choosePath(
                read,
                item.undef,
                async (fallback) => await step(await evaluate(host, init, fallback, frame), assign),
                async (defined) => await assign(defined, value(item, item.nil, FALSE))
              )
            })
        )
        if (paths.length > 128) {
          const incomplete = paths[0]!.state
          incomplete.gaps.add("binding alias and default evaluation path budget exhausted")
          return await one(incomplete, m.unknown("incomplete binding"))
        }
      }
      return paths
    }
  )
}
