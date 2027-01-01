// Object initialization evaluates computed keys and initializers in source
// order. A dynamic write affects the receiver, never another module's VCs.
import { evaluate, one, step, type ExprHost } from "./float-expr"
import { setProperty } from "./float-collections"
import type { StoredObject } from "./float-heap-store"
import {
  concreteValue,
  equalValues,
  nullish,
  selectValue,
  symbolCell,
  textValue,
  UNDEF,
  value,
  type ExprFlow,
  type FloatModel,
  type FlowState,
  type Frame,
  type Value,
} from "./float-model"
import { constOf, TRUE } from "./float-terms"
import { enumerableClassFields } from "./float-classes"
import { keyValue, type JsPropertyKey } from "./float-symbols"

export const literalKey = (key: Value): JsPropertyKey | undefined => {
  if (constOf(key.undef) === true) return "undefined"
  if (constOf(key.nil) === true) return "null"
  if (key.kind === "symbol" && constOf(nullish(key)) === false) return key.key
  const v = concreteValue(key)
  if (v !== undefined) return String(v)
}

export const fieldHistory = (m: FloatModel, o: StoredObject, key: Value): Value => {
  // Invalidating a store forgets its keys. An absent cache entry at a
  // later epoch need not be an absent property (as for named reads).
  let found = o.openFields || o.external || o.epoch > 0 ? m.unknown("other own fields of " + o.label) : UNDEF
  for (const { key: prior, item } of o.computed ?? [...o.fields].map(([k, item]) => ({ key: keyValue(k), item }))) {
    const when = equalValues(prior, key)
    found = (when && selectValue(when, item, found)) ?? m.unknown("heterogeneous computed property")
  }
  return found
}

export const dynamicProperty = async (m: FloatModel, s: FlowState, obj: Value, key: Value, item: Value) => {
  const exact = literalKey(key)
  if (exact !== undefined) return await setProperty(m, s, obj, exact, item)
  if (obj.kind !== "ref") return
  const prior = s.heap.get(obj.id)
  if (!prior || prior.kind !== "record" || prior.frozen) return
  if (prior.classObject) {
    s.gaps.add("class mutation has an unresolved property key")
    s.heap.edit(obj.id).classInvalidated = true
    return TRUE
  }
  const o = s.heap.edit(obj.id)
  const previous = o.computed ?? [...o.fields].map(([k, v]) => ({ key: keyValue(k), item: v }))
  // A non-string key can run ToPrimitive. Preserve all effects of calls in
  // its expression and widen the key if that conversion is not intrinsic.
  const name = key.kind === "string" && constOf(nullish(key)) === false ? key : m.unknown("computed key conversion")
  o.computed = [...previous, { key: name, item }]
  o.written = true
  o.epoch++
  return TRUE
}

const spread = async (m: FloatModel, s: FlowState, obj: Value, other: Value) => {
  if (constOf(nullish(other)) === true) return
  if (obj.kind !== "ref" || !s.heap.has(obj.id)) return
  const source = other.kind === "ref" ? s.heap.get(other.id) : undefined
  if (other.kind === "string" && other.text !== undefined) {
    for (let i = 0; i < other.text.length; i++) await setProperty(m, s, obj, String(i), textValue(other.text[i]!))
    return
  }
  if (other.kind === "number" || other.kind === "bool" || other.kind === "symbol") return
  if (source?.getters?.size) s.gaps.add("spread may invoke an accessor")
  if (
    !source ||
    source.external ||
    source.view ||
    source.openFields ||
    source.classObject?.definition.reason ||
    source.classObject?.definition.unknownKeys.length ||
    constOf(nullish(other)) !== false
  ) {
    const target = s.heap.edit(obj.id)
    target.openFields = true
    target.fields.clear()
    delete target.computed
    return
  }
  if (source.computed) {
    for (const { key, item } of source.computed) await dynamicProperty(m, s, obj, key, item)
    return
  }
  for (const [name, item] of enumerableClassFields(source)) {
    if (source.kind === "array" && typeof name === "string" && source.holes?.includes(Number(name))) continue
    await setProperty(m, s, obj, name, item)
  }
}

export const bindObjectLiteral = async (host: ExprHost, expr: import("../../lang/ts").ObjectLiteralExpression, s: FlowState, frame?: Frame): Promise<ExprFlow[]> => {
  const { model: m } = host,
    { ts } = m
  let paths = await one(s, m.allocate(s, "record", expr.getText()))
  for (const p of expr.properties) {
    paths = await step(paths, async (state, obj) => {
      if (ts.isSpreadAssignment(p)) {
        return await step(await evaluate(host, p.expression, state, frame), async (st, rhs) => {
          await spread(m, st, obj, rhs)
          return await one(st, obj)
        })
      }
      const keys = ts.isComputedPropertyName(p.name) ? await evaluate(host, p.name.expression, state, frame) : await one(state, textValue(p.name.text))
      return await step(keys, async (st, key) => {
        const put = async (next: FlowState, item: Value) => {
          if (ts.isPropertyAssignment(p) && !ts.isComputedPropertyName(p.name) && literalKey(key) === "__proto__") {
            if (obj.kind === "ref" && next.heap.has(obj.id) && item.kind !== "nil") next.heap.edit(obj.id).openFields = true
          } else await dynamicProperty(m, next, obj, key, item)
          return await one(next, obj)
        }
        if (ts.isMethodDeclaration(p)) return await put(st, value({ kind: "fn", fn: p, allocation: {}, scope: host.lexical?.scope ?? frame?.scope }))
        if (ts.isPropertyAssignment(p)) return await step(await evaluate(host, p.initializer, st, frame), put)
        if (ts.isShorthandPropertyAssignment(p)) {
          const d = (await m.prog.checker.getShorthandAssignmentValueSymbol(p))?.valueDeclaration
          const name = d && (ts.isVariableDeclaration(d) || ts.isParameter(d) || ts.isFunctionDeclaration(d)) ? d.name : undefined
          const id = name && ts.isIdentifier(name) ? await symbolCell(m, name) : undefined
          const v = id !== undefined ? st.cells.get(id) : undefined
          if (v) return await put(st, v)
          return await step(await evaluate(host, p.name, st, frame), put)
        }
        if (ts.isGetAccessorDeclaration(p)) {
          const label = literalKey(key)
          if (obj.kind === "ref" && st.heap.has(obj.id) && label !== undefined) {
            const o = st.heap.edit(obj.id)
            o.getters = new Map([...(o.getters ?? []), [label, p]])
            return await put(st, m.unknown("accessor " + String(label)))
          }
        }
        return await put(st, m.unknown("accessor result"))
      })
    })
  }
  return paths
}
