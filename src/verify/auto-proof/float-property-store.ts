import { flatMapAsync } from "../../lang/ts/async"
import { cardinality, constrainEntries } from "./float-cardinality"
import { classData } from "./float-classes"
import { namespaceField } from "./float-class-exports"
import { num, textValue, UNDEF, value, type FloatModel, type FlowState, type Value } from "./float-model"
import { fieldHistory } from "./float-records"
import { keyValue, symbolProperty, symbolReceiver, type JsPropertyKey } from "./float-symbols"

export const modelField = async (m: FloatModel, s: FlowState, id: number, field: JsPropertyKey): Promise<Value> => {
  const object = s.heap.get(id)
  if (object === undefined) return m.unknown("unresolved property receiver")
  if (object.namespace) return typeof field === "string" ? await namespaceField(m, s, object.namespace, field) : field === Symbol.toStringTag ? textValue("Module") : UNDEF
  const builtin = symbolReceiver(s, id) ? symbolProperty(field) : undefined
  if (builtin) return builtin
  if (object.computed) return fieldHistory(m, object, keyValue(field))
  if (object.classObject) return classData(m, s, value({ kind: "ref", id }) as Extract<Value, { kind: "ref" }>, field) ?? UNDEF
  const existing = object.fields.get(field)
  if (existing !== undefined) return existing
  if (field === "size" && object.kind === "map") {
    const collection = s.heap.edit(id)
    const n = cardinality(m, s, collection)
    constrainEntries(s, collection)
    return num(n)
  }
  if (field === Symbol.iterator && (object.kind === "array" || object.kind === "map")) return value({ kind: "known-object", callable: true })
  // A shared receiver may be used as a collection and through a structural
  // record type. A required data property shadows a prototype method with
  // the same name, regardless of which parameter was bound first.
  const props = typeof field === "string" ? await flatMapAsync([object.type, ...(object.additionalTypes ?? [])], async (t) => (await t?.getProperty(field)) ?? []) : []
  const prop =
    props.find((p) => (p.flags & m.ts.SymbolFlags.Optional) === 0 && p.declarations?.some((d) => m.ts.isPropertySignature(d) || m.ts.isPropertyDeclaration(d))) ?? props[0]
  const decl = prop?.valueDeclaration ?? prop?.declarations?.[0]
  if (prop?.declarations?.some((d) => m.ts.isGetAccessorDeclaration(d) || m.ts.isSetAccessorDeclaration(d))) {
    s.gaps.add("property operation requires an accessor call")
    return m.unknown("unevaluated accessor")
  }
  let result = UNDEF
  if (prop !== undefined && decl !== undefined) {
    const suffix = object.epoch === 0 ? "" : ` (after effect ${object.epoch})`
    const annotation = m.ts.isPropertySignature(decl) || m.ts.isPropertyDeclaration(decl) ? decl.type : undefined
    const optional = (prop.flags & m.ts.SymbolFlags.Optional) !== 0
    result = await m.fromAnnotation(s, await m.prog.checker.getTypeOfSymbolAtLocation(prop, decl), annotation, `${object.label}.${String(field)}${suffix}`, object.input, optional)
  } else if (object.external || object.openFields || object.epoch > 0) {
    result = m.unknown(`property ${object.label}.${String(field)}`)
  }
  // Reading an absent property must not create a present undefined slot.
  if (result !== UNDEF) s.heap.edit(id).fields.set(field, result)
  return result
}
