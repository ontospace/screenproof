import { mapAsync } from "../../../lang/ts/async"
import type * as TS from "../../../lang/ts"
import { heapAlloc } from "../../react/bindings"
import { atom, fork, literal, type RunState, type Runtime, type Value } from "../../react/model"

export const MAX_SHAPES = 36

export interface Shape {
  readonly state: RunState
  readonly value: Value
}

export const propShapes = async (rt: Runtime, seed: RunState, type: TS.Type, param: TS.ParameterDeclaration, name: string, depth: number): Promise<Shape[] | undefined> => {
  const { ts, checker } = rt.program
  const flags = type.flags
  if (type.isNumberLiteral()) {
    // A parameter annotated with the literal 0 can receive either sign.
    return [{ state: seed, value: type.value === 0 ? { ...atom("record:" + name, name, "input", "number"), domain: [0] } : literal(type.value) }]
  }
  if ((flags & ts.TypeFlags.StringLiteral) !== 0) return [{ state: seed, value: literal(type.value as string) }]
  if ((flags & ts.TypeFlags.BooleanLiteral) !== 0) return [{ state: seed, value: literal((await checker.typeToString(type)) === "true") }]
  if ((flags & ts.TypeFlags.Null) !== 0) return [{ state: seed, value: literal(null) }]
  if ((flags & ts.TypeFlags.Undefined) !== 0) return [{ state: seed, value: literal(undefined) }]
  const primitive = (flags & ts.TypeFlags.Number) !== 0 ? "number" : (flags & ts.TypeFlags.String) !== 0 ? "string" : (flags & ts.TypeFlags.Boolean) !== 0 ? "boolean" : undefined
  if (primitive !== undefined) return [{ state: seed, value: atom(`record:${name}`, name, "input", primitive) }]
  if (type.isUnion()) {
    const choices = await mapAsync(type.types, async (part) => await propShapes(rt, fork(seed), part, param, name, depth))
    return choices.some((part) => part === undefined) ? undefined : choices.flatMap((part) => part!)
  }
  if (
    depth > 3 ||
    (flags & ts.TypeFlags.Object) === 0 ||
    (await checker.isArrayType(type)) ||
    (await checker.getSignaturesOfType(type, ts.SignatureKind.Call)).length > 0 ||
    (await checker.getIndexInfosOfType(type)).length > 0
  )
    return undefined
  const properties = await checker.getPropertiesOfType(type)
  if (properties.length > 16) return undefined
  let rows: { readonly state: RunState; readonly values: readonly (readonly [string, Value])[] }[] = [{ state: seed, values: [] }]
  for (const prop of properties) {
    const key = prop.getName()
    const propertyType = await checker.getTypeOfSymbolAtLocation(prop, param)
    const next: typeof rows = []
    for (const row of rows) {
      const values = await propShapes(rt, row.state, propertyType, param, `${name}.${key}`, depth + 1)
      if (values === undefined) return undefined
      for (const option of values) next.push({ state: option.state, values: [...row.values, [key, option.value]] })
      if (next.length > MAX_SHAPES) return undefined
    }
    rows = next
  }
  return rows.map((row) => ({ state: row.state, value: heapAlloc(row.state, "object", row.values) }))
}
