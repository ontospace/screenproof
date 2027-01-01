import type TS from "typescript"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { keyOf, literal, type Datum, type FlowRuntime, type FlowState, type Primitive } from "../expo/source-values"
import type { ExactParameter, ScalarType } from "./terms"

export type ExactShape =
  | { readonly kind: "scalar"; readonly types: readonly ScalarType[]; readonly literals?: readonly Primitive[] }
  | { readonly kind: "record"; readonly fields: ReadonlyMap<string, ExactShape> }
export interface TaggedShapes {
  readonly tag?: string
  readonly cases: readonly { readonly name: string; readonly shape: ExactShape }[]
}

const literalNumber = (type: TS.Type): number => (type as TS.NumberLiteralType).value
const literalString = (type: TS.Type): string => (type as TS.StringLiteralType).value

const primitiveShape = (ts: typeof TS, type: TS.Type): ExactShape | undefined => {
  const flags = type.flags
  if ((flags & ts.TypeFlags.StringLiteral) !== 0) return { kind: "scalar", types: ["string"], literals: [literalString(type)] }
  if ((flags & ts.TypeFlags.NumberLiteral) !== 0) return { kind: "scalar", types: ["number"], literals: [literalNumber(type)] }
  if ((flags & ts.TypeFlags.BooleanLiteral) !== 0)
    return { kind: "scalar", types: ["boolean"], literals: [(type as TS.Type & { intrinsicName?: string }).intrinsicName === "true"] }
  if ((flags & ts.TypeFlags.BigIntLiteral) !== 0) {
    const v = (type as TS.BigIntLiteralType).value
    return { kind: "scalar", types: ["bigint"], literals: [BigInt(`${v.negative ? "-" : ""}${v.base10Value}`)] }
  }
  if ((flags & ts.TypeFlags.String) !== 0) return { kind: "scalar", types: ["string"] }
  if ((flags & ts.TypeFlags.Number) !== 0) return { kind: "scalar", types: ["number"] }
  if ((flags & ts.TypeFlags.BigInt) !== 0) return { kind: "scalar", types: ["bigint"] }
  if ((flags & ts.TypeFlags.Boolean) !== 0) return { kind: "scalar", types: ["boolean"], literals: [false, true] }
  if ((flags & ts.TypeFlags.Null) !== 0) return { kind: "scalar", types: ["null"], literals: [null] }
  if ((flags & ts.TypeFlags.Undefined) !== 0) return { kind: "scalar", types: ["undefined"], literals: [undefined] }
  return undefined
}

export const shapeOf = (program: DataflowProgram, type: TS.Type, at: TS.Node, depth = 0): ExactShape | undefined => {
  if (depth > 4) return undefined
  const { ts, checker } = program
  const primitive = primitiveShape(ts, type)
  if (primitive !== undefined) return primitive
  if (type.isUnion()) {
    const parts = type.types.map((part) => primitiveShape(ts, part))
    if (!parts.every((part): part is Extract<ExactShape, { kind: "scalar" }> => part?.kind === "scalar")) return undefined
    const types = [...new Set(parts.flatMap((part) => part.types))]
    const finite = parts.every((part) => part.literals !== undefined)
    return { kind: "scalar", types, ...(finite ? { literals: [...new Set(parts.flatMap((part) => part.literals!))] } : {}) }
  }
  if (
    (type.flags & ts.TypeFlags.Object) === 0 ||
    checker.isArrayType(type) ||
    checker.isTupleType(type) ||
    type.getCallSignatures().length !== 0 ||
    checker.getIndexInfosOfType(type).length !== 0
  )
    return undefined
  const props = checker.getPropertiesOfType(type)
  if (props.length > 32) return undefined
  const fields = new Map<string, ExactShape>()
  for (const prop of props) {
    const child = shapeOf(program, checker.getTypeOfSymbolAtLocation(prop, at), at, depth + 1)
    if (child === undefined) return undefined
    fields.set(prop.name, child)
  }
  return { kind: "record", fields }
}

const discriminant = (shape: ExactShape | undefined): readonly string[] | undefined =>
  shape?.kind === "scalar" && shape.literals !== undefined && shape.literals.length > 0 && shape.literals.every((literalValue) => typeof literalValue === "string")
    ? (shape.literals as readonly string[])
    : undefined

/** Obtain the state/event alphabet from the declared type, independently of reducer bodies and case labels. */
export const taggedShapes = (program: DataflowProgram, param: TS.ParameterDeclaration): TaggedShapes | undefined => {
  const t = program.checker.getTypeAtLocation(param)
  const scalar = shapeOf(program, t, param)
  const ids = discriminant(scalar)
  if (ids !== undefined) return { cases: ids.map((name) => ({ name, shape: { kind: "scalar", types: ["string"], literals: [name] } })) }
  const raw = t.isUnion() ? t.types : [t]
  const variants = raw.map((member) => shapeOf(program, member, param))
  if (variants.length === 0 || !variants.every((variant): variant is Extract<ExactShape, { kind: "record" }> => variant?.kind === "record")) return undefined
  const options = [...variants[0]!.fields.keys()].flatMap((key) => {
    const all = variants.map((variant) => discriminant(variant.fields.get(key)))
    return all.every((part) => part !== undefined) ? [{ key, choices: all as readonly (readonly string[])[] }] : []
  })
  const varying = options.filter((option) => new Set(option.choices.flat()).size > 1)
  const selected = varying.length === 1 ? varying[0] : varying.length === 0 && options.length === 1 ? options[0] : undefined
  if (selected === undefined) return undefined
  const cases = variants.flatMap((shape, index) =>
    selected.choices[index]!.map((name) => ({
      name,
      shape: {
        kind: "record",
        fields: new Map([...shape.fields, [selected.key, { kind: "scalar", types: ["string"], literals: [name] } satisfies ExactShape]]),
      } satisfies ExactShape,
    }))
  )
  // A tag must choose one shape. An overlapping tag needs an explicit union of its payload fields.
  return new Set(cases.map((item) => item.name)).size === cases.length ? { tag: selected.key, cases } : undefined
}

export const bindShape = (rt: FlowRuntime, state: FlowState, node: TS.Node, type: ExactShape, label: string, parameters: Map<string, ExactParameter>): Datum => {
  if (type.kind === "record")
    return rt.alloc(
      state,
      false,
      [...type.fields].map(([name, field]) => [name, bindShape(rt, state, node, field, `${label}.${name}`, parameters)])
    )
  if (type.literals?.length === 1) return literal(type.literals[0])
  const input = rt.input(node, label)
  parameters.set(keyOf(input), { key: input.key, label, types: type.types, ...(type.literals !== undefined ? { literals: type.literals } : {}) })
  return input
}
