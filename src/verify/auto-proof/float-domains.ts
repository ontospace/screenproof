// Runtime values admitted by TypeScript primitive, literal and tuple types.
import { mapAsync } from "../../lang/ts/async"
import type { DataflowProgram } from "../ts-dataflow"
import { cloneFlow, NULL, UNDEF, textValue, value, type FloatModel, type FlowState, type Value } from "./float-model"
import { all, any, literal, term, ZERO } from "./float-terms"
type TsType = import("../../lang/ts").Type
const primitiveOf = (ts: DataflowProgram["ts"], type: TsType): "number" | "bool" | "string" | undefined => {
  if ((type.flags & ts.TypeFlags.NumberLike) !== 0) return "number"
  if ((type.flags & ts.TypeFlags.BooleanLike) !== 0) return "bool"
  if ((type.flags & ts.TypeFlags.StringLike) !== 0) return "string"
  return undefined
}

export const scalarInput = async (m: FloatModel, s: FlowState, present: readonly TsType[], label: string, input: boolean): Promise<Value | undefined> => {
  const first = present[0]!
  const prim = primitiveOf(m.ts, first)
  if (prim === undefined || !present.every((p) => primitiveOf(m.ts, p) === prim)) return
  const narrowed = !(m.runtimeCheck && input)
  const variable = m.fresh(prim === "string" ? label + ".length" : label, prim === "bool" ? "Bool" : "Float64", input)
  if (prim === "string") {
    if (narrowed && present.length === 1 && first.isStringLiteral()) return textValue(first.value)
    s.domains.push(all([term("integer", variable), term("ge", variable, ZERO), term("le", variable, literal(Number.MAX_SAFE_INTEGER))]))
    const tag = m.fresh(label + " identity tag", "Float64", input)
    if (narrowed && present.every((p) => p.isStringLiteral())) {
      s.domains.push(
        any(
          present.map((p) => {
            const str = textValue(p.value)
            if (str.kind !== "string" || !str.tag) throw new Error("Missing string identity")
            return all([term("eq", variable, str.length), term("same", tag, str.tag)])
          })
        )
      )
    }
    return value({ kind: "string", length: variable, key: "string:" + m.nextValue, tag })
  }
  if (narrowed && prim === "number" && present.every((p) => p.isNumberLiteral())) {
    // TypeScript has one zero literal type. Its runtime values include -0.
    if (present.length === 1 && first.isNumberLiteral() && first.value !== 0) return value({ kind: prim, scalar: literal(first.value) })
    s.domains.push(any(present.map((p) => term("eq", variable, literal(p.value)))))
  }
  if (narrowed && prim === "bool" && present.length === 1) {
    const flag = await m.prog.checker.typeToString(first)
    if (flag === "true" || flag === "false") return value({ kind: prim, scalar: literal(flag === "true") })
  }
  return value({ kind: prim, scalar: variable })
}

export const tupleShape = async (m: FloatModel, type: TsType) => {
  const { checker } = m.prog
  if (!(await checker.isTupleType(type))) return
  const tuple = type
  const { minLength, fixedLength, elementFlags } = tuple.tuple!
  const at = elementFlags.findIndex((f) => (f & m.ts.ElementFlags.Variable) !== 0)
  const maximum = at < 0 ? fixedLength : undefined
  return {
    minimum: minLength,
    maximum,
    exact: maximum === minLength ? minLength : undefined,
    elements: (await checker.getTypeArguments(tuple)).slice(0, at < 0 ? fixedLength : at),
  }
}

/** Primitive alternatives have distinct JavaScript conversions. Preserve
 * each carrier and its literal restrictions separately, so Number(x) can
 * use the input Float64 when x is numeric without assuming that it is. */
export const primitiveChoices = async (m: FloatModel, type: TsType, acceptsOmission: boolean) => {
  if (!type.isUnion() || m.runtimeCheck) return
  const groups = new Map<string, TsType[]>()
  let nullable = false
  let optional = acceptsOmission
  for (const member of type.types) {
    if (member.flags & m.ts.TypeFlags.Null) nullable = true
    else if (member.flags & (m.ts.TypeFlags.Undefined | m.ts.TypeFlags.Void)) optional = true
    else {
      const prim = primitiveOf(m.ts, member)
      if (!prim) return
      const group = groups.get(prim) ?? []
      group.push(member)
      groups.set(prim, group)
    }
  }
  if (groups.size < 2) return
  const partitions = [...groups.values()].map((members) => async (s: FlowState, label: string) => (await scalarInput(m, s, members, label, true))!)
  if (nullable) partitions.push(async () => NULL)
  if (optional) partitions.push(async () => UNDEF)
  return {
    count: partitions.length,
    split: async (s: FlowState, label: string) =>
      await mapAsync(partitions, async (partition) => {
        const state = cloneFlow(s)
        return { state, item: await partition(state, label) }
      }),
  }
}
