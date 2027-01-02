// Inputs of JavaScript functions that state no type. Every JavaScript value can
// arrive, so the domain is split by the runtime kind of the value.
import type { ParameterDeclaration, Type } from "../../lang/ts"
import { languageOf } from "../../lang/registry"
import type { TsNode } from "../ast-utils"
import { value, type FloatModel, type FlowState, type Value } from "./float-model"
import { all, any, FALSE, literal, not, term, ZERO } from "./float-terms"

type Partition = (s: FlowState, label: string) => Promise<Value>
/** `typeof` results that an opaque partition cannot have. */
const excluded = new WeakMap<Value, ReadonlySet<string>>()
export const excludesType = (v: Value, name: string): boolean => excluded.get(v)?.has(name) === true

const without = (v: Value, names: readonly string[]): Value => {
  excluded.set(v, new Set(names))
  return v
}

export const inJavaScript = (node: TsNode): boolean => languageOf(node.getSourceFile().fileName)?.id === "js"

/** True for a JavaScript parameter with no JSDoc type and no inferred type. */
export const isUntyped = (m: FloatModel, p: ParameterDeclaration, type: Type): boolean =>
  !m.runtimeCheck && p.type === undefined && !p.dotDotDotToken && m.ts.isIdentifier(p.name) && (type.flags & m.ts.TypeFlags.Any) !== 0 && inJavaScript(p)

const number =
  (m: FloatModel): Partition =>
  async (_s, label) =>
    value({ kind: "number", scalar: m.fresh(label, "Float64", true) })

/** Partitions for number, string, boolean, null or undefined, and any other value. */
export const allKinds = (m: FloatModel): readonly Partition[] => [
  number(m),
  async (s, label) => {
    const length = m.fresh(`${label}.length`, "Float64", true)
    s.domains.push(all([term("integer", length), term("ge", length, ZERO), term("le", length, literal(Number.MAX_SAFE_INTEGER))]))
    return value({ kind: "string", length, key: `string:${m.nextValue}`, tag: m.fresh(`${label} identity tag`, "Float64", true) })
  },
  async (_s, label) => value({ kind: "bool", scalar: m.fresh(label, "Bool", true) }),
  // Null and undefined share one partition. Both stay symbolic, because the rule
  // on constant results must not report each operator that undefined can reach.
  async (s, label) => {
    const nil = m.fresh(`${label} is null`, "Bool", true)
    const undef = m.fresh(`${label} is undefined`, "Bool", true)
    s.domains.push(any([nil, undef]), not(term("and", nil, undef)))
    return value({ kind: "nil" }, nil, undef)
  },
  async (_s, label) => without(value(m.unknown(label), FALSE, FALSE), ["number", "string", "boolean"]),
]

/** Two partitions: a number, or any other value. The second one has no numeric
 * model, so each rule that needs a number reports it with a reason. */
export const numberOrOther = (m: FloatModel): readonly Partition[] => [
  number(m),
  async (s, label) => {
    const other = m.unknown(label)
    s.domains.push(not(term("and", other.nil, other.undef)))
    return without(other, ["number"])
  },
]
