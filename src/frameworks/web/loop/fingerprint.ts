import { Builtin, Closure, ListValue, RecordValue, Scope, Unknown, isScalar } from "../storage/values"
import type { Node } from "../../../lang/ts"

export type HostFingerprint = (value: object) => readonly unknown[] | null | undefined

const number = (value: number): string => (Object.is(value, -0) ? "-0" : String(value))

export const primitiveSignature = (value: unknown): readonly unknown[] | undefined => {
  if (value === null) return ["null"]
  switch (typeof value) {
    case "undefined":
      return ["undefined"]
    case "number":
      return ["number", number(value)]
    case "bigint":
      return ["bigint", value.toString()]
    case "boolean":
      return ["boolean", value]
    case "string":
      return ["string", value]
    default:
      return undefined
  }
}

class UnknownState extends Error {}

export const stateFingerprint = (roots: readonly unknown[], site: (node: Node) => string, host: HostFingerprint, numberSlots: ReadonlySet<string>): string | undefined => {
  const objects = new Map<object, number>()
  const encode = (value: unknown): unknown => {
    const atom = primitiveSignature(value)
    if (atom !== undefined) return atom
    if (typeof value !== "object" || value === null || value instanceof Unknown) throw new UnknownState()
    if (isScalar(value as Parameters<typeof isScalar>[0])) {
      const scalar = value as import("../storage/values").Scalar
      if (scalar.weak) throw new UnknownState()
      return primitiveSignature(scalar.raw)
    }
    const before = objects.get(value)
    if (before !== undefined) return ["ref", before]
    if (objects.size >= 350) throw new UnknownState()
    const id = objects.size
    objects.set(value, id)
    const result = (kind: string, fields: readonly unknown[]): unknown => [kind, id, fields.map(encode)]
    const custom = host(value)
    if (custom === null) throw new UnknownState()
    if (custom !== undefined) return result("host", custom)
    if (Array.isArray(value)) return result("list", value)
    if (value instanceof Scope) {
      return result("bindings", [
        value.parent,
        [...value.bindings.entries()].map(([key, bound]) => [
          key,
          bound.readonly,
          numberSlots.has(key) && bound.value !== undefined && isScalar(bound.value) && typeof bound.value.raw === "number" ? "closed numeric cell" : bound.value,
        ]),
      ])
    }
    if (value instanceof Closure) {
      return result("closure", [site(value.node), value.asynchronous, value.scope, value.lexicalThis])
    }
    if (value instanceof Builtin) {
      if (value.name === "bound") throw new UnknownState()
      return result("builtin", [value.name, value.receiver])
    }
    if (value instanceof ListValue) return result("array", [value.elements, [...value.properties.entries()]])
    if (value instanceof RecordValue) return result("object", [value.type, [...value.properties.entries()]])
    throw new UnknownState()
  }
  try {
    return JSON.stringify(roots.map(encode))
  } catch (error) {
    if (!(error instanceof UnknownState)) throw error
    return undefined
  }
}
