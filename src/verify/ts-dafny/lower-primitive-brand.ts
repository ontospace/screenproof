import { questionTokenOf } from "../../lang/ts/compat"
import type { TsModule, TsNode } from "../ast-utils"

type Intersection = import("../../lang/ts").IntersectionTypeNode
type TypeNode = import("../../lang/ts").TypeNode

/** A scalar cannot carry own properties. A readonly key named by a declared,
 * unique symbol acts only as a brand on the direct primitive carrier. Retain
 * that primitive's full runtime domain and reject intersections with
 * observable fields or contradictory marker types. */
export const primitiveBrandCarrier = async (
  ts: TsModule,
  node: Intersection,
  symbol: ((node: TsNode) => Promise<string | undefined>) | undefined
): Promise<TypeNode | undefined> => {
  const primitives = new Set([ts.SyntaxKind.NumberKeyword, ts.SyntaxKind.BigIntKeyword, ts.SyntaxKind.StringKeyword, ts.SyntaxKind.BooleanKeyword])
  const carriers = node.types.filter((part) => primitives.has(part.kind))
  if (carriers.length !== 1) return undefined
  const carrier = carriers[0]!
  const markers = new Map<string, string>()
  for (const part of node.types) {
    if (part === carrier) continue
    if (!ts.isTypeLiteralNode(part)) return undefined
    // `primitive & {}` (e.g. `Known | (string & {})`) imposes only non-nullishness,
    // which every primitive value already satisfies at runtime.
    if (part.members.length === 0) continue
    if (!symbol) return undefined
    for (const member of part.members) {
      if (!ts.isPropertySignature(member) || !member.type || !ts.isComputedPropertyName(member.name) || questionTokenOf(member)) return undefined
      if (!member.modifiers?.some((modifier) => modifier.kind === ts.SyntaxKind.ReadonlyKeyword)) return undefined
      if (member.type.kind !== ts.SyntaxKind.NeverKeyword && !ts.isLiteralTypeNode(member.type)) return undefined
      const key = await symbol(member.name.expression)
      if (key === undefined) return undefined
      const value = member.type.getText()
      if (markers.has(key) && markers.get(key) !== value) return undefined
      markers.set(key, value)
    }
  }
  return carrier
}
