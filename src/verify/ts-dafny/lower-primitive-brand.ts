import type { TsModule, TsNode } from "../ast-utils"

type Intersection = import("typescript").IntersectionTypeNode
type TypeNode = import("typescript").TypeNode

/** A scalar cannot carry own properties. A readonly key named by a declared,
 * unique symbol acts only as a brand on the direct primitive carrier. Retain
 * that primitive's full runtime domain and reject intersections with
 * observable fields or contradictory marker types. */
export const primitiveBrandCarrier = (ts: TsModule, node: Intersection, symbol: ((node: TsNode) => string | undefined) | undefined): TypeNode | undefined => {
  if (!symbol) return undefined
  const primitives = new Set([ts.SyntaxKind.NumberKeyword, ts.SyntaxKind.BigIntKeyword, ts.SyntaxKind.StringKeyword, ts.SyntaxKind.BooleanKeyword])
  const carriers = node.types.filter((part) => primitives.has(part.kind))
  if (carriers.length !== 1) return undefined
  const carrier = carriers[0]!
  const markers = new Map<string, string>()
  for (const part of node.types) {
    if (part === carrier) continue
    if (!ts.isTypeLiteralNode(part) || part.members.length === 0) return undefined
    for (const member of part.members) {
      if (!ts.isPropertySignature(member) || !member.type || !ts.isComputedPropertyName(member.name) || member.questionToken) return undefined
      if (!member.modifiers?.some((modifier) => modifier.kind === ts.SyntaxKind.ReadonlyKeyword)) return undefined
      if (member.type.kind !== ts.SyntaxKind.NeverKeyword && !ts.isLiteralTypeNode(member.type)) return undefined
      const key = symbol(member.name.expression)
      if (key === undefined) return undefined
      const value = member.type.getText()
      if (markers.has(key) && markers.get(key) !== value) return undefined
      markers.set(key, value)
    }
  }
  return carrier
}
