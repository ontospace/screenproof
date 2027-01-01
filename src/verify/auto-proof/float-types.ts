// Intrinsic collection types not provided by the compact data-flow ambient library.
import type { TsNode } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import { all, literal, term, validLength, ZERO, type Term } from "./float-terms"

export const typedWidths: Readonly<Record<string, number>> = {
  Int8Array: 1,
  Uint8Array: 1,
  Uint8ClampedArray: 1,
  Int16Array: 2,
  Uint16Array: 2,
  Float16Array: 2,
  Int32Array: 4,
  Uint32Array: 4,
  Float32Array: 4,
  Float64Array: 8,
  BigInt64Array: 8,
  BigUint64Array: 8,
}
export const lengthDomain = (length: Term, typedLimit?: number): Term =>
  typedLimit === undefined ? validLength(length) : all([term("integer", length), term("ge", length, ZERO), term("le", length, literal(typedLimit))])

export const typedArrayAnnotation = async (p: DataflowProgram, node: import("../../lang/ts").TypeNode, seen = new Set<TsNode>()): Promise<string | undefined> => {
  if (seen.has(node)) return undefined
  seen.add(node)
  const { ts } = p
  if (ts.isParenthesizedTypeNode(node)) return await typedArrayAnnotation(p, node.type, seen)
  if (!ts.isTypeReferenceNode(node) || !ts.isIdentifier(node.typeName)) return undefined
  const sym = await p.symbolOf(node.typeName)
  const decl = sym?.declarations?.[0]
  if (decl !== undefined && ts.isTypeAliasDeclaration(decl)) return await typedArrayAnnotation(p, decl.type, seen)
  if (decl !== undefined) return undefined
  return Object.hasOwn(typedWidths, node.typeName.text) ? node.typeName.text : undefined
}

export const collectionTypes = new Set([
  "Array",
  "ReadonlyArray",
  "Int8Array",
  "Uint8Array",
  "Uint8ClampedArray",
  "Int16Array",
  "Uint16Array",
  "Int32Array",
  "Uint32Array",
  "Float32Array",
  "Float64Array",
  "BigInt64Array",
  "BigUint64Array",
])
