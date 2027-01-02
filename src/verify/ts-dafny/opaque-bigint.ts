import { forEachChildAsync, someAsync } from "../../lang/ts/async"
import { questionTokenOf } from "../../lang/ts/compat"
import type { TsModule, TsNode } from "../ast-utils"
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"
import type { CheckerIndex } from "./module-symbols"

type Alias = import("../../lang/ts").TypeAliasDeclaration
type Class = import("../../lang/ts").ClassDeclaration
type Symbol = import("../../lang/ts").Symbol
type Checker = import("../../lang/ts").TypeChecker

/** A private, unconstructible, ambient class can serve as a nominal type
 * marker. It cannot contribute observable properties of its own. */
const privateMarker = (ts: TsModule, declaration: Class): boolean => {
  const { modifiers, members } = declaration
  if (modifiers?.[0]?.kind !== ts.SyntaxKind.DeclareKeyword || declaration.heritageClauses || declaration.typeParameters) return false
  const abstract = modifiers.length === 2 && modifiers[1]?.kind === ts.SyntaxKind.AbstractKeyword
  if (abstract ? members.length !== 1 : modifiers.length !== 1 || members.length !== 2) return false
  const ctor = members.find(ts.isConstructorDeclaration)
  const marker = members.find(ts.isPropertyDeclaration)
  if (!abstract && (!ctor || ctor.parameters.length || ctor.modifiers?.length !== 1 || ctor.modifiers[0]?.kind !== ts.SyntaxKind.PrivateKeyword)) return false
  if (!marker || questionTokenOf(marker) || marker.initializer || marker.type?.kind !== ts.SyntaxKind.BigIntKeyword || !ts.isIdentifier(marker.name)) return false
  return (
    marker.modifiers?.length === 2 &&
    marker.modifiers.some((m) => m.kind === ts.SyntaxKind.PrivateKeyword) &&
    marker.modifiers.some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword)
  )
}

const bigintTag = async (ts: TsModule, node: import("../../lang/ts").TypeLiteralNode, checker: Checker): Promise<boolean> => {
  const member = node.members[0]
  if (node.members.length !== 1 || !member || !ts.isPropertySignature(member) || !member.type || !ts.isComputedPropertyName(member.name)) return false
  if (questionTokenOf(member) || member.modifiers?.length !== 1 || member.modifiers[0]?.kind !== ts.SyntaxKind.ReadonlyKeyword) return false
  const key = member.name.expression
  if (!ts.isPropertyAccessExpression(key) || key.name.text !== "toStringTag" || !ts.isIdentifier(key.expression) || key.expression.text !== "Symbol") return false
  const symbol = await checker.resolveName(key.expression.text, key.expression, ts.SymbolFlags.Value | ts.SymbolFlags.Alias, false)
  if (symbol?.declarations?.some((d) => d.getSourceFile().fileName !== SYNTHETIC_LIB_PATH)) return false
  return ts.isLiteralTypeNode(member.type) && ts.isStringLiteral(member.type.literal) && member.type.literal.text === "BigInt"
}

/** The representation annotation alone is insufficient. Check both directions
 * of the module's bridge to the native primitive. An assertion has no runtime
 * effect, so a conversion from an object, Number, any or unknown is invalid. */
const scalarBridge = async (ts: TsModule, checker: Checker, alias: Symbol, file: TsNode, marker: Class, ref: TsNode): Promise<boolean> => {
  let wraps = false
  let unwraps = false
  let invalid = false
  const visit = async (node: TsNode): Promise<void> => {
    // An ambient class emits nothing. Reject subclasses, leaked constructors,
    // and additional aliases that could supply an object at runtime.
    if (ts.isIdentifier(node) && node !== marker.name && node !== ref && (await checker.getSymbolAtLocation(node))?.declarations?.includes(marker)) invalid = true
    if (ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
      const types = ts.isIntersectionTypeNode(node.type) ? node.type.types : [node.type]
      if (await someAsync(types, async (t) => ts.isTypeReferenceNode(t) && (await checker.getSymbolAtLocation(t.typeName)) === alias)) {
        const source = await checker.getTypeAtLocation(node.expression)
        if (types.length !== 2 || !types.some((t) => t.kind === ts.SyntaxKind.BigIntKeyword)) invalid = true
        else if (source.flags & (ts.TypeFlags.BigInt | ts.TypeFlags.BigIntLiteral)) wraps = true
        else if (source.aliasSymbol === alias) unwraps = true
        else invalid = true
      }
    }
    await forEachChildAsync(node, visit)
  }
  await visit(file)
  return wraps && unwraps && !invalid
}

export const hasOpaqueBigIntCarrier = async (ts: TsModule, node: Alias, index: CheckerIndex): Promise<boolean> => {
  const name = index.nodes.get(node.getSourceFile().fileName)?.get(node.name.getStart())
  if (!name || !ts.isTypeAliasDeclaration(name.parent)) return false
  const { type, typeParameters, parent } = name.parent
  if (!ts.isSourceFile(parent) || !ts.isExternalModule(parent) || typeParameters || !ts.isIntersectionTypeNode(type) || type.types.length !== 2) return false
  const ref = type.types.find(ts.isTypeReferenceNode)
  const tag = type.types.find(ts.isTypeLiteralNode)
  const { checker } = index.program
  if (!ref || ref.typeArguments || !tag || !(await bigintTag(ts, tag, checker))) return false
  const declarations = (await checker.getSymbolAtLocation(ref.typeName))?.declarations
  const marker = declarations?.[0]
  if (declarations?.length !== 1 || !marker || !ts.isClassDeclaration(marker) || marker.parent !== parent || !privateMarker(ts, marker)) return false
  const alias = await checker.getSymbolAtLocation(name)
  return alias?.declarations?.length === 1 && (await scalarBridge(ts, checker, alias, parent, marker, ref.typeName))
}
