import { forEachAsync, forEachChildAsync } from "../../lang/ts/async"
import type { TsExpression, TsModule, TsNode, TsSourceFile } from "../ast-utils"

export const memberUses = (ts: TsModule) => {
  const wrapped = (node: TsNode, parent: TsNode): boolean =>
    (ts.isParenthesizedExpression(parent) ||
      ts.isAsExpression(parent) ||
      ts.isSatisfiesExpression(parent) ||
      ts.isTypeAssertionExpression(parent) ||
      ts.isNonNullExpression(parent)) &&
    parent.expression === node
  const valueUse = (node: TsNode): TsNode => {
    let current = node
    while (current.parent && wrapped(current, current.parent)) current = current.parent
    return current
  }
  const writes = (node: TsNode): boolean => {
    const use = valueUse(node)
    const parent = use.parent
    if (!parent) return false
    if (ts.isBinaryExpression(parent))
      return parent.left === use && parent.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && parent.operatorToken.kind <= ts.SyntaxKind.LastAssignment
    if (ts.isDeleteExpression(parent)) return parent.expression === use
    if (ts.isPrefixUnaryExpression(parent) || ts.isPostfixUnaryExpression(parent))
      return parent.operator === ts.SyntaxKind.PlusPlusToken || parent.operator === ts.SyntaxKind.MinusMinusToken
    if (ts.isForInStatement(parent) || ts.isForOfStatement(parent)) return parent.initializer === use
    if (
      (ts.isPropertyAssignment(parent) && parent.initializer === use) ||
      ts.isArrayLiteralExpression(parent) ||
      ts.isObjectLiteralExpression(parent) ||
      ts.isSpreadAssignment(parent) ||
      ts.isSpreadElement(parent)
    )
      return writes(parent)
    return false
  }
  return { valueUse, writes }
}

/** A runtime enum object may escape or have a property changed, even when
 * TypeScript accepts its uses through a cast. Stop folding reads of that object. */
export const mutableEnumObjects = async (
  ts: TsModule,
  sources: readonly TsSourceFile[],
  binding: (expr: TsExpression) => string | undefined | Promise<string | undefined>
): Promise<ReadonlySet<string>> => {
  const mutable = new Set<string>()
  const { valueUse, writes } = memberUses(ts)
  const visit = async (node: TsNode): Promise<void> => {
    if (ts.isTypeNode(node) || ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) return
    const parent = node.parent
    const valueId =
      ts.isIdentifier(node) &&
      !(ts.isEnumDeclaration(parent) && parent.name === node) &&
      !(ts.isPropertyAccessExpression(parent) && parent.name === node) &&
      !(ts.isPropertyAssignment(parent) && parent.name === node)
    if (valueId || ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
      const site = await binding(node)
      if (site !== undefined) {
        const use = valueUse(node)
        const member = use.parent
        const lookup = (ts.isPropertyAccessExpression(member) || ts.isElementAccessExpression(member)) && member.expression === use
        if (!lookup || writes(member)) mutable.add(site)
      }
    }
    await forEachChildAsync(node, visit)
  }
  await forEachAsync(sources, visit)
  return mutable
}
