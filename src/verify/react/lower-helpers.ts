// Ref helpers retained for the separate deep React-tree adapter.
import type { TsModule, TsNode } from "../ast-utils"

const unwrapParens = (ts: TsModule, e: import("../../lang/ts").Expression): import("../../lang/ts").Expression =>
  ts.isParenthesizedExpression(e) ? unwrapParens(ts, e.expression) : e

const isRefCurrentProp = (ts: TsModule, n: TsNode, refName: string): boolean =>
  ts.isPropertyAccessExpression(n) && n.name.text === "current" && ts.isIdentifier(n.expression) && n.expression.text === refName

const isNullishNode = (ts: TsModule, n: TsNode): boolean => n.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(n) && n.text === "undefined")

const isEqKind = (ts: TsModule, k: import("../../lang/ts").SyntaxKind): boolean => k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken

const isRefAndNull = (ts: TsModule, a: TsNode, b: TsNode, refName: string): boolean => isRefCurrentProp(ts, a, refName) && isNullishNode(ts, b)

const isNullishCompare = (ts: TsModule, e: import("../../lang/ts").BinaryExpression, refName: string): boolean =>
  isEqKind(ts, e.operatorToken.kind) && (isRefAndNull(ts, e.left, e.right, refName) || isRefAndNull(ts, e.right, e.left, refName))

const isNegatedRefCurrent = (ts: TsModule, e: import("../../lang/ts").Expression, refName: string): boolean =>
  ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken && isRefCurrentProp(ts, e.operand, refName)

const isLazyInitCond = (ts: TsModule, raw: import("../../lang/ts").Expression, refName: string): boolean => {
  const e = unwrapParens(ts, raw)
  if (isNegatedRefCurrent(ts, e, refName)) return true
  return ts.isBinaryExpression(e) && isNullishCompare(ts, e, refName)
}

const isLazyIfNode = (ts: TsModule, n: TsNode, refName: string): boolean => ts.isIfStatement(n) && isLazyInitCond(ts, n.expression, refName)

const hasEnclosingLazyIf = (ts: TsModule, start: TsNode | undefined, refName: string, boundary: TsNode): boolean => {
  let cur: TsNode | undefined = start
  while (cur !== undefined && cur !== boundary) {
    if (isLazyIfNode(ts, cur, refName)) return true
    cur = cur.parent
  }
  return false
}

/** Return true if `assignNode` (`ref.current = ...` or `ref.current ??= ...`) is inside a React-allowed lazy-init guard. */
export const isRefLazyInitWrite = (ts: TsModule, assignNode: import("../../lang/ts").BinaryExpression, refName: string, boundary: TsNode): boolean =>
  assignNode.operatorToken.kind === ts.SyntaxKind.QuestionQuestionEqualsToken || hasEnclosingLazyIf(ts, assignNode.parent, refName, boundary)

const exprMentionsIdent = (ts: TsModule, root: TsNode, ident: string): boolean => {
  let hit = false
  const visit = (n: TsNode): void => {
    if (hit) return
    if (ts.isIdentifier(n) && n.text === ident) hit = true
    else ts.forEachChild(n, visit)
  }
  visit(root)
  return hit
}

const isFnExprNode = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n)
const isCallOrNew = (ts: TsModule, n: TsNode): boolean => ts.isCallExpression(n) || ts.isNewExpression(n)

const hasTopLevelCall = (ts: TsModule, root: TsNode): boolean => {
  let hit = false
  const visit = (n: TsNode): void => {
    if (hit || isFnExprNode(ts, n)) return
    if (isCallOrNew(ts, n)) hit = true
    else ts.forEachChild(n, visit)
  }
  visit(root)
  return hit
}

/** Return true for idempotent latest-value / latest-callback ref sync (`onCloseRef.current = onClose`, `if (data) lastData.current = data`). */
export const isIdempotentLatestRefSync = (ts: TsModule, assignNode: import("../../lang/ts").BinaryExpression, refName: string): boolean => {
  if (assignNode.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return false
  if (exprMentionsIdent(ts, assignNode.right, refName)) return false
  return !hasTopLevelCall(ts, assignNode.right)
}
