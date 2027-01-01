// TypeScript loader and hook-order helper predicates for React AST lowering.
import type { TsModule, TsNode } from "./lower-effects"

export const KNOWN_BUILTIN_HOOKS = new Set([
  "useState",
  "useReducer",
  "useEffect",
  "useLayoutEffect",
  "useRef",
  "useMemo",
  "useCallback",
  "useContext",
  "useSyncExternalStore",
  "useId",
  "useTransition",
  "useDeferredValue",
  "useImperativeHandle",
  "useDebugValue",
])

let cachedTs: TsModule | null | undefined

export const loadTs = async (): Promise<TsModule | undefined> => {
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const mod = await import("typescript")
    const resolved = (mod as { readonly default?: TsModule }).default ?? mod
    cachedTs = resolved
    return resolved
  } catch {
    cachedTs = null
    return undefined
  }
}

export const normalizeHookName = (raw: string): string => (raw.startsWith("React.use") ? raw.slice("React.".length) : raw)

export const getCalleeText = (ts: TsModule, sf: import("typescript").SourceFile, expr: import("typescript").Expression): string =>
  ts.isIdentifier(expr) ? expr.text : ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression) ? `${expr.expression.text}.${expr.name.text}` : expr.getText(sf)

const earlyExitCache = new WeakMap<TsNode, boolean>()
const firstEarlyExitIfIdxCache = new WeakMap<TsNode, number>()

export const statementMayEarlyExit = (ts: TsModule, node: TsNode): boolean => {
  const hit = earlyExitCache.get(node)
  if (hit !== undefined) return hit
  if (
    ts.isArrowFunction(node) ||
    ts.isFunctionExpression(node) ||
    ts.isFunctionDeclaration(node) ||
    ts.isMethodDeclaration(node) ||
    ts.isClassDeclaration(node) ||
    ts.isGetAccessorDeclaration(node) ||
    ts.isSetAccessorDeclaration(node) ||
    ts.isConstructorDeclaration(node)
  ) {
    earlyExitCache.set(node, false)
    return false
  }
  if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) {
    earlyExitCache.set(node, true)
    return true
  }
  let found = false
  ts.forEachChild(node, (ch) => {
    if (!found && statementMayEarlyExit(ts, ch)) found = true
  })
  earlyExitCache.set(node, found)
  return found
}

const getFirstEarlyExitIfIdx = (ts: TsModule, block: import("typescript").Block): number => {
  const hit = firstEarlyExitIfIdxCache.get(block)
  if (hit !== undefined) return hit
  let first = Number.POSITIVE_INFINITY
  for (let i = 0; i < block.statements.length; i += 1) {
    const stmt = block.statements[i]
    if (
      stmt !== undefined &&
      ts.isIfStatement(stmt) &&
      (statementMayEarlyExit(ts, stmt.thenStatement) || (stmt.elseStatement !== undefined && statementMayEarlyExit(ts, stmt.elseStatement)))
    ) {
      first = i
      break
    }
  }
  firstEarlyExitIfIdxCache.set(block, first)
  return first
}

export const isConditionalAncestor = (ts: TsModule, node: TsNode, boundary: TsNode): boolean => {
  let prev: TsNode = node
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isBlock(cur)) {
      const firstExit = getFirstEarlyExitIfIdx(ts, cur)
      if (firstExit < cur.statements.length) {
        const idx = cur.statements.findIndex((s) => s === prev || (prev.pos >= s.pos && prev.end <= s.end))
        if (firstExit < idx) return true
      }
    }
    if (cur === boundary) break
    if (ts.isConditionalExpression(cur)) {
      if (cur.condition !== prev) return true
    } else if (ts.isBinaryExpression(cur)) {
      const k = cur.operatorToken.kind
      if ((k === ts.SyntaxKind.AmpersandAmpersandToken || k === ts.SyntaxKind.BarBarToken || k === ts.SyntaxKind.QuestionQuestionToken) && cur.left !== prev) return true
    } else if (
      ts.isIfStatement(cur) ||
      ts.isForStatement(cur) ||
      ts.isForOfStatement(cur) ||
      ts.isForInStatement(cur) ||
      ts.isWhileStatement(cur) ||
      ts.isDoStatement(cur) ||
      ts.isSwitchStatement(cur)
    ) {
      return true
    }
    prev = cur
    cur = cur.parent
  }
  return false
}

const unwrapParens = (ts: TsModule, e: import("typescript").Expression): import("typescript").Expression => (ts.isParenthesizedExpression(e) ? unwrapParens(ts, e.expression) : e)

const isRefCurrentProp = (ts: TsModule, n: TsNode, refName: string): boolean =>
  ts.isPropertyAccessExpression(n) && n.name.text === "current" && ts.isIdentifier(n.expression) && n.expression.text === refName

const isNullishNode = (ts: TsModule, n: TsNode): boolean => n.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(n) && n.text === "undefined")

const isEqKind = (ts: TsModule, k: import("typescript").SyntaxKind): boolean => k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken

const isRefAndNull = (ts: TsModule, a: TsNode, b: TsNode, refName: string): boolean => isRefCurrentProp(ts, a, refName) && isNullishNode(ts, b)

const isNullishCompare = (ts: TsModule, e: import("typescript").BinaryExpression, refName: string): boolean =>
  isEqKind(ts, e.operatorToken.kind) && (isRefAndNull(ts, e.left, e.right, refName) || isRefAndNull(ts, e.right, e.left, refName))

const isNegatedRefCurrent = (ts: TsModule, e: import("typescript").Expression, refName: string): boolean =>
  ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken && isRefCurrentProp(ts, e.operand, refName)

const isLazyInitCond = (ts: TsModule, raw: import("typescript").Expression, refName: string): boolean => {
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
export const isRefLazyInitWrite = (ts: TsModule, assignNode: import("typescript").BinaryExpression, refName: string, boundary: TsNode): boolean =>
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
export const isIdempotentLatestRefSync = (ts: TsModule, assignNode: import("typescript").BinaryExpression, refName: string): boolean => {
  if (assignNode.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return false
  if (exprMentionsIdent(ts, assignNode.right, refName)) return false
  return !hasTopLevelCall(ts, assignNode.right)
}
