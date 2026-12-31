// lemmascript-exempt(io-adapter): TypeScript loader and hook-order helper predicates for React AST lowering.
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
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isBlock(cur)) {
      const firstExit = getFirstEarlyExitIfIdx(ts, cur)
      if (firstExit < cur.statements.length) {
        const idx = cur.statements.findIndex((s) => s === node || (node.pos >= s.pos && node.end <= s.end))
        if (firstExit < idx) return true
      }
    }
    if (cur === boundary) break
    if (
      ts.isIfStatement(cur) ||
      ts.isConditionalExpression(cur) ||
      ts.isForStatement(cur) ||
      ts.isForOfStatement(cur) ||
      ts.isForInStatement(cur) ||
      ts.isWhileStatement(cur) ||
      ts.isDoStatement(cur) ||
      ts.isSwitchStatement(cur)
    )
      return true
    if (ts.isBinaryExpression(cur) && (cur.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || cur.operatorToken.kind === ts.SyntaxKind.BarBarToken)) return true
    cur = cur.parent
  }
  return false
}
