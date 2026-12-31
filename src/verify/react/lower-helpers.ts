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

export const statementMayEarlyExit = (ts: TsModule, node: TsNode): boolean => {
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
    return false
  }
  if (ts.isReturnStatement(node) || ts.isThrowStatement(node)) return true
  let found = false
  ts.forEachChild(node, (ch) => {
    if (!found && statementMayEarlyExit(ts, ch)) found = true
  })
  return found
}

export const isConditionalAncestor = (ts: TsModule, node: TsNode, boundary: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  let seenReturn = false
  while (cur !== undefined) {
    if (ts.isBlock(cur)) {
      const idx = cur.statements.findIndex((s) => s === node || (node.getStart() >= s.getStart() && node.getEnd() <= s.getEnd()))
      for (let i = 0; i < idx; i += 1) {
        const stmt = cur.statements[i]
        if (
          stmt !== undefined &&
          ts.isIfStatement(stmt) &&
          (statementMayEarlyExit(ts, stmt.thenStatement) || (stmt.elseStatement !== undefined && statementMayEarlyExit(ts, stmt.elseStatement)))
        ) {
          seenReturn = true
        }
      }
    }
    if (seenReturn) return true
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
