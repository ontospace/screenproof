// lemmascript-exempt(io-adapter): Local container tracking and scoped state-restore helpers for P23 prototype pollution analysis.

export const unwrapExpr = (ts: typeof import("typescript"), e: import("typescript").Expression): import("typescript").Expression =>
  ts.isNonNullExpression(e) || ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e) ? unwrapExpr(ts, e.expression) : e

export const isLocalPlainInit = (ts: typeof import("typescript"), e: import("typescript").Expression): boolean => ts.isObjectLiteralExpression(unwrapExpr(ts, e))

export const isLocalMapGet = (ts: typeof import("typescript"), e: import("typescript").Expression, localMaps: ReadonlySet<string>): boolean => {
  const i = unwrapExpr(ts, e)
  return (
    ts.isCallExpression(i) &&
    ts.isPropertyAccessExpression(i.expression) &&
    i.expression.name.text === "get" &&
    ts.isIdentifier(i.expression.expression) &&
    localMaps.has(i.expression.expression.text)
  )
}

const MAP_SAFE_METHODS = new Set(["get", "has", "delete", "clear", "keys", "values", "entries", "forEach", "size"])

export const isFreshObjectMapInScope = (ts: typeof import("typescript"), scope: import("typescript").Node, mapName: string): boolean => {
  let ok = true
  const check = (n: import("typescript").Node): void => {
    if (!ok) return
    if (ts.isIdentifier(n) && n.text === mapName && n.parent !== undefined && !(ts.isVariableDeclaration(n.parent) && n.parent.name === n)) {
      const p = n.parent
      if (ts.isPropertyAccessExpression(p) && p.expression === n) {
        const m = p.name.text
        if (m === "set" && p.parent && ts.isCallExpression(p.parent) && p.parent.expression === p) {
          const val = p.parent.arguments[1]
          if (p.parent.arguments.length !== 2 || val === undefined || !isLocalPlainInit(ts, val)) ok = false
          return
        }
        if (MAP_SAFE_METHODS.has(m)) return
      }
      ok = false
      return
    }
    ts.forEachChild(n, check)
  }
  check(scope)
  return ok
}

export const isEmptyNewMap = (ts: typeof import("typescript"), e: import("typescript").Expression): boolean => {
  const i = unwrapExpr(ts, e)
  return ts.isNewExpression(i) && ts.isIdentifier(i.expression) && i.expression.text === "Map" && (i.arguments === undefined || i.arguments.length === 0)
}

export const restoreBoolSet = (target: Set<string>, saved: ReadonlyMap<string, boolean>): void => {
  for (const [k, was] of saved) {
    if (was) target.add(k)
    else target.delete(k)
  }
}

export const restoreMap = <V>(target: Map<string, V>, saved: ReadonlyMap<string, V | undefined>): void => {
  for (const [k, prev] of saved) {
    if (prev === undefined) target.delete(k)
    else target.set(k, prev)
  }
}
