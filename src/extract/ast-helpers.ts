// Shared TypeScript AST helper utilities reused across src/extract modules.
import { unwrapExpr, type TsModule } from "../verify/ast-utils"

type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression
type TsObj = import("typescript").ObjectLiteralExpression

/** Return the static property name text for an identifier, string, numeric, or no-sub template property name. */
export const propNameText = (ts: TsModule, name: import("typescript").PropertyName): string | undefined =>
  ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name) || ts.isNoSubstitutionTemplateLiteral(name) ? name.text : undefined

/** Return the initializer expression for a named property assignment on an object literal. */
export const getObjProp = (ts: TsModule, obj: TsObj, key: string): TsExpression | undefined => {
  for (const prop of obj.properties) {
    if (ts.isPropertyAssignment(prop) && propNameText(ts, prop.name) === key) return prop.initializer
  }
  return undefined
}

/** Extract a static string value from a string literal or no-substitution template literal (unwrapping assertions). */
export const getStringLiteral = (ts: TsModule, expr: TsExpression | undefined): string | undefined => {
  if (expr === undefined) return undefined
  const u = unwrapExpr(ts, expr)
  return ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u) ? u.text : undefined
}

/** Return the identifier or accessed property name for a call/new callee expression. */
export const getCalleeName = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (ts.isPropertyAccessExpression(u)) return u.name.text
  return undefined
}

/** Return the nearest enclosing function-like AST node, or the containing `SourceFile`. */
export const findEnclosingFunction = (ts: TsModule, node: TsNode, sf: TsSourceFile): TsNode => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isFunctionDeclaration(cur) || ts.isFunctionExpression(cur) || ts.isArrowFunction(cur) || ts.isMethodDeclaration(cur)) {
      return cur
    }
    cur = cur.parent
  }
  return sf
}
