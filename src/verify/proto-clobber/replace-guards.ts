import { unwrapExpr } from "../ast-utils"
import { type TsModule, escapeSmtString, isStrLitNode } from "./guards"
import { regexRemovalClause } from "./regex-smt"

/** True when no occurrence of `pattern` can be in the result. Text on both sides of a removed match can join to a new occurrence. */
const removesEvery = (pattern: string, replacement: string): boolean => {
  if (pattern.length === 0 || replacement.includes("$")) return false
  const shared = pattern.split("").some((unit) => replacement.includes(unit))
  return !shared && (pattern.length === 1 || replacement.length > 0)
}

const replaceClause = (ts: TsModule, method: string, pattern: import("../../lang/ts").Expression, replacement: string): string | undefined => {
  if (ts.isRegularExpressionLiteral(pattern)) return replacement.length === 0 ? regexRemovalClause(pattern.text) : undefined
  return method === "replaceAll" && isStrLitNode(ts, pattern) && removesEvery(pattern.text, replacement) ? `(not (str.contains k "${escapeSmtString(pattern.text)}"))` : undefined
}

/** Extract sound SMT-LIB2 string guard clauses produced by a `.replace(...)` / `.replaceAll(...)` initializer. */
export const extractReplaceGuardClause = (ts: TsModule, rawExpr: import("../../lang/ts").Expression): string | undefined => {
  const expr = unwrapExpr(ts, rawExpr)
  if (!ts.isCallExpression(expr) || !ts.isPropertyAccessExpression(expr.expression)) return undefined
  const method = expr.expression.name.text
  const [pattern, replacement] = expr.arguments
  return (method === "replace" || method === "replaceAll") && pattern !== undefined && isStrLitNode(ts, replacement)
    ? replaceClause(ts, method, pattern, replacement.text)
    : undefined
}
