import { unwrapExpr } from "../ast-utils"
import { type TsModule, escapeSmtString, compileRegexToSmtRe, isStrLitNode } from "./guards"

export const replaceAllGuard = (ts: TsModule, pat: import("../../lang/ts").Expression, repText: string): string | undefined =>
  isStrLitNode(ts, pat) && pat.text.length > 0 && !repText.includes(pat.text) ? `(not (str.contains k "${escapeSmtString(pat.text)}"))` : undefined

export const isNegatedClassBody = (body: string): boolean => body.startsWith("[^") && body.endsWith("]")

export const isGlobalCaseSensitive = (flags: string): boolean => flags.includes("g") && !flags.includes("i")

export const negatedGlobalClass = (text: string): string | undefined => {
  const slash = text.lastIndexOf("/")
  if (slash <= 0) return undefined
  const body = text.slice(1, slash)
  return isGlobalCaseSensitive(text.slice(slash + 1)) && isNegatedClassBody(body) ? `[${body.slice(2)}` : undefined
}

export const isEmptyRegexLit = (ts: TsModule, pat: import("../../lang/ts").Expression, repText: string): pat is import("../../lang/ts").RegularExpressionLiteral =>
  repText.length === 0 && ts.isRegularExpressionLiteral(pat)

export const replaceRegexGuard = (ts: TsModule, pat: import("../../lang/ts").Expression, repText: string): string | undefined => {
  const cls = isEmptyRegexLit(ts, pat, repText) ? negatedGlobalClass(pat.text) : undefined
  const inner = cls !== undefined ? compileRegexToSmtRe(cls) : undefined
  return inner === undefined ? undefined : `(str.in_re k (re.* ${inner}))`
}

export const isReplaceMethod = (m: string): boolean => m === "replace" || m === "replaceAll"

export const isNonEmptyStrLit = (ts: TsModule, e: import("../../lang/ts").Expression | undefined): e is import("../../lang/ts").StringLiteralLike => isStrLitNode(ts, e)

export const isValidReplaceArgs = (
  ts: TsModule,
  m: string,
  pat: import("../../lang/ts").Expression | undefined,
  rep: import("../../lang/ts").Expression | undefined
): rep is import("../../lang/ts").StringLiteralLike => isReplaceMethod(m) && pat !== undefined && isNonEmptyStrLit(ts, rep)

export const extractReplaceFromCall = (ts: TsModule, expr: import("../../lang/ts").CallExpression): string | undefined => {
  const m = ts.isPropertyAccessExpression(expr.expression) ? expr.expression.name.text : ""
  const pat = expr.arguments[0],
    rep = expr.arguments[1]
  return !isValidReplaceArgs(ts, m, pat, rep) ? undefined : m === "replaceAll" ? replaceAllGuard(ts, pat!, rep.text) : replaceRegexGuard(ts, pat!, rep.text)
}

/** Extract sound SMT-LIB2 string guard clauses produced by a `.replace(...)` / `.replaceAll(...)` initializer. */
export const extractReplaceGuardClause = (ts: TsModule, rawExpr: import("../../lang/ts").Expression): string | undefined => {
  const expr = unwrapExpr(ts, rawExpr)
  return ts.isCallExpression(expr) ? extractReplaceFromCall(ts, expr) : undefined
}
