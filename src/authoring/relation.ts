import type * as TS from "typescript"
import { unwrapExpr } from "../verify/ast-utils"
import { and, eq, ge, gt, implies, int, le, lt, not, or, variable, type Integer, type Obligation, type Predicate } from "./terms"

type Comparator = TS.ArrowFunction | TS.FunctionExpression | TS.FunctionDeclaration

/**
 * Lower the equivalence laws for a pure binary predicate over two plain records
 * with required, safe-integer fields. The caller supplies that input contract.
 * No rounding, accessors, global bindings, or implicit coercion are modeled.
 * A separate React check tests the stronger condition that accepting the pair
 * preserves the actual render. Equivalence alone does not establish that.
 */
export const integerRecordEquivalence = (ts: typeof TS, fn: Comparator): Obligation | undefined => {
  if (fn.parameters.length !== 2 || !fn.body || fn.asteriskToken || fn.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) return undefined
  const params = fn.parameters.map((p) => (ts.isIdentifier(p.name) && !p.initializer && !p.dotDotDotToken && !p.questionToken ? p.name.text : undefined))
  if (params.includes(undefined) || params[0] === params[1]) return undefined
  const body = ts.isBlock(fn.body) ? (fn.body.statements.length === 1 && ts.isReturnStatement(fn.body.statements[0]!) ? fn.body.statements[0]!.expression : undefined) : fn.body
  if (!body) return undefined
  const fields = new Map<string, Integer>()
  const relation = (left: string, right: string) => {
    const integer = (input: TS.Expression): Integer | undefined => {
      const e = unwrapExpr(ts, input)
      if (ts.isNumericLiteral(e)) return int(Number(e.text))
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand)) return int(-Number(e.operand.text))
      if (!ts.isPropertyAccessExpression(e) || e.questionDotToken || !ts.isIdentifier(e.expression) || !ts.isIdentifier(e.name)) return undefined
      const i = params.indexOf(e.expression.text)
      if (i === -1) return undefined
      const key = (i === 0 ? left : right) + "." + e.name.text
      const x = fields.get(key) ?? variable(key)
      fields.set(key, x)
      return x
    }
    const visit = (expression: TS.Expression, depth: number): Predicate | undefined => {
      if (depth > 96) return undefined
      const e = unwrapExpr(ts, expression)
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
        const operand = visit(e.operand, depth + 1)
        return operand && not(operand)
      }
      if (!ts.isBinaryExpression(e)) return undefined
      const op = e.operatorToken.kind,
        K = ts.SyntaxKind
      if (op === K.AmpersandAmpersandToken || op === K.BarBarToken) {
        const a = visit(e.left, depth + 1),
          b = visit(e.right, depth + 1)
        return a && b && (op === K.BarBarToken ? or(a, b) : and(a, b))
      }
      const a = integer(e.left),
        b = integer(e.right)
      if (!a || !b) return undefined
      switch (op) {
        case K.EqualsEqualsEqualsToken:
          return eq(a, b)
        case K.ExclamationEqualsEqualsToken:
          return not(eq(a, b))
        case K.LessThanToken:
          return lt(a, b)
        case K.LessThanEqualsToken:
          return le(a, b)
        case K.GreaterThanToken:
          return gt(a, b)
        case K.GreaterThanEqualsToken:
          return ge(a, b)
        default:
          return undefined
      }
    }
    return visit(body, 0)
  }
  const xx = relation("x", "x"),
    xy = relation("x", "y"),
    yx = relation("y", "x"),
    yz = relation("y", "z"),
    xz = relation("x", "z")
  if (!xx || !xy || !yx || !yz || !xz || fields.size === 0) return undefined
  const assume = [...fields.values()].map((field) => and(ge(field, Number.MIN_SAFE_INTEGER), le(field, Number.MAX_SAFE_INTEGER)))
  return { assume, ensure: and(xx, and(implies(xy, yx), implies(and(xy, yz), xz))) }
}
