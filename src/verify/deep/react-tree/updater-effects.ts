// May-write transfer for values, ordinary calls and callbacks. Join every
// branch of a called helper, even when its condition is constant. Unknown
// effects, recursion or writable aliases invalidate the read-only fact.
import type { Expression, Statement, Node, FunctionLikeDeclaration, CallExpression, VariableStatement } from "typescript"
import type { DataflowProgram } from "../../ts-dataflow"
import { unwrapExpr } from "../../ast-utils"
import { updaterValues, simpleBinding } from "./updater-values"

export const updaterEffects = (p: DataflowProgram) => {
  const { ts } = p
  const origin = updaterValues(p)
  const checked = new Map<Node, boolean>()
  const declarations = (s: VariableStatement): boolean =>
    !!(s.declarationList.flags & ts.NodeFlags.Using) || s.declarationList.declarations.some((d) => !simpleBinding(p, d.name) || (!!d.initializer && evaluate(d.initializer)))
  const action = (stmt: Statement): boolean => {
    if (ts.isBlock(stmt)) return stmt.statements.some(action)
    if (ts.isExpressionStatement(stmt)) return evaluate(stmt.expression)
    if (ts.isVariableStatement(stmt)) return declarations(stmt)
    // Abrupt completion cannot cause an identity bailout. A handler or
    // finally clause makes this summary unavailable (try is unsupported).
    if (ts.isThrowStatement(stmt)) return false
    if (ts.isReturnStatement(stmt)) return !!stmt.expression && evaluate(stmt.expression)
    if (ts.isIfStatement(stmt)) return evaluate(stmt.expression) || action(stmt.thenStatement) || (!!stmt.elseStatement && action(stmt.elseStatement))
    return !ts.isEmptyStatement(stmt)
  }
  const visitFn = (fn: FunctionLikeDeclaration): boolean => {
    if (!fn.body || fn.asteriskToken || ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async || fn.parameters.some((arg) => !simpleBinding(p, arg.name) || arg.initializer))
      return true
    if (checked.has(fn)) return checked.get(fn)!
    checked.set(fn, true)
    const changes = ts.isBlock(fn.body) ? action(fn.body) : evaluate(fn.body)
    checked.set(fn, changes)
    return changes
  }
  const writes = (node: CallExpression): boolean => {
    const target = unwrapExpr(ts, node.expression)
    if (evaluate(target) || node.arguments.some((arg) => evaluate(arg))) return true
    const callee = origin(target)
    if (typeof callee === "object" && callee.kind === "closure") return visitFn(callee.fn)
    if (!ts.isPropertyAccessExpression(target)) return true
    const receiver = origin(target.expression)
    const name = target.name.text
    if (receiver === "array") {
      if (name === "includes" || name === "indexOf" || name === "lastIndexOf") return node.arguments.length > 1
      const fn = node.arguments[0] && origin(node.arguments[0])
      if (fn && typeof fn === "object" && fn.kind === "closure" && ["every", "some", "find", "map", "filter"].includes(name)) return visitFn(fn.fn)
    }
    if (receiver === "date" && ["getTime", "getUTCFullYear", "getUTCMonth", "getUTCDate", "getFullYear", "getMonth", "getDate"].includes(name)) return false
    if (receiver === "formatter" && name === "formatToParts") return false
    if ((receiver === "number-api" && name === "parseInt") || (receiver === "date-api" && name === "UTC")) return false
    // The literal allocates a fresh receiver. exec only updates that
    // receiver's lastIndex, never an existing RegExp from the prior state.
    return !(ts.isRegularExpressionLiteral(unwrapExpr(ts, target.expression)) && name === "exec")
  }
  const evaluate = (raw: Expression): boolean => {
    const n = unwrapExpr(ts, raw)
    if (
      ts.isLiteralExpression(n) ||
      ts.isIdentifier(n) ||
      ts.isFunctionExpression(n) ||
      ts.isArrowFunction(n) ||
      [ts.SyntaxKind.ThisKeyword, ts.SyntaxKind.NullKeyword, ts.SyntaxKind.TrueKeyword, ts.SyntaxKind.FalseKeyword].includes(n.kind)
    )
      return false
    if (ts.isNonNullExpression(n) || ts.isTypeOfExpression(n) || ts.isVoidExpression(n)) return evaluate(n.expression)
    if (ts.isPrefixUnaryExpression(n) && [ts.SyntaxKind.ExclamationToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.PlusToken].includes(n.operator)) return evaluate(n.operand)
    if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) {
      if (p.symbolOf(ts.isPropertyAccessExpression(n) ? n.name : n)?.declarations?.some(ts.isGetAccessorDeclaration)) return true
      return evaluate(n.expression) || (ts.isElementAccessExpression(n) && evaluate(n.argumentExpression))
    }
    if (ts.isBinaryExpression(n) && ["===", "!==", "||", "&&", "??", ",", "+", "-", "*", "/", "%", "<", ">", "<=", ">="].includes(n.operatorToken.getText()))
      return evaluate(n.left) || evaluate(n.right)
    if (ts.isConditionalExpression(n)) return evaluate(n.condition) || evaluate(n.whenTrue) || evaluate(n.whenFalse)
    if (ts.isCallExpression(n)) return writes(n)
    if (ts.isNewExpression(n) && origin(n) === "date") return evaluate(n.expression) || !!n.arguments?.some(evaluate)
    if (ts.isObjectLiteralExpression(n))
      return n.properties.some((item) => {
        if (ts.isSpreadAssignment(item)) return evaluate(item.expression)
        if (ts.isShorthandPropertyAssignment(item)) return !!item.objectAssignmentInitializer
        return !ts.isPropertyAssignment(item) || ts.isComputedPropertyName(item.name) || evaluate(item.initializer)
      })
    if (ts.isArrayLiteralExpression(n)) return n.elements.some(evaluate)
    return true
  }
  return { evaluate, declarations }
}
