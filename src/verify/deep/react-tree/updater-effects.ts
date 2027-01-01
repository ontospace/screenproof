// May-write transfer for values, ordinary calls and callbacks. Join every
// branch of a called helper, even when its condition is constant. Unknown
// effects, recursion or writable aliases invalidate the read-only fact.
import { someAsync } from "../../../lang/ts/async"
import type { Expression, Statement, Node, FunctionLikeDeclaration, CallExpression, VariableStatement } from "../../../lang/ts"
import type { DataflowProgram } from "../../ts-dataflow"
import { unwrapExpr } from "../../ast-utils"
import { updaterValues, simpleBinding } from "./updater-values"

export const updaterEffects = (p: DataflowProgram) => {
  const { ts } = p
  const origin = updaterValues(p)
  const checked = new Map<Node, boolean>()
  const declarations = async (s: VariableStatement): Promise<boolean> =>
    !!(s.declarationList.flags & ts.NodeFlags.Using) ||
    (await someAsync(s.declarationList.declarations, async (d) => !simpleBinding(p, d.name) || (!!d.initializer && (await evaluate(d.initializer)))))
  const action = async (stmt: Statement): Promise<boolean> => {
    if (ts.isBlock(stmt)) return await someAsync(stmt.statements, action)
    if (ts.isExpressionStatement(stmt)) return await evaluate(stmt.expression)
    if (ts.isVariableStatement(stmt)) return await declarations(stmt)
    // Abrupt completion cannot cause an identity bailout. A handler or
    // finally clause makes this summary unavailable (try is unsupported).
    if (ts.isThrowStatement(stmt)) return false
    if (ts.isReturnStatement(stmt)) return !!stmt.expression && (await evaluate(stmt.expression))
    if (ts.isIfStatement(stmt)) return (await evaluate(stmt.expression)) || (await action(stmt.thenStatement)) || (!!stmt.elseStatement && (await action(stmt.elseStatement)))
    return !ts.isEmptyStatement(stmt)
  }
  const visitFn = async (fn: FunctionLikeDeclaration): Promise<boolean> => {
    if (!fn.body || fn.asteriskToken || ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async || fn.parameters.some((arg) => !simpleBinding(p, arg.name) || arg.initializer))
      return true
    if (checked.has(fn)) return checked.get(fn)!
    checked.set(fn, true)
    const changes = ts.isBlock(fn.body) ? await action(fn.body) : await evaluate(fn.body)
    checked.set(fn, changes)
    return changes
  }
  const writes = async (node: CallExpression): Promise<boolean> => {
    const target = unwrapExpr(ts, node.expression)
    if ((await evaluate(target)) || (await someAsync(node.arguments, async (arg) => await evaluate(arg)))) return true
    const callee = await origin(target)
    if (typeof callee === "object" && callee.kind === "closure") return await visitFn(callee.fn)
    if (!ts.isPropertyAccessExpression(target)) return true
    const receiver = await origin(target.expression)
    const name = target.name.text
    if (receiver === "array") {
      if (name === "includes" || name === "indexOf" || name === "lastIndexOf") return node.arguments.length > 1
      const fn = node.arguments[0] && (await origin(node.arguments[0]))
      if (fn && typeof fn === "object" && fn.kind === "closure" && ["every", "some", "find", "map", "filter"].includes(name)) return await visitFn(fn.fn)
    }
    if (receiver === "date" && ["getTime", "getUTCFullYear", "getUTCMonth", "getUTCDate", "getFullYear", "getMonth", "getDate"].includes(name)) return false
    if (receiver === "formatter" && name === "formatToParts") return false
    if ((receiver === "number-api" && name === "parseInt") || (receiver === "date-api" && name === "UTC")) return false
    // The literal allocates a fresh receiver. exec only updates that
    // receiver's lastIndex, never an existing RegExp from the prior state.
    return !(ts.isRegularExpressionLiteral(unwrapExpr(ts, target.expression)) && name === "exec")
  }
  const evaluate = async (raw: Expression): Promise<boolean> => {
    const n = unwrapExpr(ts, raw)
    if (
      ts.isLiteralExpression(n) ||
      ts.isIdentifier(n) ||
      ts.isFunctionExpression(n) ||
      ts.isArrowFunction(n) ||
      [ts.SyntaxKind.ThisKeyword, ts.SyntaxKind.NullKeyword, ts.SyntaxKind.TrueKeyword, ts.SyntaxKind.FalseKeyword].includes(n.kind)
    )
      return false
    if (ts.isNonNullExpression(n) || ts.isTypeOfExpression(n) || ts.isVoidExpression(n)) return await evaluate(n.expression)
    if (ts.isPrefixUnaryExpression(n) && [ts.SyntaxKind.ExclamationToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.PlusToken].includes(n.operator)) return await evaluate(n.operand)
    if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) {
      if ((await p.symbolOf(ts.isPropertyAccessExpression(n) ? n.name : n))?.declarations?.some(ts.isGetAccessorDeclaration)) return true
      return (await evaluate(n.expression)) || (ts.isElementAccessExpression(n) && (await evaluate(n.argumentExpression)))
    }
    if (ts.isBinaryExpression(n) && ["===", "!==", "||", "&&", "??", ",", "+", "-", "*", "/", "%", "<", ">", "<=", ">="].includes(n.operatorToken.getText()))
      return (await evaluate(n.left)) || (await evaluate(n.right))
    if (ts.isConditionalExpression(n)) return (await evaluate(n.condition)) || (await evaluate(n.whenTrue)) || (await evaluate(n.whenFalse))
    if (ts.isCallExpression(n)) return await writes(n)
    if (ts.isNewExpression(n) && (await origin(n)) === "date") return (await evaluate(n.expression)) || (await someAsync(n.arguments ?? [], evaluate))
    if (ts.isObjectLiteralExpression(n))
      return await someAsync(n.properties, async (item) => {
        if (ts.isSpreadAssignment(item)) return await evaluate(item.expression)
        if (ts.isShorthandPropertyAssignment(item)) return !!item.objectAssignmentInitializer
        return !ts.isPropertyAssignment(item) || ts.isComputedPropertyName(item.name) || (await evaluate(item.initializer))
      })
    if (ts.isArrayLiteralExpression(n)) return await someAsync(n.elements, evaluate)
    return true
  }
  return { evaluate, declarations }
}
