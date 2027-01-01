// Shared CFG op types and expression/binding lowering helpers.
import { mapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode } from "../ast-utils"
import type { DataflowProgram } from "./program"

export type CfgOp =
  | {
      readonly kind: "def"
      readonly symbolId: string
      readonly name: string
      readonly node: TsNode
      readonly expr: TsExpression | undefined
      readonly awaited: boolean
      readonly fromCall?: boolean
      readonly literalBool?: boolean
      readonly literalNum?: number
      readonly literalStr?: string
    }
  | {
      readonly kind: "assign"
      readonly symbolId: string
      readonly name: string
      readonly node: TsNode
      readonly expr: TsExpression
      readonly awaited: boolean
      readonly propPath?: readonly string[]
      readonly fromCall?: boolean
      readonly isCompound?: boolean
    }
  | {
      readonly kind: "call"
      readonly node: TsNode
      readonly calleeExpr: TsExpression
      readonly calleeSymbolId?: string
      readonly args: readonly TsExpression[]
      readonly awaited: boolean
      readonly targetSymbolId?: string
    }
  | { readonly kind: "concurrent"; readonly node: TsNode; readonly branches: readonly (readonly CfgOp[])[] }
  | { readonly kind: "assume"; readonly node: TsNode; readonly condExpr: TsExpression; readonly negated: boolean }
  | { readonly kind: "return"; readonly node: TsNode; readonly expr?: TsExpression }
  | { readonly kind: "throw"; readonly node: TsNode; readonly expr?: TsExpression }
  | { readonly kind: "unmodeled"; readonly node: TsNode; readonly reason: string }

const PROMISE_COMBINATORS = new Set(["all", "allSettled", "race", "any"])
export const MUTATING_METHODS = new Set(["add", "delete", "clear", "set", "push", "pop", "shift", "unshift", "splice", "sort", "reverse", "assign"])

const readPropChain = (prog: DataflowProgram, expr: TsExpression): { base: TsExpression; propPath: string[]; hasDynamicIndex: boolean } => {
  const { ts } = prog
  const rev: string[] = []
  let hasDynamicIndex = false
  let cur = unwrapExpr(ts, expr)
  while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur)) {
    if (ts.isPropertyAccessExpression(cur)) {
      rev.push(cur.name.text)
    } else if (cur.argumentExpression && ts.isStringLiteralLike(cur.argumentExpression)) {
      rev.push(cur.argumentExpression.text)
    } else {
      hasDynamicIndex = true
    }
    cur = unwrapExpr(ts, cur.expression)
  }
  return { base: cur, propPath: rev.reverse(), hasDynamicIndex }
}

const isPromiseCombinatorCall = async (prog: DataflowProgram, call: import("../../lang/ts").CallExpression): Promise<string | undefined> => {
  const { ts } = prog
  const callee = unwrapExpr(ts, call.expression)
  if (!ts.isPropertyAccessExpression(callee)) return undefined
  const name = callee.name.text
  if (!PROMISE_COMBINATORS.has(name)) return undefined
  const obj = unwrapExpr(ts, callee.expression)
  if (ts.isIdentifier(obj) && obj.text === "Promise") return name
  const sym = await prog.symbolOf(obj)
  return sym && (sym.getName() === "Promise" || sym.getName() === "PromiseConstructor") ? name : undefined
}

const isStaticMethodCall = (prog: DataflowProgram, call: import("../../lang/ts").CallExpression, objName: string, methodName?: string): boolean => {
  const { ts } = prog
  const callee = unwrapExpr(ts, call.expression)
  if (!ts.isPropertyAccessExpression(callee)) return false
  if (methodName !== undefined && callee.name.text !== methodName) return false
  const obj = unwrapExpr(ts, callee.expression)
  return ts.isIdentifier(obj) && obj.text === objName
}

const literalInfo = (prog: DataflowProgram, expr: TsExpression | undefined): { literalBool?: boolean; literalNum?: number; literalStr?: string } => {
  if (!expr) return {}
  const { ts } = prog
  const u = unwrapExpr(ts, expr)
  if (u.kind === ts.SyntaxKind.TrueKeyword) return { literalBool: true }
  if (u.kind === ts.SyntaxKind.FalseKeyword) return { literalBool: false }
  if (ts.isNumericLiteral(u)) return { literalNum: Number(u.text) }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(u.operand)) {
    return { literalNum: -Number(u.operand.text) }
  }
  if (ts.isStringLiteralLike(u)) return { literalStr: u.text }
  return {}
}

/** Emit CFG def ops for identifier, object, and array binding patterns. */
export const emitBindingDefs = async (
  prog: DataflowProgram,
  name: import("../../lang/ts").BindingName,
  node: TsNode,
  expr: TsExpression | undefined,
  awaited: boolean,
  fromCall: boolean,
  target: CfgOp[]
): Promise<void> => {
  const { ts } = prog
  if (ts.isIdentifier(name)) {
    const symId = (await prog.symbolId(name)) ?? `__local:${name.text}:${name.pos}`
    target.push({ kind: "def", symbolId: symId, name: name.text, node, expr, awaited, fromCall, ...literalInfo(prog, awaited ? undefined : expr) })
    return
  }
  if (ts.isObjectBindingPattern(name)) {
    for (const el of name.elements) {
      if (el.propertyName && ts.isComputedPropertyName(el.propertyName)) {
        target.push({ kind: "unmodeled", node: el, reason: "computed destructuring key" })
      }
      await emitBindingDefs(prog, el.name!, el, expr, awaited, fromCall, target)
    }
    return
  }
  if (ts.isArrayBindingPattern(name)) {
    for (const el of name.elements) {
      if (ts.isBindingElement(el)) await emitBindingDefs(prog, el.name!, el, expr, awaited, fromCall, target)
    }
  }
}

const emitDestructuringAssigns = async (prog: DataflowProgram, lhs: TsExpression, rhs: TsExpression, awaited: boolean, fromCall: boolean, target: CfgOp[]): Promise<void> => {
  const { ts } = prog
  const u = unwrapExpr(ts, lhs)
  if (ts.isIdentifier(u)) {
    const symId = (await prog.symbolId(u)) ?? `__local:${u.text}:${u.pos}`
    target.push({ kind: "assign", symbolId: symId, name: u.text, node: lhs, expr: rhs, awaited, fromCall })
    return
  }
  if (ts.isArrayLiteralExpression(u)) {
    for (const el of u.elements) {
      if (ts.isOmittedExpression(el)) continue
      await emitDestructuringAssigns(prog, ts.isSpreadElement(el) ? el.expression : el, rhs, awaited, fromCall, target)
    }
    return
  }
  if (ts.isObjectLiteralExpression(u)) {
    for (const prop of u.properties) {
      if (ts.isShorthandPropertyAssignment(prop)) {
        const symId = (await prog.symbolId(prop.name)) ?? `__local:${prop.name.text}:${prop.name.pos}`
        target.push({ kind: "assign", symbolId: symId, name: prop.name.text, node: prop, expr: rhs, awaited, fromCall })
      } else if (ts.isPropertyAssignment(prop)) {
        if (ts.isComputedPropertyName(prop.name)) target.push({ kind: "unmodeled", node: prop, reason: "computed destructuring assignment" })
        await emitDestructuringAssigns(prog, prop.initializer, rhs, awaited, fromCall, target)
      } else if (ts.isSpreadAssignment(prop)) {
        target.push({ kind: "unmodeled", node: prop, reason: "spread assignment" })
      }
    }
  }
}

/** Lower an expression into sequential CFG ops while emitting explicit unmodeled ops on unsupported syntax. */
export const collectExprOps = async (prog: DataflowProgram, expr: TsExpression, out: CfgOp[], awaited: boolean): Promise<{ fromCall: boolean }> => {
  const { ts } = prog
  const u = unwrapExpr(ts, expr)
  if (ts.isAwaitExpression(u)) return await collectExprOps(prog, u.expression, out, true)
  if (ts.isCallExpression(u)) {
    const comb = await isPromiseCombinatorCall(prog, u)
    if (comb) {
      const first = u.arguments[0] ? unwrapExpr(ts, u.arguments[0]) : undefined
      if (first && ts.isArrayLiteralExpression(first)) {
        const branches = await mapAsync(first.elements, async (el) => {
          const bOps: CfgOp[] = []
          await collectExprOps(prog, el, bOps, false)
          return bOps
        })
        out.push({ kind: "concurrent", node: u, branches })
      } else {
        out.push({ kind: "concurrent", node: u, branches: [[{ kind: "unmodeled", node: u, reason: `dynamic Promise.${comb} iterable` }]] })
      }
      return { fromCall: true }
    }
    const calleeU = unwrapExpr(ts, u.expression)
    if (ts.isIdentifier(calleeU) && calleeU.text === "eval") {
      out.push({ kind: "unmodeled", node: u, reason: "eval call" })
      return { fromCall: true }
    }
    if (ts.isIdentifier(calleeU) && calleeU.text === "Function") {
      out.push({ kind: "unmodeled", node: u, reason: "dynamic Function constructor" })
      return { fromCall: true }
    }
    if (isStaticMethodCall(prog, u, "Reflect")) {
      out.push({ kind: "unmodeled", node: u, reason: "Reflect call" })
      return { fromCall: true }
    }
    if (isStaticMethodCall(prog, u, "Object", "assign")) {
      const targetArg = u.arguments[0]
      if (targetArg) {
        const tu = unwrapExpr(ts, targetArg)
        const tSym = await prog.symbolId(tu)
        if (tSym) {
          out.push({ kind: "assign", symbolId: tSym, name: ts.isIdentifier(tu) ? tu.text : "target", node: u, expr: u, awaited, propPath: [], fromCall: true })
        }
      }
      out.push({ kind: "unmodeled", node: u, reason: "Object.assign mutation" })
      return { fromCall: true }
    }
    let targetSymbolId: string | undefined
    if (ts.isPropertyAccessExpression(calleeU)) {
      targetSymbolId = await prog.symbolId(unwrapExpr(ts, calleeU.expression))
      if (MUTATING_METHODS.has(calleeU.name.text) && u.arguments.some((a) => ts.isSpreadElement(a))) {
        out.push({ kind: "unmodeled", node: u, reason: "spread-mutate call" })
      }
    }
    for (const a of u.arguments) {
      if (!ts.isArrowFunction(a) && !ts.isFunctionExpression(a)) {
        await collectExprOps(prog, ts.isSpreadElement(a) ? a.expression : a, out, false)
      }
    }
    out.push({ kind: "call", node: u, calleeExpr: u.expression, calleeSymbolId: await prog.symbolId(calleeU), args: u.arguments, awaited, targetSymbolId })
    return { fromCall: true }
  }
  if (ts.isNewExpression(u)) {
    const ctor = unwrapExpr(ts, u.expression)
    if (ts.isIdentifier(ctor) && ctor.text === "Function") out.push({ kind: "unmodeled", node: u, reason: "dynamic Function constructor" })
    for (const a of u.arguments ?? []) await collectExprOps(prog, ts.isSpreadElement(a) ? a.expression : a, out, false)
    return { fromCall: true }
  }
  if (ts.isDeleteExpression(u)) {
    out.push({ kind: "unmodeled", node: u, reason: "delete expression" })
    return { fromCall: false }
  }
  if (ts.isYieldExpression(u)) {
    if (u.asteriskToken) out.push({ kind: "unmodeled", node: u, reason: "yield* delegation" })
    if (u.expression) await collectExprOps(prog, u.expression, out, false)
    return { fromCall: false }
  }
  if (ts.isBinaryExpression(u) && u.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && u.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
    const rhsInfo = await collectExprOps(prog, u.right, out, false)
    const isCompound = u.operatorToken.kind !== ts.SyntaxKind.EqualsToken
    const rhsAwaited = ts.isAwaitExpression(unwrapExpr(ts, u.right))
    const lhsU = unwrapExpr(ts, u.left)
    if (ts.isArrayLiteralExpression(lhsU) || ts.isObjectLiteralExpression(lhsU)) {
      await emitDestructuringAssigns(prog, lhsU, u.right, rhsAwaited, rhsInfo.fromCall, out)
      return rhsInfo
    }
    const chain = readPropChain(prog, lhsU)
    const baseSym = await prog.symbolId(chain.base)
    if (chain.hasDynamicIndex && !baseSym) {
      out.push({ kind: "unmodeled", node: u, reason: "dynamic element write on unknown base" })
      return rhsInfo
    }
    if (baseSym) {
      const name = ts.isIdentifier(chain.base) ? chain.base.text : chain.base.getText()
      const propPath = chain.hasDynamicIndex || chain.propPath.length > 0 ? chain.propPath : undefined
      out.push({ kind: "assign", symbolId: baseSym, name, node: u, expr: u.right, awaited: rhsAwaited, propPath, fromCall: rhsInfo.fromCall, isCompound })
    } else if (chain.propPath.length > 0 || chain.hasDynamicIndex) {
      out.push({ kind: "unmodeled", node: u, reason: "property write on unknown base" })
    }
    return rhsInfo
  }
  if ((ts.isPrefixUnaryExpression(u) || ts.isPostfixUnaryExpression(u)) && (u.operator === ts.SyntaxKind.PlusPlusToken || u.operator === ts.SyntaxKind.MinusMinusToken)) {
    const chain = readPropChain(prog, u.operand)
    const baseSym = await prog.symbolId(chain.base)
    if (baseSym) {
      const name = ts.isIdentifier(chain.base) ? chain.base.text : chain.base.getText()
      out.push({ kind: "assign", symbolId: baseSym, name, node: u, expr: u, awaited: false, propPath: chain.propPath.length > 0 ? chain.propPath : undefined, isCompound: true })
    }
    return { fromCall: false }
  }
  if (ts.isBinaryExpression(u)) {
    await collectExprOps(prog, u.left, out, false)
    await collectExprOps(prog, u.right, out, false)
  } else if (ts.isConditionalExpression(u)) {
    await collectExprOps(prog, u.condition, out, false)
  } else if (ts.isPropertyAccessExpression(u) || ts.isElementAccessExpression(u)) {
    await collectExprOps(prog, u.expression, out, false)
    if (ts.isElementAccessExpression(u) && u.argumentExpression) await collectExprOps(prog, u.argumentExpression, out, false)
  } else if (ts.isArrayLiteralExpression(u)) {
    for (const el of u.elements) await collectExprOps(prog, ts.isSpreadElement(el) ? el.expression : el, out, false)
  } else if (ts.isObjectLiteralExpression(u)) {
    for (const p of u.properties) {
      if (ts.isPropertyAssignment(p)) await collectExprOps(prog, p.initializer, out, false)
      else if (ts.isSpreadAssignment(p)) await collectExprOps(prog, p.expression, out, false)
    }
  } else if (ts.isPrefixUnaryExpression(u)) {
    return await collectExprOps(prog, u.operand, out, false)
  } else if (ts.isTemplateExpression(u)) {
    for (const span of u.templateSpans) await collectExprOps(prog, span.expression, out, false)
  }
  return { fromCall: false }
}
