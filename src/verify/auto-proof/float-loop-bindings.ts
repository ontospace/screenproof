import { forEachChildAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode } from "../ast-utils"
import { symbolCell, THIS_CELL, type FloatModel } from "./float-model"
export const nearestVariable = (m: FloatModel, n: TsExpression): import("../../lang/ts").Identifier | undefined => {
  const { ts } = m
  const u = unwrapExpr(ts, n)
  if (ts.isIdentifier(u)) return u
  if (ts.isPropertyAccessExpression(u) || ts.isElementAccessExpression(u)) return nearestVariable(m, u.expression)
  return undefined
}

const readsOf = async (m: FloatModel, n: TsNode): Promise<Set<string>> => {
  const { ts } = m
  const reads = new Set<string>()
  const visit = async (x: TsNode): Promise<void> => {
    if (ts.isFunctionLike(x)) return
    if (x.kind === ts.SyntaxKind.ThisKeyword) reads.add(THIS_CELL)
    if (ts.isIdentifier(x)) {
      const k = await symbolCell(m, x)
      if (k !== undefined) reads.add(k)
    }
    await forEachChildAsync(x, visit)
  }
  await visit(n)
  return reads
}

const writesOf = async (m: FloatModel, n: TsNode): Promise<Set<string>> => {
  const { ts } = m
  const writes = new Set<string>()
  const add = async (expr: TsExpression): Promise<void> => {
    const operand = unwrapExpr(ts, expr)
    if (ts.isArrayLiteralExpression(operand)) {
      for (const item of operand.elements) if (!ts.isOmittedExpression(item)) await add(ts.isSpreadElement(item) ? item.expression : item)
    } else if (ts.isObjectLiteralExpression(operand)) {
      for (const item of operand.properties) {
        if (ts.isPropertyAssignment(item)) await add(item.initializer)
        if (ts.isSpreadAssignment(item)) await add(item.expression)
        if (ts.isShorthandPropertyAssignment(item)) {
          const decl = (await m.prog.checker.getShorthandAssignmentValueSymbol(item))?.valueDeclaration
          if (decl && (ts.isVariableDeclaration(decl) || ts.isBindingElement(decl) || ts.isParameter(decl)) && ts.isIdentifier(decl.name!)) await add(decl.name!)
        }
      }
    } else if (ts.isBinaryExpression(operand) && operand.operatorToken.kind === ts.SyntaxKind.EqualsToken) await add(operand.left)
    else {
      const root = nearestVariable(m, operand)
      const key = root && (await symbolCell(m, root))
      if (key !== undefined) writes.add(key)
    }
  }
  const visit = async (x: TsNode): Promise<void> => {
    if (ts.isFunctionLike(x)) return
    const left =
      ts.isBinaryExpression(x) && x.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && x.operatorToken.kind <= ts.SyntaxKind.LastAssignment
        ? x.left
        : (ts.isPrefixUnaryExpression(x) || ts.isPostfixUnaryExpression(x)) && (x.operator === ts.SyntaxKind.PlusPlusToken || x.operator === ts.SyntaxKind.MinusMinusToken)
          ? x.operand
          : undefined
    if (left !== undefined) await add(left)
    if ((ts.isForOfStatement(x) || ts.isForInStatement(x)) && !ts.isVariableDeclarationList(x.initializer)) await add(x.initializer)
    await forEachChildAsync(x, visit)
  }
  await visit(n)
  return writes
}

// Cell identities depend on the bound program, never on a path through it.
// Keep the cache separate from the flow-sensitive alias walk in scanWrites.
// Return a fresh set because loop-carried dependency sets grow during joins.
const bindingCache = (collect: typeof readsOf) => {
  const cache = new WeakMap<FloatModel["prog"], WeakMap<TsNode, Promise<Set<string>>>>()
  return async (m: FloatModel, node: TsNode) => {
    let byNode = cache.get(m.prog)
    if (!byNode) cache.set(m.prog, (byNode = new WeakMap()))
    let cells = byNode.get(node)
    if (!cells) byNode.set(node, (cells = collect(m, node)))
    return new Set(await cells)
  }
}
export const readCells = bindingCache(readsOf)
export const assignedCells = bindingCache(writesOf)
