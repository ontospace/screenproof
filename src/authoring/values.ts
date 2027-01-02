import { forEachChildAsync } from "../lang/ts/async"
import type * as ts from "../lang/ts"
import { unwrapExpr } from "../verify/ast-utils"
import type { DataflowProgram } from "../verify/ts-dataflow/index"
import { constant } from "./bindings"
import { add, bind, choose, flag, int, mul, sub, unsupported, type Integer, type Predicate } from "./terms"

interface Range {
  readonly term: Integer
  readonly min: bigint
  readonly max: bigint
}

const LIMIT = BigInt(Number.MAX_SAFE_INTEGER)
const range = (term: Integer, bounds: readonly bigint[]): Range | undefined => {
  const min = bounds.reduce((a, b) => (a < b ? a : b))
  const max = bounds.reduce((a, b) => (a > b ? a : b))
  return min >= -LIMIT && max <= LIMIT ? { term, min, max } : undefined
}

/** Only inline a record when it cannot have been mutated or escaped via
 * another reference. A const binding alone does not freeze an object. */
const unshared = async (p: DataflowProgram, ref: ts.Identifier): Promise<boolean> => {
  const { ts, checker } = p
  const sym = await checker.getSymbolAtLocation(ref)
  const d = sym?.valueDeclaration
  if (!sym || !d || !ts.isVariableDeclaration(d) || !ts.isVariableDeclarationList(d.parent)) return false
  const parent = d.parent.parent
  if (!ts.isVariableStatement(parent) || parent.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword)) return false
  const scope = parent.parent
  if (!ts.isBlock(scope) && !ts.isSourceFile(scope)) return false
  if (ts.isSourceFile(scope) && !ts.isExternalModule(scope)) return false
  // A use in a nested function or a loop may run more than once.
  for (let node: ts.Node | undefined = ref; node && node !== scope; node = node.parent) {
    if (ts.isFunctionLike(node) || ts.isIterationStatement(node, false)) return false
  }
  const escapes = async (n: ts.Node): Promise<boolean> => {
    if (n === d.name || n === ref) return false
    if (ts.isIdentifier(n) && n.text === ref.text) {
      if (ts.isShorthandPropertyAssignment(n.parent) || ts.isExportSpecifier(n.parent)) return true
      if ((await checker.getSymbolAtLocation(n)) === sym) return true
    }
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "eval") return true
    return (await forEachChildAsync(n, async (child) => (await escapes(child)) || undefined)) === true
  }
  return !(await escapes(scope))
}

const field = async (p: DataflowProgram, raw: ts.Expression, key: string, depth: number): Promise<ts.Expression | undefined> => {
  if (depth > 32) return undefined
  const { ts } = p
  const e = unwrapExpr(ts, raw)
  if (ts.isIdentifier(e)) {
    const init = await constant(p, e)
    return init && init.end < e.pos && (await unshared(p, e)) ? await field(p, init, key, depth + 1) : undefined
  }
  if (!ts.isObjectLiteralExpression(e)) return undefined
  for (let i = e.properties.length - 1; i >= 0; i--) {
    const prop = e.properties[i]!
    if (ts.isSpreadAssignment(prop)) return await field(p, prop.expression, key, depth + 1)
    const name = prop.name
    if (!name || !(ts.isIdentifier(name) || ts.isStringLiteralLike(name) || ts.isNumericLiteral(name))) return undefined
    if (name.text !== key) continue
    if (ts.isPropertyAssignment(prop)) return prop.initializer
    if (ts.isShorthandPropertyAssignment(prop)) {
      const d = (await p.checker.getShorthandAssignmentValueSymbol(prop))?.valueDeclaration
      if (d && ts.isVariableDeclaration(d) && ts.isVariableDeclarationList(d.parent) && d.parent.flags & ts.NodeFlags.Const && d.end < prop.pos) return d.initializer
    }
    return undefined
  }
  return undefined
}

export const propertyValue = async (p: DataflowProgram, raw: ts.Expression | undefined, ...path: readonly string[]): Promise<ts.Expression | undefined> => {
  let current = raw
  for (const key of path) {
    if (!current) return undefined
    current = await field(p, current, key, 0)
  }
  return current
}

const branchInput = async (p: DataflowProgram, raw: ts.Expression): Promise<Predicate | undefined> => {
  const { ts, checker } = p
  const e = unwrapExpr(ts, raw)
  if (!ts.isIdentifier(e)) return undefined
  const symbol = await checker.getSymbolAtLocation(e)
  const d = symbol?.valueDeclaration
  if (!d || !ts.isParameter(d) || !ts.isIdentifier(d.name) || d.initializer || d.type?.kind !== ts.SyntaxKind.BooleanKeyword) return undefined
  const type = await checker.getTypeAtLocation(e)
  if (!(type.flags & ts.TypeFlags.Boolean)) return undefined
  const writes = async (n: ts.Node): Promise<boolean> => {
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const lhs = unwrapExpr(ts, n.left)
      if (!ts.isIdentifier(lhs) || (await checker.getSymbolAtLocation(lhs)) === symbol) return true
    }
    if (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) {
      if ((n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) && (await checker.getSymbolAtLocation(n.operand)) === symbol) return true
    }
    return (await forEachChildAsync(n, async (c) => (await writes(c)) || undefined)) === true
  }
  const id = await p.symbolId(e)
  return id && !(await writes(d.parent)) ? flag(id) : undefined
}

/** Lower exact integer operations. Interval arithmetic here only establishes
 * that each intermediate JS operation agrees with mathematical arithmetic.
 * The property and all branch choices are left for the solver. */
export const lowerInteger = async (p: DataflowProgram, raw: ts.Expression | undefined): Promise<Integer> => {
  const { ts } = p
  let nodes = 0
  const memo = new Map<ts.Expression, Range | undefined>()
  const visit = async (e: ts.Expression, depth: number): Promise<Range | undefined> => {
    if (memo.has(e)) return memo.get(e)
    if (depth > 64 || ++nodes > 1024) return undefined
    memo.set(e, undefined)
    const result = await lower(unwrapExpr(ts, e), depth + 1)
    memo.set(e, result)
    return result
  }
  const lower = async (e: ts.Expression, depth: number): Promise<Range | undefined> => {
    if (ts.isNumericLiteral(e)) {
      const value = Number(e.text)
      return Number.isSafeInteger(value) ? range(int(value), [BigInt(value)]) : undefined
    }
    if (ts.isIdentifier(e)) {
      const init = await constant(p, e)
      return init && init.end <= e.pos ? await visit(init, depth) : undefined
    }
    if (ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
      const key = ts.isPropertyAccessExpression(e) ? e.name.text : ts.isStringLiteralLike(e.argumentExpression) ? e.argumentExpression.text : undefined
      const value = key === undefined ? undefined : await propertyValue(p, e.expression, key)
      return value ? await visit(value, depth) : undefined
    }
    if (ts.isPrefixUnaryExpression(e)) {
      const x = await visit(e.operand, depth)
      if (!x) return undefined
      if (e.operator === ts.SyntaxKind.MinusToken) return range(sub(0, x.term), [-x.max, -x.min])
      return e.operator === ts.SyntaxKind.PlusToken ? x : undefined
    }
    if (ts.isConditionalExpression(e)) {
      const decision = await branchInput(p, e.condition)
      if (!decision) return undefined
      const left = await visit(e.whenTrue, depth)
      const right = await visit(e.whenFalse, depth)
      return left && right ? range(choose(decision, left.term, right.term), [left.min, left.max, right.min, right.max]) : undefined
    }
    if (!ts.isBinaryExpression(e)) return undefined
    const a = await visit(e.left, depth)
    const b = await visit(e.right, depth)
    if (!a || !b) return undefined
    switch (e.operatorToken.kind) {
      case ts.SyntaxKind.PlusToken:
        return range(add(a.term, b.term), [a.min + b.min, a.max + b.max])
      case ts.SyntaxKind.MinusToken:
        return range(sub(a.term, b.term), [a.min - b.max, a.max - b.min])
      case ts.SyntaxKind.AsteriskToken:
        return range(mul(a.term, b.term), [a.min * b.min, a.min * b.max, a.max * b.min, a.max * b.max])
      default:
        return undefined
    }
  }
  const result = raw && (await visit(raw, 0))
  return raw && result
    ? bind(raw.getSourceFile().fileName + ":" + raw.getStart(), result.term)
    : unsupported("Int", raw ? "Cannot establish exact integer semantics for this expression." : "Argument or property is missing or dynamic.")
}
