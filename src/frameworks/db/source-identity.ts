// Source-level identities for bindings and property paths. Each opaque
// evaluation gets a separate identity from its source location.
import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"

export type ScalarLiteral = string | number | boolean | null
export type SourceValue =
  | { readonly kind: "literal"; readonly value: ScalarLiteral }
  | { readonly kind: "binding"; readonly key: string; readonly label: string }
  | { readonly kind: "evaluation"; readonly key: string; readonly label: string }

export const nodeKey = (node: TsNode): string => `${node.getSourceFile().fileName}:${node.getStart()}:${node.getEnd()}`

export const accessOf = (prog: DataflowProgram, raw: TsExpression): { readonly object: TsExpression; readonly key: string } | undefined => {
  const { ts } = prog
  const node = unwrapExpr(ts, raw)
  if (ts.isPropertyAccessExpression(node) && node.questionDotToken === undefined) return { object: node.expression, key: node.name.text }
  if (!ts.isElementAccessExpression(node) || node.questionDotToken !== undefined) return undefined
  const key = unwrapExpr(ts, node.argumentExpression)
  return ts.isStringLiteralLike(key) || ts.isNumericLiteral(key) ? { object: node.expression, key: key.text } : undefined
}

export const constInitializer = async (prog: DataflowProgram, node: TsNode): Promise<TsExpression | undefined> => {
  const { ts } = prog
  const decl = (await prog.symbolOf(node))?.valueDeclaration
  if (decl !== undefined && ts.isVariableDeclaration(decl) && ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const) !== 0) {
    return decl.initializer
  }
  return undefined
}

export const stableAccess = async (prog: DataflowProgram, raw: TsExpression, seen = new Set<string>()): Promise<string | undefined> => {
  const { ts } = prog
  const node = unwrapExpr(ts, raw)
  const access = accessOf(prog, node)
  if (access !== undefined) {
    const base = await stableAccess(prog, access.object, seen)
    return base !== undefined ? JSON.stringify([base, access.key]) : undefined
  }
  if (node.kind === ts.SyntaxKind.ThisKeyword) {
    for (let from: TsNode = node.parent; from !== undefined; from = from.parent) {
      if (ts.isFunctionLike(from) && !ts.isArrowFunction(from)) return `this:${nodeKey(from)}`
    }
    return undefined
  }
  if (!ts.isIdentifier(node)) return undefined
  // A shorthand property name has a distinct Property symbol. Query its value.
  const shorthand = ts.isShorthandPropertyAssignment(node.parent) && node.parent.name === node
  const symbol = shorthand ? await prog.checker.getShorthandAssignmentValueSymbol(node.parent) : await prog.symbolOf(node)
  const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
  if (declaration === undefined) return undefined
  const key = nodeKey(declaration)
  if (seen.has(key)) return undefined
  if (ts.isVariableDeclaration(declaration) && ts.isVariableDeclarationList(declaration.parent)) {
    if ((declaration.parent.flags & ts.NodeFlags.Const) === 0) return undefined
    const init = declaration.initializer
    if (init !== undefined && (ts.isIdentifier(unwrapExpr(ts, init)) || accessOf(prog, init) !== undefined)) {
      return await stableAccess(prog, init, new Set([...seen, key]))
    }
  }
  return key
}

export const sourceValueOf = async (prog: DataflowProgram, raw: TsExpression, seen = new Set<string>()): Promise<SourceValue> => {
  const { ts } = prog
  const node = unwrapExpr(ts, raw)
  const at = nodeKey(node)
  const lit = (value: ScalarLiteral): SourceValue => ({ kind: "literal", value })
  if (ts.isStringLiteralLike(node)) return lit(node.text)
  if (ts.isNumericLiteral(node)) return lit(Number(node.text))
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(node.operand)) return lit(-Number(node.operand.text))
  if (node.kind === ts.SyntaxKind.NullKeyword) return lit(null)
  if (node.kind === ts.SyntaxKind.TrueKeyword || node.kind === ts.SyntaxKind.FalseKeyword) return lit(node.kind === ts.SyntaxKind.TrueKeyword)
  const init = ts.isIdentifier(node) ? await constInitializer(prog, node) : undefined
  if (init !== undefined && !seen.has(at)) return await sourceValueOf(prog, init, new Set([...seen, at]))
  const key = await stableAccess(prog, node)
  return { kind: key === undefined ? "evaluation" : "binding", key: key ?? at, label: node.getText() }
}

// A pg/mysql Pool dispatches each query separately. Even uses of the same
// Pool binding do not establish a common transaction session.
export const isPooledReceiver = async (prog: DataflowProgram, raw: TsExpression): Promise<boolean> => {
  const { ts } = prog
  const expression = unwrapExpr(ts, raw)
  const declaration = ts.isIdentifier(expression) ? (await prog.symbolOf(expression))?.valueDeclaration : undefined
  const type =
    declaration !== undefined && (ts.isParameter(declaration) || ts.isVariableDeclaration(declaration) || ts.isPropertyDeclaration(declaration)) ? declaration.type : undefined
  if (type !== undefined && ts.isTypeReferenceNode(type)) {
    const name = ts.isIdentifier(type.typeName) ? type.typeName : type.typeName.right
    if (name.text === "Pool" || name.text === "PromisePool") return true
  }
  if (ts.isNewExpression(expression) && ts.isIdentifier(expression.expression) && expression.expression.text === "Pool") return true
  if (ts.isIdentifier(expression)) {
    const init = await constInitializer(prog, expression)
    const resolved = init !== undefined ? unwrapExpr(ts, init) : undefined
    if (resolved !== undefined && resolved !== expression && (ts.isNewExpression(resolved) || ts.isCallExpression(resolved))) {
      if (ts.isCallExpression(resolved) && accessOf(prog, resolved.expression)?.key === "createPool") return true
      return await isPooledReceiver(prog, resolved)
    }
  }
  return false
}
