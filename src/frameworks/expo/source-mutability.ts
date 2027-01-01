// Detect writes to module bindings and object aliases that can be shared by
// independent render or event-handler invocations.
import type TS from "typescript"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { functionNode } from "./source-values"

const cachedWrites = new WeakMap<DataflowProgram, ReadonlySet<string>>()
const mutatingMethods = new Set(["push", "pop", "shift", "unshift", "sort", "splice", "reverse", "copyWithin", "fill", "set", "clear", "add", "delete"])

const globalVariable = (ts: typeof TS, node: TS.Declaration): node is TS.VariableDeclaration =>
  ts.isVariableDeclaration(node) && ts.isVariableDeclarationList(node.parent) && ts.isVariableStatement(node.parent.parent) && ts.isSourceFile(node.parent.parent.parent)

const mutatedGlobals = (program: DataflowProgram): ReadonlySet<string> => {
  const previous = cachedWrites.get(program)
  if (previous !== undefined) return previous
  const { ts } = program
  const written = new Set<string>()
  const roots = (raw: TS.Expression, seen = new Set<TS.Node>()): readonly TS.Identifier[] => {
    const node = unwrapExpr(ts, raw)
    if (seen.has(node)) return []
    seen.add(node)
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) return roots(node.expression, seen)
    if (ts.isConditionalExpression(node)) return [...roots(node.whenTrue, seen), ...roots(node.whenFalse, seen)]
    if (!ts.isIdentifier(node)) return []
    const sym = program.symbolOf(node)
    const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
    if (decl === undefined) return []
    if (globalVariable(ts, decl)) return [node, ...(decl.initializer === undefined ? [] : roots(decl.initializer, seen))]
    if (ts.isVariableDeclaration(decl) && decl.initializer !== undefined) return roots(decl.initializer, seen)
    if (ts.isBindingElement(decl) && ts.isVariableDeclaration(decl.parent.parent) && decl.parent.parent.initializer !== undefined) {
      return roots(decl.parent.parent.initializer, seen)
    }
    return []
  }

  const note = (value: TS.Expression): void => {
    for (const root of roots(value)) {
      const id = program.symbolId(root)
      if (id !== undefined) written.add(id)
    }
  }
  const visit = (node: TS.Node, callable: boolean): void => {
    if (callable) {
      if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment) note(node.left)
      if (
        (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
        (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
      )
        note(node.operand)
      if (ts.isDeleteExpression(node)) note(node.expression)
      if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression)) {
        const method = node.expression.name.text
        if (mutatingMethods.has(method)) note(node.expression.expression)
        if (["assign", "defineProperty", "setPrototypeOf"].includes(method) && node.arguments[0] !== undefined) note(node.arguments[0])
      }
    }
    ts.forEachChild(node, (child) => visit(child, callable || functionNode(ts, node)))
  }
  for (const file of program.program.getSourceFiles()) {
    if (!file.isDeclarationFile) visit(file, false)
  }
  cachedWrites.set(program, written)
  return written
}

export const canChangeBetweenInvocations = (program: DataflowProgram, node: TS.Identifier): boolean => {
  const sym = program.symbolOf(node)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (decl === undefined || !globalVariable(program.ts, decl)) return false
  const id = program.symbolId(node)
  return id !== undefined && mutatedGlobals(program).has(id)
}
