// Detect writes to module bindings and object aliases that can be shared by
// independent render or event-handler invocations.
import { forEachChildAsync } from "../../lang/ts/async"
import type * as TS from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { functionNode } from "./source-values"

const cachedWrites = new WeakMap<DataflowProgram, ReadonlySet<string>>()
const mutatingMethods = new Set(["push", "pop", "shift", "unshift", "sort", "splice", "reverse", "copyWithin", "fill", "set", "clear", "add", "delete"])

const globalVariable = (ts: typeof TS, node: TS.Declaration): node is TS.VariableDeclaration =>
  ts.isVariableDeclaration(node) && ts.isVariableDeclarationList(node.parent) && ts.isVariableStatement(node.parent.parent) && ts.isSourceFile(node.parent.parent.parent)

const mutatedGlobals = async (program: DataflowProgram): Promise<ReadonlySet<string>> => {
  const previous = cachedWrites.get(program)
  if (previous !== undefined) return previous
  const { ts } = program
  const written = new Set<string>()
  const roots = async (raw: TS.Expression, seen = new Set<TS.Node>()): Promise<readonly TS.Identifier[]> => {
    const node = unwrapExpr(ts, raw)
    if (seen.has(node)) return []
    seen.add(node)
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) return await roots(node.expression, seen)
    if (ts.isConditionalExpression(node)) return [...(await roots(node.whenTrue, seen)), ...(await roots(node.whenFalse, seen))]
    if (!ts.isIdentifier(node)) return []
    const sym = await program.symbolOf(node)
    const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
    if (decl === undefined) return []
    if (globalVariable(ts, decl)) return [node, ...(decl.initializer === undefined ? [] : await roots(decl.initializer, seen))]
    if (ts.isVariableDeclaration(decl) && decl.initializer !== undefined) return await roots(decl.initializer, seen)
    if (ts.isBindingElement(decl) && ts.isVariableDeclaration(decl.parent.parent) && decl.parent.parent.initializer !== undefined) {
      return await roots(decl.parent.parent.initializer, seen)
    }
    return []
  }

  const note = async (value: TS.Expression): Promise<void> => {
    for (const root of await roots(value)) {
      const id = await program.symbolId(root)
      if (id !== undefined) written.add(id)
    }
  }
  const visit = async (node: TS.Node, callable: boolean): Promise<void> => {
    if (callable) {
      if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment) await note(node.left)
      if (
        (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
        (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
      )
        await note(node.operand)
      if (ts.isDeleteExpression(node)) await note(node.expression)
      if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression)) {
        const method = node.expression.name.text
        if (mutatingMethods.has(method)) await note(node.expression.expression)
        if (["assign", "defineProperty", "setPrototypeOf"].includes(method) && node.arguments[0] !== undefined) await note(node.arguments[0])
      }
    }
    await forEachChildAsync(node, async (child) => await visit(child, callable || functionNode(ts, node)))
  }
  for (const file of program.program.getSourceFiles()) {
    if (!file.isDeclarationFile) await visit(file, false)
  }
  cachedWrites.set(program, written)
  return written
}

export const canChangeBetweenInvocations = async (program: DataflowProgram, node: TS.Identifier): Promise<boolean> => {
  const sym = await program.symbolOf(node)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (decl === undefined || !globalVariable(program.ts, decl)) return false
  const id = await program.symbolId(node)
  return id !== undefined && (await mutatedGlobals(program)).has(id)
}
