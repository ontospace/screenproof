import type { TsExpression, TsNode } from "../ast-utils"
import { symbolCell, type FloatModel, type FlowState } from "./float-model"
import { constOf } from "./float-terms"

// A private typed-array allocation can survive an arbitrary number of
// public calls unchanged if its only flows lead to scalar observations.
// Follow the argument-to-parameter edges by live binding identity.
// An unrecognized use is an escape, including a write, an indirect
// callee, the backing buffer, a view, or a closure that returns the array.
export const constantTable = (m: FloatModel, s: FlowState, arg: TsExpression, id: number): boolean => {
  const { ts, prog } = m
  const object = s.heap.get(id)
  if (
    !object?.typedArrayKind ||
    object.epoch ||
    object.external ||
    object.openFields ||
    object.getters ||
    object.computed ||
    s.escapedRefs.has(id) ||
    typeof constOf(object.length) !== "number"
  )
    return false
  if (!ts.isIdentifier(arg)) return false
  const decl = prog.symbolOf(arg)?.valueDeclaration
  if (!decl || !ts.isVariableDeclaration(decl) || !ts.isIdentifier(decl.name) || !ts.isVariableDeclarationList(decl.parent) || !(decl.parent.flags & ts.NodeFlags.Const))
    return false
  const statement = decl.parent.parent
  const file = decl.getSourceFile()
  if (!ts.isVariableStatement(statement) || statement.parent !== file || !ts.isExternalModule(file) || statement.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword))
    return false
  const module = prog.checker.getSymbolAtLocation(file)
  if (!module || prog.checker.getExportsOfModule(module).some((sym) => (sym.flags & ts.SymbolFlags.Alias ? prog.checker.getAliasedSymbol(sym) : sym).valueDeclaration === decl))
    return false
  const init = decl.initializer
  if (!init || !ts.isNewExpression(init) || init.arguments?.length !== 1 || !ts.isArrayLiteralExpression(init.arguments[0]!)) return false
  const key = symbolCell(m, decl.name)
  if (!key) return false
  const observed = (read: TsExpression): boolean => {
    const use = read.parent
    if (ts.isBinaryExpression(use)) return use.operatorToken.kind < ts.SyntaxKind.FirstAssignment || use.operatorToken.kind > ts.SyntaxKind.LastAssignment || use.right === read
    return (ts.isVariableDeclaration(use) && use.initializer === read) || ts.isReturnStatement(use) || (ts.isCallExpression(use) && use.arguments.includes(read))
  }
  const scalar = (n: import("typescript").Identifier): boolean => {
    const read = n.parent
    if (ts.isPropertyAccessExpression(read) && read.expression === n && read.name.text === "length") return observed(read)
    if (!ts.isElementAccessExpression(read) || read.expression !== n || !observed(read)) return false
    const subscript = read.argumentExpression
    // Numeric arithmetic cannot yield "buffer" or a prototype method.
    // An arbitrary property name could expose the mutable backing store.
    return (
      ts.isNumericLiteral(subscript) ||
      (ts.isBinaryExpression(subscript) &&
        [ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken, ts.SyntaxKind.PercentToken, ts.SyntaxKind.SlashToken].includes(subscript.operatorToken.kind))
    )
  }
  const checked = new Map<string, boolean>()
  const stable = new Set<string>()
  const parameter = (read: import("typescript").Identifier): boolean => {
    const call = read.parent
    if (!ts.isCallExpression(call) || !ts.isIdentifier(call.expression) || call.arguments.some(ts.isSpreadElement)) return false
    const callee = symbolCell(m, call.expression)
    if (!callee) return false
    const live = s.cells.get(callee)
    if (live?.kind !== "fn" || live.binding || !ts.isFunctionDeclaration(live.fn) || !live.fn.body || live.fn.getSourceFile() !== file || live.fn.parent !== file) return false
    const fn = live.fn
    if (prog.symbolOf(call.expression)?.valueDeclaration !== fn) return false
    if (!stable.has(callee)) {
      // Function declarations are writable, also from default expressions.
      // Require that every reference to this cell is a direct invocation.
      const escapes = (n: TsNode): boolean => {
        if (ts.isShorthandPropertyAssignment(n) && prog.checker.getShorthandAssignmentValueSymbol(n)?.valueDeclaration === fn) return true
        if (ts.isIdentifier(n) && n !== fn.name && symbolCell(m, n) === callee && !(ts.isCallExpression(n.parent) && n.parent.expression === n)) return true
        return !!ts.forEachChild(n, (child) => escapes(child) || undefined)
      }
      if (escapes(file)) return false
      stable.add(callee)
    }
    if (fn.parameters.some((p) => !ts.isIdentifier(p.name) || p.name.text === "this" || p.dotDotDotToken || p.initializer)) return false
    const param = fn.parameters[call.arguments.indexOf(read)]
    if (!param || !ts.isIdentifier(param.name)) return false
    const binding = symbolCell(m, param.name)
    if (!binding) return false
    const prior = checked.get(binding)
    if (prior !== undefined) return prior
    const walk = (n: TsNode): boolean => {
      if (ts.isShorthandPropertyAssignment(n) && prog.checker.getShorthandAssignmentValueSymbol(n)?.valueDeclaration === param) return true
      if (ts.isIdentifier(n) && symbolCell(m, n) === binding && !scalar(n)) return true
      return !!ts.forEachChild(n, (child) => walk(child) || undefined)
    }
    const safe = !walk(live.fn.body)
    checked.set(binding, safe)
    return safe
  }
  const escape = (n: TsNode): boolean => {
    if (ts.isShorthandPropertyAssignment(n) && prog.checker.getShorthandAssignmentValueSymbol(n)?.valueDeclaration === decl) return true
    if (ts.isIdentifier(n)) {
      if (n.text === "eval" || n.text === "arguments") return true
      if (n !== decl.name && symbolCell(m, n) === key && !scalar(n) && !parameter(n)) return true
    }
    return !!ts.forEachChild(n, (child) => escape(child) || undefined)
  }
  return !escape(file)
}
