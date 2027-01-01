import type TS from "typescript"
import { unwrapExpr } from "../../verify/ast-utils"
import { loadSourceCompiler } from "../expo/source-bindings"
import { termEq, termInput, termLiteral, termNot, truthTerm, type ExactTerm } from "./terms"

const nameOf = (ts: typeof TS, raw: TS.Expression): string | undefined => {
  const node = unwrapExpr(ts, raw)
  if (ts.isIdentifier(node)) return node.text
  if (ts.isPropertyAccessExpression(node) && node.questionDotToken === undefined) {
    const parent = nameOf(ts, node.expression)
    return parent === undefined ? undefined : `${parent}.${node.name.text}`
  }
  return undefined
}

const parseTerm = (ts: typeof TS, raw: TS.Expression): ExactTerm | undefined => {
  const node = unwrapExpr(ts, raw)
  if (node.kind === ts.SyntaxKind.TrueKeyword) return termLiteral(true)
  if (node.kind === ts.SyntaxKind.FalseKeyword) return termLiteral(false)
  if (node.kind === ts.SyntaxKind.NullKeyword) return termLiteral(null)
  if (ts.isStringLiteralLike(node)) return termLiteral(node.text)
  if (ts.isNumericLiteral(node)) return termLiteral(Number(node.text))
  if (ts.isBigIntLiteral(node)) return termLiteral(BigInt(node.text.slice(0, -1)))
  if (ts.isPrefixUnaryExpression(node)) {
    const operand = parseTerm(ts, node.operand)
    if (operand === undefined) return undefined
    if (node.operator === ts.SyntaxKind.ExclamationToken) return termNot(operand)
    if (node.operator === ts.SyntaxKind.MinusToken && operand.kind === "scalar") {
      if (typeof operand.value === "number" || typeof operand.value === "bigint") return termLiteral(-operand.value)
    }
    return undefined
  }
  if (ts.isBinaryExpression(node)) {
    const left = parseTerm(ts, node.left),
      right = parseTerm(ts, node.right)
    if (left === undefined || right === undefined) return undefined
    const op = node.operatorToken.getText()
    if (op === "&&" || op === "||") return { kind: "logic", op: op === "&&" ? "and" : "or", operands: [left, right] }
    if (op === "==" || op === "===") return termEq(left, right)
    if (op === "!=" || op === "!==") return termNot(termEq(left, right))
    // The Exact contract guard fragment has relational operators over numeric
    // operands. Text collation and implicit JS coercion are separate semantics.
    if (op === "<" || op === ">" || op === "<=" || op === ">=") return { kind: "compare", op, left, right }
    return undefined
  }
  const name = nameOf(ts, node)
  if (name === "undefined") return termLiteral(undefined)
  if (name !== undefined) return termInput(name)
  return undefined
}

/** Parse the Exact contract guard fragment as values, comparisons and Boolean connectives. */
export const parseExactGuard = (text: string | undefined): ExactTerm | undefined => {
  if (text === undefined) return truthTerm
  const ts = loadSourceCompiler()
  if (ts === undefined) return undefined
  const file = ts.createSourceFile("guard.ts", `const guard = (${text});`, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS)
  const diagnostics = (file as TS.SourceFile & { parseDiagnostics?: readonly TS.Diagnostic[] }).parseDiagnostics
  const stmt = file.statements[0]
  if ((diagnostics?.length ?? 0) !== 0 || file.statements.length !== 1 || stmt === undefined || !ts.isVariableStatement(stmt)) return undefined
  const initializer = stmt.declarationList.declarations[0]?.initializer
  return initializer === undefined ? undefined : parseTerm(ts, initializer)
}
