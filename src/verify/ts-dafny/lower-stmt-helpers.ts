// Helpers for TS-to-Dafny statement lowering (reserved names, mixed-IO detection, imperative feature scan).
import type { TsModule, TsNode } from "./../ast-utils"

type FnNode = import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression

const IO_CALL_RE = /^(?:fetch|require|setTimeout|setInterval|queueMicrotask|console\.\w+|fs\.\w+|process\.\w+|Date\.now|Math\.random|crypto\.\w+|document\.\w+|window\.\w+)$/

const DAFNY_RESERVED = new Set([
  "result",
  "set",
  "map",
  "seq",
  "in",
  "match",
  "case",
  "type",
  "var",
  "method",
  "function",
  "predicate",
  "lemma",
  "datatype",
  "new",
  "old",
  "this",
  "if",
  "then",
  "else",
  "while",
  "for",
  "return",
  "break",
  "assert",
  "assume",
  "requires",
  "ensures",
  "invariant",
  "decreases",
  "modifies",
  "reads",
  "forall",
  "exists",
  "true",
  "false",
  "null",
  "bool",
  "int",
  "nat",
  "real",
  "char",
  "string",
  "object",
  "mod",
])

/** Map a TypeScript identifier to a collision-free Dafny identifier. */
export const dafnySafeName = (name: string): string => {
  const cleaned = name.replace(/[^A-Za-z0-9_]/g, "_")
  return DAFNY_RESERVED.has(cleaned) ? `${cleaned}_` : cleaned
}

/** Derive a deterministic Dafny module name from a source file path. */
export const moduleNameFromPath = (filePath: string): string => {
  const base = filePath.split(/[\\/]/).pop() ?? "Module"
  const stem = base.replace(/\.[cm]?[jt]sx?$/i, "").replace(/[^A-Za-z0-9_]/g, "_")
  const safe = stem.length === 0 ? "Module" : /^[0-9]/.test(stem) ? `M_${stem}` : `${stem[0]!.toUpperCase()}${stem.slice(1)}`
  return `SP_${safe}`
}

/** Detect await, I/O calls, or throws that mark a function as outside the pure subset. */
export const detectMixedIo = (ts: TsModule, node: TsNode): string | undefined => {
  let hit: string | undefined
  const visit = (n: TsNode): void => {
    if (hit !== undefined) return
    if (ts.isAwaitExpression(n)) {
      hit = "await expression"
      return
    }
    if (ts.isCallExpression(n)) {
      const text = n.expression.getText()
      if (IO_CALL_RE.test(text)) {
        hit = `I/O call "${text}"`
        return
      }
    }
    if (ts.isThrowStatement(n)) {
      hit = "throw statement"
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return hit
}

export const hasAsyncModifier = (ts: TsModule, node: FnNode): boolean => (ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)

export const isLoopNode = (ts: TsModule, n: TsNode): boolean => ts.isForStatement(n) || ts.isForOfStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n)

export const detectImperativeFeatures = (
  ts: TsModule,
  body: TsNode,
  knownName: string
): { readonly hasLoop: boolean; readonly hasMutation: boolean; readonly isRecursive: boolean; readonly hasTry: boolean } => {
  let hasLoop = false
  let hasMutation = false
  let isRecursive = false
  let hasTry = false
  const visit = (n: TsNode): void => {
    if (isLoopNode(ts, n)) hasLoop = true
    if (ts.isTryStatement(n)) hasTry = true
    if (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) {
      if (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) hasMutation = true
    }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) hasMutation = true
    if (ts.isVariableDeclarationList(n) && (n.flags & ts.NodeFlags.Const) === 0) hasMutation = true
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === knownName) isRecursive = true
    ts.forEachChild(n, visit)
  }
  visit(body)
  return { hasLoop, hasMutation, isRecursive, hasTry }
}
