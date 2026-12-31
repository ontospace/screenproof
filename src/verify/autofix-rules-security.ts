// lemmascript-exempt(io-adapter): AST-backed security and financial autofix rules (postMessage origin, proto-clobber guard, negative total clamp).
import {
  collectNodes,
  findEnclosingBlockStmt,
  findInnermostAtLine,
  getStaticStringText,
  indentAt,
  isFunctionLikeNode,
  lineAtOffset,
  literalQuote,
  nodeCoversLine,
  unwrapExpr,
  type FixContext,
  type TextEdit,
  type TsExpression,
  type TsModule,
  type TsNode,
} from "./autofix-ast"

const STRICT_ORIGIN_RE = /^https?:\/\/[A-Za-z0-9.-]+(?::\d+)?$/
const DANGEROUS_KEYS = ["__proto__", "constructor", "prototype"] as const
const PRICING_NAME_RE = /(total|price|checkout|discount|coupon)/i
const ORIGIN_METHODS = new Set(["startsWith", "includes"])

const isOriginPropertyAccess = (ts: TsModule, expr: TsExpression): boolean => {
  const recv = unwrapExpr(ts, expr)
  return ts.isPropertyAccessExpression(recv) && recv.name.text === "origin"
}

const isOriginPrefixCall = (ts: TsModule, node: TsNode): node is import("typescript").CallExpression => {
  if (!ts.isCallExpression(node) || !ts.isPropertyAccessExpression(node.expression)) return false
  return ORIGIN_METHODS.has(node.expression.name.text) && isOriginPropertyAccess(ts, node.expression.expression)
}

const isEqualityParent = (ts: TsModule, parent: TsNode | undefined): boolean => {
  if (parent === undefined || !ts.isBinaryExpression(parent)) return false
  const ops = new Set<number>([
    ts.SyntaxKind.EqualsEqualsEqualsToken,
    ts.SyntaxKind.ExclamationEqualsEqualsToken,
    ts.SyntaxKind.EqualsEqualsToken,
    ts.SyntaxKind.ExclamationEqualsToken,
  ])
  return ops.has(parent.operatorToken.kind)
}

const strictOriginText = (ts: TsModule, arg: TsExpression | undefined): string | undefined => {
  const origin = getStaticStringText(ts, arg)
  return origin !== undefined && STRICT_ORIGIN_RE.test(origin) ? origin : undefined
}

const canFixOriginCall = (ctx: FixContext, call: import("typescript").CallExpression): string | undefined => {
  if (call.arguments.length !== 1 || isEqualityParent(ctx.ts, call.parent)) return undefined
  return strictOriginText(ctx.ts, call.arguments[0])
}

/** Rule 6: `core/postmessage-sandbox` — replace spoofable `.origin.startsWith`/`.includes` with strict equality. */
export const fixPostMessageOriginAtLine = (ctx: FixContext, line: number, code: string): TextEdit | undefined => {
  const call = findInnermostAtLine(ctx, line, (n): n is import("typescript").CallExpression => isOriginPrefixCall(ctx.ts, n))
  const origin = call === undefined ? undefined : canFixOriginCall(ctx, call)
  return call === undefined || origin === undefined ? undefined : buildOriginEqEdit(ctx, call, origin, code)
}

const isNotPrefix = (ts: TsModule, node: TsNode | undefined): node is import("typescript").PrefixUnaryExpression =>
  node !== undefined && ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken

const buildOriginEqEdit = (ctx: FixContext, call: import("typescript").CallExpression, origin: string, code: string): TextEdit => {
  const recvText = (call.expression as import("typescript").PropertyAccessExpression).expression.getText(ctx.sf)
  const quote = literalQuote(call.arguments[0]!.getText(ctx.sf))
  const negated = isNotPrefix(ctx.ts, call.parent)
  const target = negated ? call.parent : call
  const op = negated ? "!==" : "==="
  return {
    start: target.getStart(ctx.sf),
    end: target.getEnd(),
    replacement: `${recvText} ${op} ${quote}${origin}${quote}`,
    code,
    line: lineAtOffset(ctx.sf, target.getStart(ctx.sf)),
  }
}

const isWriteAssignOp = (ts: TsModule, kind: number): boolean =>
  new Set<number>([ts.SyntaxKind.EqualsToken, ts.SyntaxKind.PlusEqualsToken, ts.SyntaxKind.MinusEqualsToken]).has(kind)

const isDynamicWriteAssign = (ts: TsModule, node: TsNode): node is import("typescript").BinaryExpression =>
  ts.isBinaryExpression(node) && isWriteAssignOp(ts, node.operatorToken.kind) && ts.isElementAccessExpression(node.left)

const hasAllDangerousKeys = (text: string, keyName: string): boolean => text.includes(keyName) && DANGEROUS_KEYS.every((k) => text.includes(k))

const prevSiblingGuardsProto = (ctx: FixContext, stmt: import("typescript").Statement, keyName: string): boolean => {
  const block = stmt.parent
  if (block === undefined || !ctx.ts.isBlock(block)) return false
  const idx = block.statements.indexOf(stmt)
  return idx > 0 && hasAllDangerousKeys(block.statements[idx - 1]!.getText(ctx.sf), keyName)
}

const isAlreadyProtoGuarded = (ctx: FixContext, stmt: import("typescript").Statement, keyName: string): boolean =>
  prevSiblingGuardsProto(ctx, stmt, keyName) || hasEnclosingProtoGuard(ctx, stmt.parent, keyName)

const isEnclosingGuardIf = (ctx: FixContext, cur: TsNode, keyName: string): boolean => ctx.ts.isIfStatement(cur) && hasAllDangerousKeys(cur.expression.getText(ctx.sf), keyName)

const hasEnclosingProtoGuard = (ctx: FixContext, start: TsNode | undefined, keyName: string): boolean => {
  let cur: TsNode | undefined = start
  while (cur !== undefined && !isFunctionLikeNode(ctx.ts, cur)) {
    if (isEnclosingGuardIf(ctx, cur, keyName)) return true
    cur = cur.parent
  }
  return false
}

const isLoopNode = (ts: TsModule, node: TsNode): boolean =>
  new Set<number>([ts.SyntaxKind.ForStatement, ts.SyntaxKind.ForInStatement, ts.SyntaxKind.ForOfStatement, ts.SyntaxKind.WhileStatement, ts.SyntaxKind.DoStatement]).has(node.kind)

const loopOrFnAction = (ctx: FixContext, cur: TsNode): "continue" | "return" | "skip" | undefined => {
  if (isLoopNode(ctx.ts, cur)) return "continue"
  if (!isFunctionLikeNode(ctx.ts, cur)) return undefined
  return canReturnVoid(ctx.ts, cur) ? "return" : "skip"
}

const guardActionForNode = (ctx: FixContext, node: TsNode): "continue" | "return" | undefined => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    const action = loopOrFnAction(ctx, cur)
    if (action !== undefined) return action === "skip" ? undefined : action
    cur = cur.parent
  }
  return undefined
}

const hasValueReturn = (ts: TsModule, fn: FnNode): boolean => {
  if (fn.body === undefined || !ts.isBlock(fn.body)) return false
  let found = false
  const visit = (cur: TsNode): void => {
    if (found || (cur !== fn.body && isFunctionLikeNode(ts, cur))) return
    if (ts.isReturnStatement(cur) && cur.expression !== undefined) {
      found = true
      return
    }
    ts.forEachChild(cur, visit)
  }
  visit(fn.body)
  return found
}

const canReturnVoid = (ts: TsModule, fn: TsNode): boolean => {
  if (!isFnNode(ts, fn)) return false
  if (fn.type !== undefined) return fn.type.kind === ts.SyntaxKind.VoidKeyword
  return !hasValueReturn(ts, fn)
}

const extractAssignKeyIdent = (ts: TsModule, assign: import("typescript").BinaryExpression): string | undefined => {
  if (!ts.isElementAccessExpression(assign.left)) return undefined
  const keyExpr = unwrapExpr(ts, assign.left.argumentExpression)
  return ts.isIdentifier(keyExpr) ? keyExpr.text : undefined
}

const immediateEnclosingStmt = (ts: TsModule, node: TsNode): import("typescript").Statement | undefined => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && !isFunctionLikeNode(ts, cur)) {
    if (ts.isStatement(cur)) return cur
    cur = cur.parent
  }
  return undefined
}

const isDirectBlockChild = (ts: TsModule, stmt: import("typescript").Statement): boolean => stmt.parent !== undefined && ts.isBlock(stmt.parent)

const protoTargetForLine = (
  ctx: FixContext,
  line: number
): { readonly stmt: import("typescript").Statement; readonly key: string; readonly action: "continue" | "return" } | undefined => {
  const assign = findInnermostAtLine(ctx, line, (n): n is import("typescript").BinaryExpression => isDynamicWriteAssign(ctx.ts, n))
  if (assign === undefined) return undefined
  const key = extractAssignKeyIdent(ctx.ts, assign)
  const immediate = immediateEnclosingStmt(ctx.ts, assign)
  if (immediate === undefined || !isDirectBlockChild(ctx.ts, immediate)) return undefined
  const stmt = findEnclosingBlockStmt(ctx.ts, assign)
  if (stmt === undefined || key === undefined) return undefined
  return resolveProtoGuard(ctx, stmt, key)
}

const resolveProtoGuard = (
  ctx: FixContext,
  stmt: import("typescript").Statement,
  key: string
): { readonly stmt: import("typescript").Statement; readonly key: string; readonly action: "continue" | "return" } | undefined => {
  if (isAlreadyProtoGuarded(ctx, stmt, key)) return undefined
  const action = guardActionForNode(ctx, stmt)
  return action === undefined ? undefined : { stmt, key, action }
}

/** Rule 7: `core/proto-clobber` — insert dominating prototype-key guard before unguarded dynamic bracket writes. */
export const fixProtoClobberAtLine = (ctx: FixContext, line: number, code: string): TextEdit | undefined => {
  const target = protoTargetForLine(ctx, line)
  if (target === undefined) return undefined
  const start = target.stmt.getStart(ctx.sf)
  const indent = indentAt(ctx.code, start)
  const guard = `if (${target.key} === "__proto__" || ${target.key} === "constructor" || ${target.key} === "prototype") ${target.action};\n${indent}`
  return { start, end: start, replacement: guard, code, line: lineAtOffset(ctx.sf, start) }
}

type FnNode = import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression | import("typescript").MethodDeclaration

const isFnNode = (ts: TsModule, node: TsNode): node is FnNode =>
  new Set<number>([ts.SyntaxKind.FunctionDeclaration, ts.SyntaxKind.ArrowFunction, ts.SyntaxKind.FunctionExpression, ts.SyntaxKind.MethodDeclaration]).has(node.kind)

const varDeclNameOf = (ts: TsModule, parent: TsNode | undefined): string | undefined => {
  if (parent === undefined || !ts.isVariableDeclaration(parent)) return undefined
  return ts.isIdentifier(parent.name) ? parent.name.text : undefined
}

const fnNameOf = (ts: TsModule, fn: FnNode): string | undefined => {
  if (fn.name !== undefined && ts.isIdentifier(fn.name)) return fn.name.text
  return varDeclNameOf(ts, fn.parent)
}

const isMathMaxCallee = (ts: TsModule, expr: TsExpression): boolean =>
  ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression) && expr.expression.text === "Math" && expr.name.text === "max"

const isZeroNumericLiteral = (ts: TsModule, arg: TsExpression | undefined): boolean => arg !== undefined && ts.isNumericLiteral(arg) && Number(arg.text) === 0

const isMathMaxZero = (ts: TsModule, expr: TsExpression): boolean => {
  const inner = unwrapExpr(ts, expr)
  return ts.isCallExpression(inner) && isMathMaxCallee(ts, inner.expression) && isZeroNumericLiteral(ts, inner.arguments[0])
}

const isSimpleLeafNode = (ts: TsModule, node: TsNode): boolean =>
  new Set<number>([ts.SyntaxKind.NumericLiteral, ts.SyntaxKind.Identifier, ts.SyntaxKind.PropertyAccessExpression]).has(node.kind)

const isSimpleBinaryArith = (ts: TsModule, node: TsNode): boolean =>
  ts.isBinaryExpression(node) && [isArithOp(ts, node.operatorToken.kind), isSimpleArithNode(ts, node.left), isSimpleArithNode(ts, node.right)].every(Boolean)

const isSimpleArithNode = (ts: TsModule, node: TsNode): boolean => {
  if (isSimpleLeafNode(ts, node)) return true
  if (ts.isParenthesizedExpression(node)) return isSimpleArithNode(ts, node.expression)
  return isSimpleBinaryArith(ts, node)
}

const isArithOp = (ts: TsModule, kind: number): boolean => new Set<number>([ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken]).has(kind)

const containsSubtraction = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (cur: TsNode): void => {
    if (found) return
    if (ts.isBinaryExpression(cur) && cur.operatorToken.kind === ts.SyntaxKind.MinusToken) found = true
    ts.forEachChild(cur, visit)
  }
  visit(node)
  return found
}

const blockSingleReturn = (ts: TsModule, block: import("typescript").Block): TsExpression | undefined => {
  const returns = block.statements.filter((s): s is import("typescript").ReturnStatement => ts.isReturnStatement(s))
  const unique = returns.length === 1 && block.statements.every((s) => !hasNestedReturn(ts, s))
  return unique ? returns[0]?.expression : undefined
}

const singleReturnExprOf = (ts: TsModule, fn: FnNode): TsExpression | undefined => {
  if (fn.body === undefined) return undefined
  return ts.isBlock(fn.body) ? blockSingleReturn(ts, fn.body) : fn.body
}

const hasNestedReturn = (ts: TsModule, stmt: import("typescript").Statement): boolean => {
  if (ts.isReturnStatement(stmt)) return false
  let found = false
  const visit = (cur: TsNode): void => {
    if (found || isFunctionLikeNode(ts, cur)) return
    if (ts.isReturnStatement(cur)) found = true
    ts.forEachChild(cur, visit)
  }
  visit(stmt)
  return found
}

const isNumberReturnType = (ts: TsModule, fn: FnNode): boolean => fn.type === undefined || fn.type.kind === ts.SyntaxKind.NumberKeyword

const isPricingFnAtLine = (ctx: FixContext, node: TsNode, line: number): node is FnNode => {
  if (!isFnNode(ctx.ts, node) || !nodeCoversLine(ctx.sf, node, line)) return false
  return PRICING_NAME_RE.test(fnNameOf(ctx.ts, node) ?? "")
}

const findPricingFn = (ctx: FixContext, line: number): FnNode | undefined => {
  const fns = collectNodes(ctx.ts, ctx.sf, (n): n is FnNode => isPricingFnAtLine(ctx, n, line))
  fns.sort((a, b) => a.getEnd() - a.getStart(ctx.sf) - (b.getEnd() - b.getStart(ctx.sf)))
  return fns[0]
}

const isUnclampedSubtraction = (ts: TsModule, expr: TsExpression): boolean => [!isMathMaxZero(ts, expr), isSimpleArithNode(ts, expr), containsSubtraction(ts, expr)].every(Boolean)

const clampableReturnExpr = (ctx: FixContext, fn: FnNode): TsExpression | undefined => {
  if (!isNumberReturnType(ctx.ts, fn)) return undefined
  const retExpr = singleReturnExprOf(ctx.ts, fn)
  if (retExpr === undefined) return undefined
  return isUnclampedSubtraction(ctx.ts, retExpr) ? retExpr : undefined
}

/** Rule 8: `deep/systems/financial-negative-total` — clamp simple subtraction return in pricing function with `Math.max(0, ...)`. */
export const fixNegativeTotalAtLine = (ctx: FixContext, line: number, code: string): TextEdit | undefined => {
  const fn = findPricingFn(ctx, line)
  const retExpr = fn === undefined ? undefined : clampableReturnExpr(ctx, fn)
  if (retExpr === undefined) return undefined
  const raw = retExpr.getText(ctx.sf)
  return { start: retExpr.getStart(ctx.sf), end: retExpr.getEnd(), replacement: `Math.max(0, ${raw})`, code, line: lineAtOffset(ctx.sf, retExpr.getStart(ctx.sf)) }
}
