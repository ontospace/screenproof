// AST pattern and guard helpers used by auto-proof mutation and path-state checks.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { symKey } from "./smt-encode"

export type ConstValueMap = ReadonlyMap<string, number | string | boolean | null | undefined>

export interface GroupByInfo {
  readonly source: string
  readonly keyProp?: string
  readonly isIdentity?: boolean
  readonly keyFn?: string
}

const MUTATING_METHOD_RE = /^(?:pop|shift|splice|push|unshift|clear|delete)$/

/** Resolve an identifier, `this`, or dotted property chain to a canonical key string. */
export const colExprKey = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (u.kind === ts.SyntaxKind.ThisKeyword) return "this"
  if (ts.isPropertyAccessExpression(u)) {
    const b = colExprKey(ts, u.expression)
    return b !== undefined ? `${b}.${u.name.text}` : undefined
  }
  return undefined
}

/** True when `expr` is a non-null, non-undefined literal (`"x"`, `1`, `true`, `false`). */
export const isNonNullishLiteral = (ts: TsModule, expr: TsExpression): boolean => {
  const u = unwrapExpr(ts, expr)
  return ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u) || ts.isNumericLiteral(u) || u.kind === ts.SyntaxKind.TrueKeyword || u.kind === ts.SyntaxKind.FalseKeyword
}

/** Extract the base `arr[N]` access of an optional chain (`rest[0]?.kind` -> `{ arr: "rest", index: 0, elKey: "rest[0]" }`). */
export const extractOptChainElBase = (ts: TsModule, expr: TsExpression): { readonly arr: string; readonly index: number; readonly elKey: string } | undefined => {
  let cur: TsExpression = unwrapExpr(ts, expr)
  let sawOpt = false
  while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur) || ts.isCallExpression(cur)) {
    if (cur.questionDotToken !== undefined) sawOpt = true
    const next = unwrapExpr(ts, cur.expression)
    if (ts.isElementAccessExpression(next) && next.argumentExpression !== undefined && sawOpt) {
      const arr = symKey(ts, next.expression)
      const idx = unwrapExpr(ts, next.argumentExpression)
      if (arr !== undefined && ts.isNumericLiteral(idx) && /^\d+$/.test(idx.text)) {
        const index = Number(idx.text)
        if (Number.isInteger(index) && index >= 0) return { arr, index, elKey: `${arr}[${index}]` }
      }
    }
    cur = next
  }
  return undefined
}

/** Evaluate a loop lower bound string (literal or constant identifier) to an integer. */
export const evalLoopLowBound = (ts: TsModule, raw: string, consts: ConstValueMap): number | undefined => {
  const trimmed = raw.trim()
  if (/^\d+$/.test(trimmed)) return Number(trimmed)
  if (/^[A-Za-z_]\w*$/.test(trimmed)) {
    const v = consts.get(trimmed)
    return typeof v === "number" && Number.isInteger(v) ? v : undefined
  }
  const st = ts.createSourceFile("__lb.ts", `const _ = ${trimmed}`, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS).statements[0]
  if (st !== undefined && ts.isVariableStatement(st) && st.declarationList.declarations[0]?.initializer !== undefined) {
    const n = signedNum(ts, st.declarationList.declarations[0].initializer, consts)
    return n !== undefined && Number.isInteger(n) ? n : undefined
  }
  return undefined
}

/** Return the 1-indexed line and column of an AST node's start position. */
export const getLC = (sf: TsSourceFile, node: TsNode): { readonly line: number; readonly column: number } => {
  const lc = sf.getLineAndCharacterOfPosition(node.getStart(sf))
  return { line: lc.line + 1, column: lc.character + 1 }
}

/** Narrow an expression to a TypeScript `Identifier`. */
export const isIdent = (ts: TsModule, e: TsExpression): e is import("typescript").Identifier => ts.isIdentifier(e)

/** Evaluate a constant numeric expression, optionally resolving identifiers from `consts`. */
export const signedNum = (ts: TsModule, expr: TsExpression, consts?: ConstValueMap): number | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) return Number(u.text)
  if (ts.isIdentifier(u) && consts !== undefined) {
    const v = consts.get(u.text)
    return typeof v === "number" ? v : undefined
  }
  if (ts.isPrefixUnaryExpression(u)) {
    const inner = signedNum(ts, u.operand, consts)
    if (inner !== undefined) return u.operator === ts.SyntaxKind.MinusToken ? -inner : u.operator === ts.SyntaxKind.PlusToken ? inner : undefined
  }
  if (ts.isBinaryExpression(u)) {
    const l = signedNum(ts, u.left, consts)
    const r = signedNum(ts, u.right, consts)
    if (l !== undefined && r !== undefined) {
      if (u.operatorToken.kind === ts.SyntaxKind.PlusToken) return l + r
      if (u.operatorToken.kind === ts.SyntaxKind.MinusToken) return l - r
      if (u.operatorToken.kind === ts.SyntaxKind.AsteriskToken) return l * r
    }
  }
  return undefined
}

/** Collect identifiers mutated by unary updates, assignments, or mutating collection calls inside `root`. */
export const mutatedNames = (ts: TsModule, root: TsNode): Set<string> => {
  const out = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isFunctionLike(n) && n !== root) return
    if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) {
      const op = unwrapExpr(ts, n.operand)
      if (isIdent(ts, op)) out.add(op.text)
      else if (ts.isPropertyAccessExpression(op) && isIdent(ts, unwrapExpr(ts, op.expression))) {
        out.add((unwrapExpr(ts, op.expression) as import("typescript").Identifier).text)
      }
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const lhs = unwrapExpr(ts, n.left)
      if (isIdent(ts, lhs)) out.add(lhs.text)
      else if (ts.isPropertyAccessExpression(lhs) && isIdent(ts, unwrapExpr(ts, lhs.expression))) {
        out.add((unwrapExpr(ts, lhs.expression) as import("typescript").Identifier).text)
      }
    } else if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && MUTATING_METHOD_RE.test(n.expression.name.text)) {
      const recv = unwrapExpr(ts, n.expression.expression)
      if (isIdent(ts, recv)) out.add(recv.text)
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return out
}

/** Check if an expression is `base.length - k` (e.g. `arr.length - 1`) and return `{ base, offset }`. */
export const parseLenMinusOffset = (ts: TsModule, expr: TsExpression): { readonly base: string; readonly offset: number } | undefined => {
  const u = unwrapExpr(ts, expr)
  if (!ts.isBinaryExpression(u) || u.operatorToken.kind !== ts.SyntaxKind.MinusToken) return undefined
  const lk = symKey(ts, u.left)
  const r = unwrapExpr(ts, u.right)
  if (lk === undefined || !lk.endsWith(".length") || !ts.isNumericLiteral(r)) return undefined
  const offset = Number(r.text)
  if (!Number.isInteger(offset) || offset <= 0) return undefined
  return { base: lk.slice(0, -7), offset }
}

/** Check if an expression is `ident + k` where `k > 0` integer literal. */
export const parseIdentPlusOffset = (ts: TsModule, expr: TsExpression): { readonly name: string; readonly offset: number } | undefined => {
  const u = unwrapExpr(ts, expr)
  if (!ts.isBinaryExpression(u) || u.operatorToken.kind !== ts.SyntaxKind.PlusToken) return undefined
  const l = unwrapExpr(ts, u.left)
  const r = unwrapExpr(ts, u.right)
  if (ts.isIdentifier(l) && ts.isNumericLiteral(r)) {
    const offset = Number(r.text)
    if (Number.isInteger(offset) && offset > 0) return { name: l.text, offset }
  }
  return undefined
}

/** Check if an expression is `ident + varName` (two identifiers). */
export const parseIdentPlusVar = (ts: TsModule, expr: TsExpression): { readonly name: string; readonly addVar: string } | undefined => {
  const u = unwrapExpr(ts, expr)
  if (!ts.isBinaryExpression(u) || u.operatorToken.kind !== ts.SyntaxKind.PlusToken) return undefined
  const l = unwrapExpr(ts, u.left)
  const r = unwrapExpr(ts, u.right)
  return ts.isIdentifier(l) && ts.isIdentifier(r) ? { name: l.text, addVar: r.text } : undefined
}

/** Stable symbolic key for identifiers, property chains, and constant-index element accesses (`arr[1]`). */
export const guardElKey = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isElementAccessExpression(u) && u.argumentExpression !== undefined) {
    const base = symKey(ts, u.expression)
    const idx = unwrapExpr(ts, u.argumentExpression)
    if (base !== undefined && ts.isNumericLiteral(idx) && /^\d+$/.test(idx.text)) return `${base}[${idx.text}]`
  }
  return undefined
}

/** Count mandatory (non-optional, top-level) capturing groups in a regex pattern string. */
export const countMandatoryRegexGroups = (pattern: string): number => {
  let count = 0
  let inClass = false
  let depth = 0
  const opens: boolean[] = []
  let altAtDepth = false
  for (let i = 0; i < pattern.length; i += 1) {
    const ch = pattern[i]!
    if (ch === "\\") {
      i += 1
      continue
    }
    if (inClass) {
      if (ch === "]") inClass = false
      continue
    }
    if (ch === "[") inClass = true
    else if (ch === "|" && depth === 0) altAtDepth = true
    else if (ch === "(") {
      const next = pattern[i + 1]
      const cap = next !== "?" || (pattern[i + 2] === "<" && pattern[i + 3] !== "=" && pattern[i + 3] !== "!")
      if (depth === 0 && cap) opens.push(true)
      else opens.push(false)
      depth += 1
    } else if (ch === ")" && depth > 0) {
      depth -= 1
      const wasCap = opens.pop() === true
      const q = pattern[i + 1]
      const optional = q === "?" || q === "*" || (q === "{" && /^\{0\b/.test(pattern.slice(i + 1)))
      if (depth === 0 && wasCap && !optional && !altAtDepth) count += 1
    }
  }
  return altAtDepth ? 0 : count
}

/** Extract non-empty tuple element length from a TS type node (direct or array-of-tuple). */
export const extractTupleMinLen = (ts: TsModule, t: import("typescript").TypeNode | undefined): { readonly self?: number; readonly elem?: number } => {
  if (t === undefined) return {}
  if (ts.isParenthesizedTypeNode(t)) return extractTupleMinLen(ts, t.type)
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) return extractTupleMinLen(ts, t.type)
  if (ts.isTupleTypeNode(t)) {
    let req = 0
    for (const el of t.elements) {
      if (ts.isOptionalTypeNode(el) || ts.isRestTypeNode(el) || (ts.isNamedTupleMember(el) && (el.questionToken !== undefined || el.dotDotDotToken !== undefined))) break
      req += 1
    }
    return req > 0 ? { self: req } : {}
  }
  if (ts.isArrayTypeNode(t)) {
    const inner = extractTupleMinLen(ts, t.elementType)
    return inner.self !== undefined ? { elem: inner.self } : {}
  }
  return {}
}

/** True when `node` (walking through parens/!) is tested for truthiness or nullish equality in a guard. */
export const isElementAccessTruthinessGuard = (ts: TsModule, u: TsExpression): boolean => {
  let cur: TsNode = u
  while (cur.parent !== undefined && ts.isParenthesizedExpression(cur.parent)) cur = cur.parent
  const p = cur.parent
  if (p === undefined) return false
  if (ts.isPrefixUnaryExpression(p) && p.operator === ts.SyntaxKind.ExclamationToken) return true
  if (ts.isIfStatement(p) && p.expression === cur) return true
  if (ts.isWhileStatement(p) && p.expression === cur) return true
  if (ts.isConditionalExpression(p) && p.condition === cur) return true
  if (ts.isBinaryExpression(p)) {
    const op = p.operatorToken.kind
    if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) return true
    if (
      op === ts.SyntaxKind.EqualsEqualsEqualsToken ||
      op === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
      op === ts.SyntaxKind.EqualsEqualsToken ||
      op === ts.SyntaxKind.ExclamationEqualsToken
    ) {
      const other = unwrapExpr(ts, p.left === cur ? p.right : p.left)
      return other.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(other) && other.text === "undefined")
    }
  }
  return false
}

/** True when `expr` is directly guarded by optional chaining (`arr[i]?.x`, `arr?.[i]`) or nullish coalescing (`arr[i] ?? 0`). */
export const isOptOrNullishIndexed = (ts: TsModule, u: TsExpression): boolean => {
  if (ts.isElementAccessExpression(u) && u.questionDotToken !== undefined) return true
  let cur: TsNode = u
  while (cur.parent !== undefined && ts.isParenthesizedExpression(cur.parent)) cur = cur.parent
  const p = cur.parent
  if (p === undefined) return false
  if ((ts.isPropertyAccessExpression(p) || ts.isElementAccessExpression(p) || ts.isCallExpression(p)) && p.expression === cur && p.questionDotToken !== undefined) return true
  return ts.isBinaryExpression(p) && p.left === cur && p.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken
}

/** True when `const v = arr[i]` is followed by an early-exit guard checking `!v`, `v === undefined`, or `v == null`. */
export const isDeclGuardedByNext = (ts: TsModule, stmts: readonly import("typescript").Statement[], idx: number, name: string): boolean => {
  const next = stmts[idx + 1]
  if (next === undefined || !ts.isIfStatement(next)) return false
  const th = next.thenStatement
  const exits =
    ts.isReturnStatement(th) ||
    ts.isThrowStatement(th) ||
    ts.isContinueStatement(th) ||
    ts.isBreakStatement(th) ||
    (ts.isBlock(th) && th.statements.some((s) => ts.isReturnStatement(s) || ts.isThrowStatement(s) || ts.isContinueStatement(s) || ts.isBreakStatement(s))) ||
    (ts.isExpressionStatement(th) && ts.isCallExpression(th.expression) && /^(?:fail|throw|abort|exit)/i.test(th.expression.expression.getText()))
  if (!exits) return false
  let guardsName = false
  const scan = (e: TsExpression): void => {
    const u = unwrapExpr(ts, e)
    if (guardsName) return
    if (
      ts.isPrefixUnaryExpression(u) &&
      u.operator === ts.SyntaxKind.ExclamationToken &&
      ts.isIdentifier(unwrapExpr(ts, u.operand)) &&
      (unwrapExpr(ts, u.operand) as import("typescript").Identifier).text === name
    )
      guardsName = true
    else if (ts.isBinaryExpression(u) && (u.operatorToken.kind === ts.SyntaxKind.BarBarToken || u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)) {
      scan(u.left)
      scan(u.right)
    } else if (ts.isBinaryExpression(u) && (u.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken || u.operatorToken.kind === ts.SyntaxKind.EqualsEqualsToken)) {
      const l = unwrapExpr(ts, u.left)
      const r = unwrapExpr(ts, u.right)
      const isNullish = (x: TsExpression): boolean => x.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(x) && x.text === "undefined")
      if ((ts.isIdentifier(l) && l.text === name && isNullish(r)) || (ts.isIdentifier(r) && r.text === name && isNullish(l))) guardsName = true
    }
  }
  scan(next.expression)
  return guardsName
}

/** Return true when `root` contains a call, constructor, or await outside nested functions. */
export const hasCallIn = (ts: TsModule, root: TsNode | undefined): boolean => {
  if (root === undefined) return false
  let found = false
  const visit = (n: TsNode): void => {
    if (found || (n !== root && ts.isFunctionLike(n))) return
    if (ts.isCallExpression(n) || ts.isNewExpression(n) || ts.isAwaitExpression(n)) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}

/** Collect root identifiers referenced in a pure loop condition expression (returns undefined if impure). */
export const collectCondVars = (ts: TsModule, expr: TsExpression): { readonly vars: Set<string>; readonly hasNonLenProp: boolean } | undefined => {
  const vars = new Set<string>()
  let hasNonLenProp = false
  let impure = false
  const rootOf = (e: TsExpression): string | undefined => {
    const u = unwrapExpr(ts, e)
    if (ts.isIdentifier(u)) return u.text === "undefined" || u.text === "NaN" || u.text === "Infinity" ? undefined : u.text
    if (ts.isPropertyAccessExpression(u)) return rootOf(u.expression)
    return undefined
  }
  const visit = (n: TsNode): void => {
    if (impure) return
    if (
      ts.isCallExpression(n) ||
      ts.isNewExpression(n) ||
      ts.isAwaitExpression(n) ||
      (ts.isPrefixUnaryExpression(n) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) ||
      ts.isPostfixUnaryExpression(n)
    ) {
      impure = true
      return
    }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      impure = true
      return
    }
    if (ts.isPropertyAccessExpression(n)) {
      if (n.name.text !== "length") hasNonLenProp = true
      const root = rootOf(n)
      if (root !== undefined) vars.add(root)
      return
    }
    if (ts.isIdentifier(n)) {
      if (n.text !== "undefined" && n.text !== "NaN" && n.text !== "Infinity") vars.add(n.text)
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(expr)
  return impure ? undefined : { vars, hasNonLenProp }
}

/** Extract `//@ requires <expr>` pure preconditions from comments inside or immediately above a function. */
export const extractRequiresPreconditions = (ts: TsModule, sf: import("typescript").SourceFile, fn: import("typescript").FunctionLikeDeclaration): string[] => {
  const out: string[] = []
  const text = sf.getFullText()
  const collect = (raw: string): void => {
    const re = /\/\/@\s*requires\s+([^\n]+)/g
    let m: RegExpExecArray | null
    while ((m = re.exec(raw)) !== null) {
      const expr = (m[1] ?? "").trim()
      if (expr.length > 0 && !/\\result|\bforall\b|\bexists\b|==>/.test(expr)) out.push(expr)
    }
  }
  const leadRanges = ts.getLeadingCommentRanges(text, fn.getFullStart())
  if (leadRanges !== undefined) for (const r of leadRanges) collect(text.slice(r.pos, r.end))
  if (fn.body !== undefined && ts.isBlock(fn.body)) {
    const first = fn.body.statements[0]
    const headEnd = first !== undefined ? first.getStart(sf) : fn.body.getEnd()
    collect(text.slice(fn.body.getStart(sf), headEnd))
  }
  return out
}
