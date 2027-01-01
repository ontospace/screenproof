// Lightweight Houdini / abstract-interpretation function summary inference with bounded fixed-point propagation.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile, type TsStatement } from "../ast-utils"
import { getLC, signedNum } from "./mutation-guards"
import type { CallSummary, FunctionSummary, NumericInterval } from "./types"

type FnNode = import("typescript").FunctionDeclaration | import("typescript").FunctionExpression | import("typescript").ArrowFunction | import("typescript").MethodDeclaration

const returnInfo = (ts: TsModule, expr: TsExpression, prev: ReadonlyMap<string, FunctionSummary>) => {
  const u = unwrapExpr(ts, expr)
  if (u.kind === ts.SyntaxKind.NullKeyword) return { nonNull: false, nonNeg: false, constant: null as null }
  if (ts.isIdentifier(u) && u.text === "undefined") return { nonNull: false, nonNeg: false }
  const num = signedNum(ts, u)
  if (num !== undefined) return { nonNull: true, nonNeg: num >= 0, interval: { min: num, max: num } as NumericInterval, constant: num }
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return { nonNull: true, nonNeg: false, constant: u.text }
  if (u.kind === ts.SyntaxKind.TrueKeyword || u.kind === ts.SyntaxKind.FalseKeyword) return { nonNull: true, nonNeg: false, constant: u.kind === ts.SyntaxKind.TrueKeyword }
  if (ts.isObjectLiteralExpression(u) || ts.isArrayLiteralExpression(u) || ts.isNewExpression(u)) return { nonNull: true, nonNeg: false }
  if (ts.isPropertyAccessExpression(u) && (u.name.text === "length" || u.name.text === "size"))
    return { nonNull: true, nonNeg: true, interval: { min: 0, max: null } as NumericInterval }
  if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && u.expression.expression.getText() === "Math") {
    if (u.expression.name.text === "abs" || (u.expression.name.text === "max" && u.arguments.some((a) => (signedNum(ts, a) ?? -1) >= 0))) {
      return { nonNull: true, nonNeg: true, interval: { min: 0, max: null } as NumericInterval }
    }
  }
  if (ts.isCallExpression(u) && ts.isIdentifier(u.expression)) {
    const c = prev.get(u.expression.text)
    if (c !== undefined) {
      return {
        nonNull: c.returnsNonNull,
        nonNeg: c.returnsNonNegative,
        ...(c.returnInterval !== undefined ? { interval: c.returnInterval } : {}),
        ...(c.constantReturn !== undefined ? { constant: c.constantReturn } : {}),
      }
    }
  }
  return { nonNull: false, nonNeg: false }
}

const joinInterval = (a: NumericInterval | undefined, b: NumericInterval | undefined): NumericInterval | undefined =>
  a === undefined || b === undefined
    ? undefined
    : {
        min: a.min !== null && b.min !== null ? Math.min(a.min, b.min) : null,
        max: a.max !== null && b.max !== null ? Math.max(a.max, b.max) : null,
      }

const readArg = (ts: TsModule, arg: TsExpression): number | string | boolean | null | "empty-array" | undefined => {
  const u = unwrapExpr(ts, arg)
  const n = signedNum(ts, u)
  if (n !== undefined) return n
  if (u.kind === ts.SyntaxKind.NullKeyword) return null
  if (ts.isStringLiteral(u)) return u.text
  if (u.kind === ts.SyntaxKind.TrueKeyword || u.kind === ts.SyntaxKind.FalseKeyword) return u.kind === ts.SyntaxKind.TrueKeyword
  return ts.isArrayLiteralExpression(u) && u.elements.length === 0 ? "empty-array" : undefined
}

const isExitStmt = (ts: TsModule, s: TsStatement): boolean =>
  ts.isReturnStatement(s) || ts.isThrowStatement(s) || (ts.isBlock(s) && s.statements.some((i) => ts.isReturnStatement(i) || ts.isThrowStatement(i)))

const extractGuardFacts = (
  ts: TsModule,
  cond: TsExpression,
  params: readonly string[]
): { readonly nonNull: readonly string[]; readonly nonZero: readonly string[]; readonly nonEmpty: readonly string[] } => {
  const nonNull: string[] = []
  const nonZero: string[] = []
  const nonEmpty: string[] = []
  const c = unwrapExpr(ts, cond)
  if (ts.isPrefixUnaryExpression(c) && c.operator === ts.SyntaxKind.ExclamationToken) {
    const op = unwrapExpr(ts, c.operand)
    if (ts.isIdentifier(op) && params.includes(op.text)) {
      nonNull.push(op.text)
      nonZero.push(op.text)
    } else if (ts.isPropertyAccessExpression(op) && op.name.text === "length") {
      const base = unwrapExpr(ts, op.expression)
      if (ts.isIdentifier(base) && params.includes(base.text)) nonEmpty.push(base.text)
    }
    return { nonNull, nonZero, nonEmpty }
  }
  if (!ts.isBinaryExpression(c)) return { nonNull, nonZero, nonEmpty }
  const op = c.operatorToken.kind
  const eq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
  const le = op === ts.SyntaxKind.LessThanEqualsToken
  const ge = op === ts.SyntaxKind.GreaterThanEqualsToken
  const l = unwrapExpr(ts, c.left)
  const r = unwrapExpr(ts, c.right)
  const checkSide = (symExpr: TsExpression, litExpr: TsExpression, isLeZero: boolean): void => {
    const s = unwrapExpr(ts, symExpr)
    const lv = unwrapExpr(ts, litExpr)
    const isNull = lv.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(lv) && lv.text === "undefined")
    const isZero = signedNum(ts, lv) === 0
    if (ts.isIdentifier(s) && params.includes(s.text)) {
      if (eq && isNull) nonNull.push(s.text)
      if ((eq || isLeZero) && isZero) nonZero.push(s.text)
    } else if (ts.isPropertyAccessExpression(s) && s.name.text === "length") {
      const base = unwrapExpr(ts, s.expression)
      if (ts.isIdentifier(base) && params.includes(base.text) && (eq || isLeZero) && isZero) nonEmpty.push(base.text)
    }
  }
  checkSide(l, r, le)
  checkSide(r, l, ge)
  return { nonNull, nonZero, nonEmpty }
}

const summarizeFn = (ts: TsModule, sf: TsSourceFile, name: string, fn: FnNode, isExported: boolean, prev: ReadonlyMap<string, FunctionSummary>): FunctionSummary => {
  const params = fn.parameters.map((p) => (ts.isIdentifier(p.name) ? p.name.text : "")).filter((s) => s.length > 0)
  const paramNonNullGuards = new Set<string>()
  const paramNonZeroGuards = new Set<string>()
  const paramNonEmptyGuards = new Set<string>()
  const dividesByParams = new Set<string>()
  const indexesZeroParams = new Set<string>()
  const divUsedBeforeGuard = new Set<string>()
  const idxUsedBeforeGuard = new Set<string>()
  const calls: CallSummary[] = []
  const returns: TsExpression[] = []
  const alwaysThrows = fn.body !== undefined && ts.isBlock(fn.body) && fn.body.statements.length === 1 && ts.isThrowStatement(fn.body.statements[0]!)
  const walkUses = (n: TsNode): void => {
    if (ts.isFunctionLike(n) && n !== fn) return
    if (ts.isReturnStatement(n) && n.expression !== undefined) returns.push(n.expression)
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) {
      const lc = getLC(sf, n)
      calls.push({ callee: n.expression.text, line: lc.line, column: lc.column, args: n.arguments.map((a) => readArg(ts, a)) })
    }
    if (ts.isBinaryExpression(n) && (n.operatorToken.kind === ts.SyntaxKind.SlashToken || n.operatorToken.kind === ts.SyntaxKind.PercentToken)) {
      const r = unwrapExpr(ts, n.right)
      if (ts.isIdentifier(r) && params.includes(r.text)) {
        dividesByParams.add(r.text)
        if (!paramNonZeroGuards.has(r.text)) divUsedBeforeGuard.add(r.text)
      }
    }
    if (ts.isElementAccessExpression(n) && n.argumentExpression !== undefined && signedNum(ts, n.argumentExpression) === 0) {
      const recv = unwrapExpr(ts, n.expression)
      if (ts.isIdentifier(recv) && params.includes(recv.text)) {
        indexesZeroParams.add(recv.text)
        if (!paramNonEmptyGuards.has(recv.text)) idxUsedBeforeGuard.add(recv.text)
      }
    }
    ts.forEachChild(n, walkUses)
  }
  if (fn.body !== undefined && ts.isBlock(fn.body)) {
    for (const s of fn.body.statements) {
      if (ts.isIfStatement(s) && isExitStmt(ts, s.thenStatement)) {
        const g = extractGuardFacts(ts, s.expression, params)
        for (const p of g.nonNull) paramNonNullGuards.add(p)
        for (const p of g.nonZero) {
          if (!divUsedBeforeGuard.has(p)) paramNonZeroGuards.add(p)
        }
        for (const p of g.nonEmpty) {
          if (!idxUsedBeforeGuard.has(p)) paramNonEmptyGuards.add(p)
        }
      }
      walkUses(s)
    }
  } else if (fn.body !== undefined) {
    returns.push(fn.body)
    walkUses(fn.body)
  }
  let returnsNonNull = returns.length > 0
  let returnsNonNegative = returns.length > 0
  let interval: NumericInterval | undefined
  let constantReturn: number | string | boolean | null | undefined
  let hasConst = returns.length > 0
  for (let i = 0; i < returns.length; i += 1) {
    const info = returnInfo(ts, returns[i]!, prev)
    if (!info.nonNull) returnsNonNull = false
    if (!info.nonNeg) returnsNonNegative = false
    interval = i === 0 ? info.interval : joinInterval(interval, info.interval)
    if (info.constant === undefined) hasConst = false
    else if (i === 0) constantReturn = info.constant
    else if (constantReturn !== info.constant) hasConst = false
  }
  return {
    name,
    line: getLC(sf, fn).line,
    filePath: sf.fileName,
    isExported,
    params,
    paramNonNullGuards,
    paramNonZeroGuards,
    paramNonEmptyGuards,
    dividesByParams,
    indexesZeroParams,
    returnsNonNull,
    returnsNonNegative,
    ...(interval !== undefined ? { returnInterval: interval } : {}),
    ...(hasConst && constantReturn !== undefined ? { constantReturn } : {}),
    alwaysThrows,
    calls,
  }
}

/** Infer lightweight Houdini function summaries with bounded fixed-point propagation across a source file. */
export const inferFunctionSummaries = (ts: TsModule, sf: TsSourceFile): ReadonlyMap<string, FunctionSummary> => {
  const exported = new Set<string>()
  for (const stmt of sf.statements) {
    if (ts.isExportDeclaration(stmt) && stmt.exportClause !== undefined && ts.isNamedExports(stmt.exportClause)) {
      for (const spec of stmt.exportClause.elements) exported.add((spec.propertyName ?? spec.name).text)
    } else if (ts.isExportAssignment(stmt) && ts.isIdentifier(stmt.expression)) exported.add(stmt.expression.text)
  }
  const defs: { readonly name: string; readonly node: FnNode; readonly isExported: boolean }[] = []
  for (const stmt of sf.statements) {
    const isExp = (ts.canHaveModifiers(stmt) ? ts.getModifiers(stmt) : undefined)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined) defs.push({ name: stmt.name.text, node: stmt, isExported: isExp || exported.has(stmt.name.text) })
    else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.initializer !== undefined) {
          const init = unwrapExpr(ts, d.initializer)
          if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) defs.push({ name: d.name.text, node: init, isExported: isExp || exported.has(d.name.text) })
        }
      }
    }
  }
  let summaries = new Map<string, FunctionSummary>()
  for (let pass = 0; pass < 3; pass += 1) {
    const next = new Map<string, FunctionSummary>()
    for (const d of defs) next.set(d.name, summarizeFn(ts, sf, d.name, d.node, d.isExported, summaries))
    summaries = next
  }
  return summaries
}
