// Loop invariant, termination ranking-function, and lightweight Houdini function summary synthesizer.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { LoopInvariant, RecursionIssue, RecursionProof } from "./types"

export { inferFunctionSummaries } from "./summary"

type FnNode = import("typescript").FunctionDeclaration | import("typescript").FunctionExpression | import("typescript").ArrowFunction | import("typescript").MethodDeclaration

const getLC = (sf: TsSourceFile, node: TsNode): { readonly line: number; readonly column: number } => {
  const lc = sf.getLineAndCharacterOfPosition(node.getStart(sf))
  return { line: lc.line + 1, column: lc.character + 1 }
}

const isIdent = (ts: TsModule, e: TsExpression): e is import("typescript").Identifier => ts.isIdentifier(e)

const signedNum = (ts: TsModule, expr: TsExpression): number | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u)) return Number(u.text)
  if (ts.isPrefixUnaryExpression(u)) {
    const inner = unwrapExpr(ts, u.operand)
    if (ts.isNumericLiteral(inner) && u.operator === ts.SyntaxKind.MinusToken) return -Number(inner.text)
    if (ts.isNumericLiteral(inner) && u.operator === ts.SyntaxKind.PlusToken) return Number(inner.text)
  }
  return undefined
}

const collLenOf = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (!ts.isPropertyAccessExpression(u) || u.name.text !== "length") return undefined
  const base = unwrapExpr(ts, u.expression)
  return isIdent(ts, base) ? base.text : undefined
}

const stepDelta = (ts: TsModule, inc: TsExpression | undefined, name: string): number | undefined => {
  if (inc === undefined) return 0
  const u = unwrapExpr(ts, inc)
  if (ts.isPostfixUnaryExpression(u) || ts.isPrefixUnaryExpression(u)) {
    const op = unwrapExpr(ts, u.operand)
    if (!isIdent(ts, op) || op.text !== name) return undefined
    return u.operator === ts.SyntaxKind.PlusPlusToken ? 1 : u.operator === ts.SyntaxKind.MinusMinusToken ? -1 : undefined
  }
  if (!ts.isBinaryExpression(u)) return undefined
  const lhs = unwrapExpr(ts, u.left)
  if (!isIdent(ts, lhs) || lhs.text !== name) return undefined
  const rhs = signedNum(ts, u.right)
  if (u.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken && rhs !== undefined) return rhs
  if (u.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken && rhs !== undefined) return -rhs
  if (u.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isBinaryExpression(unwrapExpr(ts, u.right))) {
    const b = unwrapExpr(ts, u.right) as import("typescript").BinaryExpression
    const bl = unwrapExpr(ts, b.left)
    const k = signedNum(ts, b.right)
    if (isIdent(ts, bl) && bl.text === name && k !== undefined) {
      return b.operatorToken.kind === ts.SyntaxKind.PlusToken ? k : b.operatorToken.kind === ts.SyntaxKind.MinusToken ? -k : undefined
    }
  }
  return undefined
}

const hasEscape = (ts: TsModule, root: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found || (ts.isFunctionLike(n) && n !== root)) return
    if (ts.isBreakStatement(n) || ts.isReturnStatement(n) || ts.isThrowStatement(n) || ts.isAwaitExpression(n) || ts.isYieldExpression(n)) {
      found = true
      return
    }
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && `${n.expression.expression.getText()}.${n.expression.name.text}` === "process.exit") {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}

const mutatedNames = (ts: TsModule, root: TsNode): Set<string> => {
  const out = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isFunctionLike(n) && n !== root) return
    if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) {
      const op = unwrapExpr(ts, n.operand)
      if (isIdent(ts, op)) out.add(op.text)
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const lhs = unwrapExpr(ts, n.left)
      if (isIdent(ts, lhs)) out.add(lhs.text)
      else if (ts.isPropertyAccessExpression(lhs) && isIdent(ts, unwrapExpr(ts, lhs.expression))) out.add((unwrapExpr(ts, lhs.expression) as import("typescript").Identifier).text)
    } else if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && /^(?:pop|shift|splice|push|unshift|clear|delete)$/.test(n.expression.name.text)) {
      const recv = unwrapExpr(ts, n.expression.expression)
      if (isIdent(ts, recv)) out.add(recv.text)
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return out
}

const stepDirs = (ts: TsModule, body: TsNode, name: string): { readonly up: boolean; readonly down: boolean } => {
  let up = false
  let down = false
  const visit = (n: TsNode): void => {
    if (ts.isFunctionLike(n) && n !== body) return
    const d = ts.isExpression(n) ? stepDelta(ts, n, name) : undefined
    if (d !== undefined && d > 0) up = true
    else if (d !== undefined && d < 0) down = true
    else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && isIdent(ts, unwrapExpr(ts, n.left))) {
      if ((unwrapExpr(ts, n.left) as import("typescript").Identifier).text === name) {
        up = true
        down = true
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return { up, down }
}

const isTrueLit = (ts: TsModule, expr: TsExpression | undefined): boolean => expr !== undefined && unwrapExpr(ts, expr).kind === ts.SyntaxKind.TrueKeyword

const mkLoop = (base: Omit<LoopInvariant, "isTerminating">, reason?: string): LoopInvariant => ({
  ...base,
  isTerminating: reason === undefined,
  ...(reason !== undefined ? { rankingExpr: "diverges", nonTerminationReason: reason } : {}),
})

export const analyzeForLoop = (ts: TsModule, sf: TsSourceFile, node: import("typescript").ForStatement): LoopInvariant => {
  const { line, column } = getLC(sf, node)
  const escaped = hasEscape(ts, node.statement)
  if (node.condition === undefined || isTrueLit(ts, node.condition)) {
    return mkLoop({ kind: "generic", line, column, indexVar: "", rankingExpr: "none" }, escaped ? undefined : "unbounded for(;;) loop has no break, return, throw, await, or yield")
  }
  let indexVar = ""
  let initExpr: TsExpression | undefined
  if (node.initializer !== undefined && ts.isVariableDeclarationList(node.initializer) && node.initializer.declarations.length === 1) {
    const decl = node.initializer.declarations[0]
    if (decl !== undefined && isIdent(ts, decl.name as unknown as TsExpression)) {
      indexVar = (decl.name as import("typescript").Identifier).text
      initExpr = decl.initializer
    }
  } else if (node.initializer !== undefined && ts.isBinaryExpression(node.initializer) && node.initializer.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
    const lhs = unwrapExpr(ts, node.initializer.left)
    if (isIdent(ts, lhs)) {
      indexVar = lhs.text
      initExpr = node.initializer.right
    }
  }
  const cond = unwrapExpr(ts, node.condition)
  if (indexVar.length === 0 || !ts.isBinaryExpression(cond)) return mkLoop({ kind: "generic", line, column, indexVar, rankingExpr: "unknown" })
  const lhs = unwrapExpr(ts, cond.left)
  if (!isIdent(ts, lhs) || lhs.text !== indexVar) return mkLoop({ kind: "generic", line, column, indexVar, rankingExpr: "unknown" })

  const op = cond.operatorToken.kind
  const isUp = op === ts.SyntaxKind.LessThanToken || op === ts.SyntaxKind.LessThanEqualsToken
  const isDown = op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.GreaterThanEqualsToken
  if (!isUp && !isDown) return mkLoop({ kind: "generic", line, column, indexVar, rankingExpr: "unknown" })

  const step = stepDelta(ts, node.incrementor, indexVar)
  const bodyMutated = mutatedNames(ts, node.statement).has(indexVar)
  const boundText = cond.right.getText(sf)
  const initText = initExpr?.getText(sf)
  const inclusive = op === ts.SyntaxKind.LessThanEqualsToken || op === ts.SyntaxKind.GreaterThanEqualsToken
  const col = isUp ? collLenOf(ts, cond.right) : initExpr !== undefined && ts.isBinaryExpression(initExpr) ? collLenOf(ts, initExpr.left) : collLenOf(ts, initExpr ?? cond.right)
  const opText = cond.operatorToken.getText(sf)
  const base = {
    kind: (isUp ? "for-up" : "for-down") as "for-up" | "for-down",
    line,
    column,
    indexVar,
    ...(isUp ? (initText !== undefined ? { lowerBound: initText } : {}) : { lowerBound: boundText, lowerInclusive: inclusive }),
    ...(isUp ? { upperBound: boundText, upperInclusive: inclusive } : initText !== undefined ? { upperBound: initText, upperInclusive: true } : {}),
    ...(col !== undefined ? { targetCollection: col } : {}),
    ...(step !== undefined ? { step } : {}),
    rankingExpr: isUp ? `${boundText} - ${indexVar}${inclusive ? " + 1" : ""}` : `${indexVar} - ${boundText}${inclusive ? " + 1" : ""}`,
  }
  if (step === 0 && !bodyMutated && !escaped) return mkLoop(base, `loop counter "${indexVar}" is never updated inside "${indexVar} ${opText} ${boundText}"`)
  if (isUp && step !== undefined && step < 0 && !bodyMutated && !escaped)
    return mkLoop(base, `loop counter "${indexVar}" moves downward (${step}) while checking "${indexVar} ${opText} ${boundText}"`)
  if (isDown && step !== undefined && step > 0 && !bodyMutated && !escaped)
    return mkLoop(base, `loop counter "${indexVar}" moves upward (+${step}) while checking "${indexVar} ${opText} ${boundText}"`)
  return mkLoop(base)
}

const shrinksTarget = (ts: TsModule, body: TsNode, target: string): boolean => {
  let shrinks = false
  const visit = (n: TsNode): void => {
    if (shrinks || (ts.isFunctionLike(n) && n !== body)) return
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && /^(?:pop|shift|splice|clear)$/.test(n.expression.name.text)) {
      const recv = unwrapExpr(ts, n.expression.expression)
      if (isIdent(ts, recv) && recv.text === target) {
        shrinks = true
        return
      }
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && isIdent(ts, unwrapExpr(ts, n.left))) {
      const rhs = unwrapExpr(ts, n.right)
      if ((unwrapExpr(ts, n.left) as import("typescript").Identifier).text === target && ts.isCallExpression(rhs) && ts.isPropertyAccessExpression(rhs.expression)) {
        const recv = unwrapExpr(ts, rhs.expression.expression)
        if (isIdent(ts, recv) && recv.text === target && (rhs.expression.name.text === "slice" || rhs.expression.name.text === "substring")) {
          shrinks = true
          return
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return shrinks
}

const analyzeWhileLike = (ts: TsModule, sf: TsSourceFile, node: import("typescript").WhileStatement | import("typescript").DoStatement): LoopInvariant => {
  const { line, column } = getLC(sf, node)
  const cond = unwrapExpr(ts, node.expression)
  const escaped = hasEscape(ts, node.statement)
  if (isTrueLit(ts, cond))
    return mkLoop(
      { kind: "generic", line, column, indexVar: "", rankingExpr: "none" },
      escaped ? undefined : "constant `while (true)` loop has no break, return, throw, await, or yield"
    )
  if (!ts.isBinaryExpression(cond)) return mkLoop({ kind: "generic", line, column, indexVar: "", rankingExpr: "unknown" })

  const lhs = unwrapExpr(ts, cond.left)
  const rhs = unwrapExpr(ts, cond.right)
  const op = cond.operatorToken.kind
  const mutated = mutatedNames(ts, node.statement)
  const lhsCol = collLenOf(ts, lhs)
  if (
    lhsCol !== undefined &&
    (op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken) &&
    signedNum(ts, rhs) === 0
  ) {
    if (shrinksTarget(ts, node.statement, lhsCol))
      return mkLoop({ kind: "while-shrink", line, column, indexVar: lhsCol, targetCollection: lhsCol, rankingExpr: `${lhsCol}.length` })
    if (!mutated.has(lhsCol) && !escaped)
      return mkLoop(
        { kind: "while-shrink", line, column, indexVar: lhsCol, targetCollection: lhsCol, rankingExpr: "none" },
        `loop checks "${lhsCol}.length > 0" but "${lhsCol}" is never mutated or shrunk`
      )
  }
  if (isIdent(ts, lhs) && (op === ts.SyntaxKind.LessThanToken || op === ts.SyntaxKind.LessThanEqualsToken)) {
    const lDir = stepDirs(ts, node.statement, lhs.text)
    const rName = isIdent(ts, rhs) ? rhs.text : undefined
    const rDir = rName !== undefined ? stepDirs(ts, node.statement, rName) : { up: false, down: false }
    const inc = op === ts.SyntaxKind.LessThanEqualsToken
    const rhsText = rhs.getText(sf)
    if (rName !== undefined && lDir.up && rDir.down)
      return mkLoop({
        kind: "while-two-pointer",
        line,
        column,
        indexVar: lhs.text,
        upperBound: rName,
        upperInclusive: inc,
        rankingExpr: `${rName} - ${lhs.text}${inc ? " + 1" : ""}`,
      })
    if (lDir.up && !lDir.down && !mutated.has(rName ?? ""))
      return mkLoop({
        kind: "while-bound",
        line,
        column,
        indexVar: lhs.text,
        upperBound: rhsText,
        upperInclusive: inc,
        rankingExpr: `${rhsText} - ${lhs.text}${inc ? " + 1" : ""}`,
      })
    if (rName !== undefined && rDir.down && !rDir.up && !mutated.has(lhs.text))
      return mkLoop({ kind: "while-bound", line, column, indexVar: rName, lowerBound: lhs.text, lowerInclusive: inc, rankingExpr: `${rName} - ${lhs.text}` })
    const rhsStable = signedNum(ts, rhs) !== undefined || (rName !== undefined && !mutated.has(rName))
    if (!mutated.has(lhs.text) && rhsStable && !escaped)
      return mkLoop(
        { kind: "while-bound", line, column, indexVar: lhs.text, upperBound: rhsText, rankingExpr: "none" },
        `neither "${lhs.text}" nor "${rhsText}" is updated in loop body`
      )
    if (lDir.down && !lDir.up && rhsStable && !escaped)
      return mkLoop(
        { kind: "while-bound", line, column, indexVar: lhs.text, upperBound: rhsText, rankingExpr: "none" },
        `loop variable "${lhs.text}" only decreases while checking "${lhs.text} ${cond.operatorToken.getText(sf)} ${rhsText}"`
      )
  }
  return mkLoop({ kind: "generic", line, column, indexVar: "", rankingExpr: "unknown" })
}

/** Synthesize invariants and termination measures for every loop in a source file. */
export const analyzeLoopsInFile = (ts: TsModule, sf: TsSourceFile): readonly LoopInvariant[] => {
  const results: LoopInvariant[] = []
  const visit = (n: TsNode): void => {
    if (ts.isForStatement(n)) results.push(analyzeForLoop(ts, sf, n))
    else if (ts.isWhileStatement(n) || ts.isDoStatement(n)) results.push(analyzeWhileLike(ts, sf, n))
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return results
}

const smallerMeasure = (ts: TsModule, arg: TsExpression, param: string): string | undefined => {
  const u = unwrapExpr(ts, arg)
  if (ts.isBinaryExpression(u)) {
    const l = unwrapExpr(ts, u.left)
    const r = signedNum(ts, u.right)
    if (
      isIdent(ts, l) &&
      l.text === param &&
      r !== undefined &&
      ((u.operatorToken.kind === ts.SyntaxKind.MinusToken && r > 0) || (u.operatorToken.kind === ts.SyntaxKind.SlashToken && r >= 2))
    )
      return param
  }
  if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression)) {
    const m = u.expression.name.text
    if ((m === "floor" || m === "trunc") && u.arguments.length === 1 && u.expression.expression.getText() === "Math") return smallerMeasure(ts, u.arguments[0]!, param)
    const recv = unwrapExpr(ts, u.expression.expression)
    if (m === "slice" && isIdent(ts, recv) && recv.text === param && u.arguments.length >= 1 && (signedNum(ts, u.arguments[0]!) ?? 0) > 0) return `${param}.length`
  }
  if (
    ts.isPropertyAccessExpression(u) &&
    isIdent(ts, unwrapExpr(ts, u.expression)) &&
    (unwrapExpr(ts, u.expression) as import("typescript").Identifier).text === param &&
    /^(?:next|left|right|parent|children)$/.test(u.name.text)
  ) {
    return `${param} (structural)`
  }
  return undefined
}

const checkFnRec = (ts: TsModule, sf: TsSourceFile, name: string, fn: FnNode, issues: RecursionIssue[], proofs: RecursionProof[]): void => {
  if (fn.body === undefined || !ts.isBlock(fn.body)) return
  const params = fn.parameters.map((p) => (ts.isIdentifier(p.name) ? p.name.text : "")).filter((s) => s.length > 0)
  const calls: { readonly node: import("typescript").CallExpression; readonly guarded: boolean }[] = []
  let sawBase = false
  let hasFx = false
  const hasExit = (root: TsNode): boolean => {
    let ok = false
    const scan = (n: TsNode): void => {
      if (ok || (ts.isFunctionLike(n) && n !== fn)) return
      if (ts.isReturnStatement(n) || ts.isThrowStatement(n)) ok = true
      else ts.forEachChild(n, scan)
    }
    scan(root)
    return ok
  }
  const visit = (n: TsNode, g: boolean): void => {
    if (ts.isFunctionLike(n) && n !== fn) return
    if (ts.isAwaitExpression(n) || ts.isYieldExpression(n)) hasFx = true
    if (ts.isIfStatement(n)) {
      if (hasExit(n.thenStatement) || (n.elseStatement !== undefined && hasExit(n.elseStatement))) sawBase = true
      visit(n.expression, g)
      visit(n.thenStatement, true)
      if (n.elseStatement !== undefined) visit(n.elseStatement, true)
      return
    }
    if (ts.isConditionalExpression(n) || ts.isSwitchStatement(n) || ts.isForStatement(n) || ts.isWhileStatement(n) || ts.isForOfStatement(n)) {
      sawBase = true
      ts.forEachChild(n, (c) => visit(c, true))
      return
    }
    if (ts.isBinaryExpression(n) && (n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || n.operatorToken.kind === ts.SyntaxKind.BarBarToken)) {
      sawBase = true
      visit(n.left, g)
      visit(n.right, true)
      return
    }
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === name) calls.push({ node: n, guarded: g })
    ts.forEachChild(n, (c) => visit(c, g))
  }
  for (const stmt of fn.body.statements) {
    visit(stmt, false)
    if (
      !ts.isIfStatement(stmt) &&
      !ts.isSwitchStatement(stmt) &&
      !ts.isForStatement(stmt) &&
      !ts.isWhileStatement(stmt) &&
      (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt))
    )
      break
  }
  if (calls.length === 0) return
  const unguarded = calls.find((c) => !c.guarded)
  if (unguarded !== undefined && !sawBase) {
    const lc = getLC(sf, unguarded.node)
    issues.push({ fnName: name, line: lc.line, column: lc.column, reason: `function "${name}" calls itself unconditionally with no base case` })
    return
  }
  const mutated = mutatedNames(ts, fn.body)
  if (
    !hasFx &&
    params.length > 0 &&
    calls.every(
      (c) =>
        c.node.arguments.length === fn.parameters.length &&
        c.node.arguments.every((a, i) => {
          const u = unwrapExpr(ts, a)
          return params[i] !== undefined && isIdent(ts, u) && u.text === params[i] && !mutated.has(params[i]!)
        })
    )
  ) {
    const lc = getLC(sf, calls[0]!.node)
    issues.push({ fnName: name, line: lc.line, column: lc.column, reason: `recursive call "${name}(${params.join(", ")})" passes all parameters unchanged` })
    return
  }
  for (const c of calls) {
    for (let i = 0; i < c.node.arguments.length; i += 1) {
      const m = params[i] !== undefined ? smallerMeasure(ts, c.node.arguments[i]!, params[i]!) : undefined
      if (m !== undefined) {
        proofs.push({ fnName: name, line: getLC(sf, fn).line, rankingExpr: m })
        return
      }
    }
  }
}

/** Detect non-terminating direct recursion and terminating structural/numeric recursion. */
export const analyzeRecursionInFile = (ts: TsModule, sf: TsSourceFile): { readonly issues: readonly RecursionIssue[]; readonly proofs: readonly RecursionProof[] } => {
  const issues: RecursionIssue[] = []
  const proofs: RecursionProof[] = []
  const visit = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name !== undefined) checkFnRec(ts, sf, n.name.text, n, issues, proofs)
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const init = unwrapExpr(ts, n.initializer)
      if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) checkFnRec(ts, sf, n.name.text, init, issues, proofs)
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return { issues, proofs }
}
