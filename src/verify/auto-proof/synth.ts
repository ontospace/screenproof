// Loop invariant, termination ranking-function, and recursion/SCC analyzer.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { callsMethodOnOwner, isSpliceShrinkOrGrow, shrinksTarget } from "./loop-patterns"
import { colExprKey, collectCondVars, getLC, hasCallIn, isIdent, mutatedNames, signedNum, type ConstValueMap as ConstMap } from "./mutation-guards"
import type { LoopInvariant } from "./types"

export { inferFunctionSummaries } from "./summary"
export { analyzeRecursionInFile } from "./recursion"

const evalSimpleBool = (ts: TsModule, expr: TsExpression, consts: ConstMap): boolean | undefined => {
  const u = unwrapExpr(ts, expr)
  if (u.kind === ts.SyntaxKind.TrueKeyword) return true
  if (u.kind === ts.SyntaxKind.FalseKeyword) return false
  if (ts.isNumericLiteral(u)) return Number(u.text) !== 0
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return u.text.length > 0
  if (u.kind === ts.SyntaxKind.NullKeyword) return false
  if (ts.isIdentifier(u)) {
    if (u.text === "undefined" || u.text === "NaN") return false
    const v = consts.get(u.text)
    if (v !== undefined) return Boolean(v)
    return undefined
  }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
    const inner = evalSimpleBool(ts, u.operand, consts)
    return inner !== undefined ? !inner : undefined
  }
  return undefined
}

const collectConstValues = (ts: TsModule, sf: TsSourceFile): Map<string, number | string | boolean | null | undefined> => {
  const out = new Map<string, number | string | boolean | null | undefined>()
  const visit = (n: TsNode): void => {
    if (ts.isVariableStatement(n) && (n.declarationList.flags & ts.NodeFlags.Const) !== 0) {
      for (const d of n.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const init = unwrapExpr(ts, d.initializer)
        const num = signedNum(ts, init, out)
        if (num !== undefined) out.set(d.name.text, num)
        else if (init.kind === ts.SyntaxKind.TrueKeyword) out.set(d.name.text, true)
        else if (init.kind === ts.SyntaxKind.FalseKeyword) out.set(d.name.text, false)
        else if (ts.isStringLiteral(init)) out.set(d.name.text, init.text)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return out
}

const collectLocalInitBools = (ts: TsModule, sf: TsSourceFile): Map<string, boolean> => {
  const out = new Map<string, boolean>()
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const init = unwrapExpr(ts, n.initializer)
      if (init.kind === ts.SyntaxKind.TrueKeyword) out.set(n.name.text, true)
      else if (init.kind === ts.SyntaxKind.FalseKeyword) out.set(n.name.text, false)
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return out
}

const collLenOf = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (!ts.isPropertyAccessExpression(u) || u.name.text !== "length") return undefined
  return colExprKey(ts, u.expression)
}

const stepDelta = (ts: TsModule, inc: TsExpression | undefined, name: string): number | undefined => {
  if (inc === undefined) return 0
  const u = unwrapExpr(ts, inc)
  if (ts.isPostfixUnaryExpression(u) || ts.isPrefixUnaryExpression(u)) {
    const op = unwrapExpr(ts, u.operand)
    if (!isIdent(ts, op) || op.text !== name) return 0
    return u.operator === ts.SyntaxKind.PlusPlusToken ? 1 : u.operator === ts.SyntaxKind.MinusMinusToken ? -1 : undefined
  }
  if (!ts.isBinaryExpression(u)) {
    return !mutatedNames(ts, u).has(name) && !hasCallIn(ts, u) ? 0 : undefined
  }
  const lhs = unwrapExpr(ts, u.left)
  if (!isIdent(ts, lhs) || lhs.text !== name) {
    return !mutatedNames(ts, u).has(name) && !hasCallIn(ts, u) ? 0 : undefined
  }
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

const mulStepFactor = (ts: TsModule, inc: TsExpression | undefined, name: string): number | undefined => {
  if (inc === undefined) return undefined
  const u = unwrapExpr(ts, inc)
  if (!ts.isBinaryExpression(u)) return undefined
  const lhs = unwrapExpr(ts, u.left)
  if (!isIdent(ts, lhs) || lhs.text !== name) return undefined
  if (u.operatorToken.kind === ts.SyntaxKind.AsteriskEqualsToken) return signedNum(ts, u.right)
  if (u.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isBinaryExpression(unwrapExpr(ts, u.right))) {
    const b = unwrapExpr(ts, u.right) as import("typescript").BinaryExpression
    const bl = unwrapExpr(ts, b.left)
    const k = signedNum(ts, b.right)
    if (isIdent(ts, bl) && bl.text === name && b.operatorToken.kind === ts.SyntaxKind.AsteriskToken) return k
  }
  return undefined
}

const hasEscape = (ts: TsModule, root: TsNode, consts: ConstMap): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found || (ts.isFunctionLike(n) && n !== root)) return
    if (ts.isIfStatement(n)) {
      const b = evalSimpleBool(ts, n.expression, consts)
      if (b === false) {
        if (n.elseStatement !== undefined) visit(n.elseStatement)
        return
      }
      if (b === true) {
        visit(n.thenStatement)
        return
      }
    }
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

const stepDirs = (ts: TsModule, body: TsNode, name: string): { readonly up: boolean; readonly down: boolean; readonly nonIntStep: boolean; readonly resetConst: boolean } => {
  let up = false
  let down = false
  let nonIntStep = false
  let resetConst = false
  const visit = (n: TsNode): void => {
    if (ts.isFunctionLike(n) && n !== body) return
    const d = ts.isExpression(n) ? stepDelta(ts, n, name) : undefined
    if (d !== undefined && d > 0) {
      up = true
      if (!Number.isInteger(d)) nonIntStep = true
    } else if (d !== undefined && d < 0) {
      down = true
      if (!Number.isInteger(d)) nonIntStep = true
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && isIdent(ts, unwrapExpr(ts, n.left))) {
      if ((unwrapExpr(ts, n.left) as import("typescript").Identifier).text === name) {
        if (signedNum(ts, n.right) !== undefined) resetConst = true
        up = true
        down = true
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return { up, down, nonIntStep, resetConst }
}

const mkLoop = (base: Omit<LoopInvariant, "isTerminating">, reason?: string, forceUnproved = false): LoopInvariant => ({
  ...base,
  isTerminating: reason === undefined && !forceUnproved,
  ...(forceUnproved && reason === undefined ? { rankingExpr: "unknown" } : {}),
  ...(reason !== undefined ? { rankingExpr: "diverges", nonTerminationReason: reason } : {}),
})

export const analyzeForLoop = (ts: TsModule, sf: TsSourceFile, node: import("typescript").ForStatement, consts: ConstMap = new Map()): LoopInvariant => {
  const { line, column } = getLC(sf, node)
  const escaped = hasEscape(ts, node.statement, consts)
  const condBool = node.condition !== undefined ? evalSimpleBool(ts, node.condition, consts) : true
  if (node.condition === undefined || condBool === true) {
    return mkLoop(
      { kind: "generic", line, column, indexVar: "", rankingExpr: "none" },
      escaped ? undefined : "unbounded for loop has no reachable break, return, throw, await, or yield",
      escaped
    )
  }
  let indexVar = ""
  let initExpr: TsExpression | undefined
  if (node.initializer !== undefined && ts.isVariableDeclarationList(node.initializer) && node.initializer.declarations.length === 1) {
    const decl = node.initializer.declarations[0]
    if (decl !== undefined && ts.isIdentifier(decl.name)) {
      indexVar = decl.name.text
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
  const checkUnmodifiedCond = (): LoopInvariant | undefined => {
    if (escaped) return undefined
    const cv = collectCondVars(ts, cond)
    if (cv === undefined || cv.vars.size === 0) return undefined
    if (cv.hasNonLenProp && (hasCallIn(ts, node.statement) || hasCallIn(ts, node.incrementor))) return undefined
    const allMuts = new Set<string>(mutatedNames(ts, node.statement))
    if (node.incrementor !== undefined) for (const m of mutatedNames(ts, node.incrementor)) allMuts.add(m)
    if ([...cv.vars].every((v) => !allMuts.has(v))) {
      return mkLoop(
        { kind: "generic", line, column, indexVar, rankingExpr: "none" },
        `none of condition variables (${[...cv.vars].join(", ")}) are updated in "${cond.getText(sf)}"`
      )
    }
    return undefined
  }
  if (indexVar.length === 0 || !ts.isBinaryExpression(cond))
    return checkUnmodifiedCond() ?? mkLoop({ kind: "generic", line, column, indexVar, rankingExpr: "unknown" }, undefined, true)
  const lhs = unwrapExpr(ts, cond.left)
  if (!isIdent(ts, lhs) || lhs.text !== indexVar) return checkUnmodifiedCond() ?? mkLoop({ kind: "generic", line, column, indexVar, rankingExpr: "unknown" }, undefined, true)

  const op = cond.operatorToken.kind
  const isUp = op === ts.SyntaxKind.LessThanToken || op === ts.SyntaxKind.LessThanEqualsToken
  const isDown = op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.GreaterThanEqualsToken
  if (!isUp && !isDown) return checkUnmodifiedCond() ?? mkLoop({ kind: "generic", line, column, indexVar, rankingExpr: "unknown" }, undefined, true)

  const step = stepDelta(ts, node.incrementor, indexVar)
  const mulFactor = mulStepFactor(ts, node.incrementor, indexVar)
  const bodyMuts = mutatedNames(ts, node.statement)
  const bodyMutated = bodyMuts.has(indexVar)
  const boundText = cond.right.getText(sf)
  const initText = initExpr?.getText(sf)
  const initNum = initExpr !== undefined ? signedNum(ts, initExpr, consts) : undefined
  const inclusive = op === ts.SyntaxKind.LessThanEqualsToken || op === ts.SyntaxKind.GreaterThanEqualsToken
  const col = isUp ? collLenOf(ts, cond.right) : initExpr !== undefined && ts.isBinaryExpression(initExpr) ? collLenOf(ts, initExpr.left) : collLenOf(ts, initExpr ?? cond.right)
  const collectionMutated = col !== undefined && bodyMuts.has(col)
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
    bodyMutated,
    collectionMutated,
    rankingExpr: isUp ? `${boundText} - ${indexVar}${inclusive ? " + 1" : ""}` : `${indexVar} - ${boundText}${inclusive ? " + 1" : ""}`,
  }

  // Float ULP stall: e.g. for (let x = 1e16; x < 1e16 + 10; x += 1)
  if (initNum !== undefined && step !== undefined && step !== 0 && initNum + step === initNum && !bodyMutated && !escaped) {
    return mkLoop(base, `floating-point step (${step}) cannot advance "${indexVar}" from ${initNum} due to precision loss`)
  }
  const condVarInfo = collectCondVars(ts, cond)
  const allMuts = new Set<string>(bodyMuts)
  if (node.incrementor !== undefined) for (const m of mutatedNames(ts, node.incrementor)) allMuts.add(m)
  const condUnmodified =
    !escaped &&
    condVarInfo !== undefined &&
    condVarInfo.vars.size > 0 &&
    !(condVarInfo.hasNonLenProp && (hasCallIn(ts, node.statement) || hasCallIn(ts, node.incrementor))) &&
    [...condVarInfo.vars].every((v) => !allMuts.has(v))
  if (step === 0 && !bodyMutated && !escaped) {
    if (condUnmodified) return mkLoop(base, `loop counter "${indexVar}" is never updated inside "${indexVar} ${opText} ${boundText}"`)
    return mkLoop(base, undefined, true)
  }
  if (isUp && step !== undefined && step < 0 && !bodyMutated && !escaped)
    return mkLoop(base, `loop counter "${indexVar}" moves downward (${step}) while checking "${indexVar} ${opText} ${boundText}"`)
  if (isDown && step !== undefined && step > 0 && !bodyMutated && !escaped)
    return mkLoop(base, `loop counter "${indexVar}" moves upward (+${step}) while checking "${indexVar} ${opText} ${boundText}"`)

  if (mulFactor !== undefined && !bodyMutated && !escaped) {
    if (initNum === 0 || mulFactor === 0 || mulFactor === 1) {
      return mkLoop(base, `multiplicative update "${indexVar} *= ${mulFactor}" can stall at ${initNum ?? indexVar}`)
    }
    return mkLoop(base, undefined, true)
  }

  if (bodyMutated && !escaped) {
    if (isUp && step === 1 && col !== undefined) {
      const spliceRes = isSpliceShrinkOrGrow(ts, node.statement, indexVar, col, consts)
      if (spliceRes === "shrink") return mkLoop({ ...base, rankingExpr: `${col}.length - ${indexVar}` })
      if (spliceRes === "grow") return mkLoop(base, undefined, true)
    }
    const dirs = stepDirs(ts, node.statement, indexVar)
    if (dirs.resetConst) return mkLoop(base, `loop counter "${indexVar}" is overwritten inside the loop body`)
    if (isUp && dirs.down && !dirs.up && (step === undefined || step <= 1)) {
      return mkLoop(base, `loop counter "${indexVar}" is decremented inside an upward loop body`)
    }
    if (isDown && dirs.up && !dirs.down && (step === undefined || step >= -1)) {
      return mkLoop(base, `loop counter "${indexVar}" is incremented inside a downward loop body`)
    }
    return mkLoop(base, undefined, true)
  }

  const directionOk = step !== undefined && ((isUp && step > 0) || (isDown && step < 0))
  if (!directionOk || bodyMutated || collectionMutated) {
    return mkLoop(base, undefined, true)
  }
  return mkLoop(base)
}

const analyzeWhileLike = (
  ts: TsModule,
  sf: TsSourceFile,
  node: import("typescript").WhileStatement | import("typescript").DoStatement,
  consts: ConstMap,
  initBools: ReadonlyMap<string, boolean>
): LoopInvariant => {
  const { line, column } = getLC(sf, node)
  const cond = unwrapExpr(ts, node.expression)
  const escaped = hasEscape(ts, node.statement, consts)
  const condBool = evalSimpleBool(ts, cond, consts)
  const mutated = mutatedNames(ts, node.statement)
  if (condBool === true) {
    return mkLoop(
      { kind: "generic", line, column, indexVar: "", rankingExpr: "none" },
      escaped ? undefined : `constant truthy \`while (${cond.getText(sf)})\` loop has no reachable break, return, throw, await, or yield`,
      escaped
    )
  }
  if (ts.isPrefixUnaryExpression(cond) && cond.operator === ts.SyntaxKind.ExclamationToken && isIdent(ts, unwrapExpr(ts, cond.operand))) {
    const flag = (unwrapExpr(ts, cond.operand) as import("typescript").Identifier).text
    if (initBools.get(flag) === false && !mutated.has(flag) && !escaped) {
      return mkLoop({ kind: "generic", line, column, indexVar: flag, rankingExpr: "none" }, `loop condition "!${flag}" is never updated in loop body`)
    }
  }
  if (isIdent(ts, cond) && initBools.get(cond.text) === true && !mutated.has(cond.text) && !escaped) {
    return mkLoop({ kind: "generic", line, column, indexVar: cond.text, rankingExpr: "none" }, `loop condition "${cond.text}" is never updated in loop body`)
  }
  if (!ts.isBinaryExpression(cond)) return mkLoop({ kind: "generic", line, column, indexVar: "", rankingExpr: "unknown" }, undefined, true)

  const lhs = unwrapExpr(ts, cond.left)
  const rhs = unwrapExpr(ts, cond.right)
  const op = cond.operatorToken.kind
  const lhsCol = collLenOf(ts, lhs)
  if (
    lhsCol !== undefined &&
    (op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken) &&
    signedNum(ts, rhs, consts) === 0
  ) {
    if (shrinksTarget(ts, node.statement, lhsCol))
      return mkLoop({ kind: "while-shrink", line, column, indexVar: lhsCol, targetCollection: lhsCol, rankingExpr: `${lhsCol}.length` })
    if (!mutated.has(lhsCol) && !escaped) {
      if (callsMethodOnOwner(ts, node.statement, lhsCol))
        return mkLoop({ kind: "while-shrink", line, column, indexVar: lhsCol, targetCollection: lhsCol, rankingExpr: "unknown" }, undefined, true)
      return mkLoop(
        { kind: "while-shrink", line, column, indexVar: lhsCol, targetCollection: lhsCol, rankingExpr: "none" },
        `loop checks "${lhsCol}.length > 0" but "${lhsCol}" is never mutated or shrunk`
      )
    }
  }
  if (isIdent(ts, lhs) && (op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken)) {
    const lDir = stepDirs(ts, node.statement, lhs.text)
    if (lDir.nonIntStep && !escaped) {
      return mkLoop(
        { kind: "while-bound", line, column, indexVar: lhs.text, upperBound: rhs.getText(sf), rankingExpr: "none" },
        `exact equality "${lhs.text} ${cond.operatorToken.getText(sf)} ${rhs.getText(sf)}" with non-integer step may never match due to float rounding`
      )
    }
  }
  if (isIdent(ts, lhs) && (op === ts.SyntaxKind.LessThanToken || op === ts.SyntaxKind.LessThanEqualsToken)) {
    const lDir = stepDirs(ts, node.statement, lhs.text)
    const rName = isIdent(ts, rhs) ? rhs.text : undefined
    const rDir = rName !== undefined ? stepDirs(ts, node.statement, rName) : { up: false, down: false, nonIntStep: false, resetConst: false }
    const inc = op === ts.SyntaxKind.LessThanEqualsToken
    const rhsText = rhs.getText(sf)
    if (rName !== undefined && lDir.up && rDir.down && !lDir.down && !rDir.up)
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
    const rhsStable = signedNum(ts, rhs, consts) !== undefined || (rName !== undefined && !mutated.has(rName))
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
  return mkLoop({ kind: "generic", line, column, indexVar: "", rankingExpr: "unknown" }, undefined, true)
}

/** Synthesize invariants and termination measures for every loop in a source file. */
export const analyzeLoopsInFile = (ts: TsModule, sf: TsSourceFile): readonly LoopInvariant[] => {
  const consts = collectConstValues(ts, sf)
  const initBools = collectLocalInitBools(ts, sf)
  const results: LoopInvariant[] = []
  const visit = (n: TsNode): void => {
    if (ts.isForStatement(n)) results.push(analyzeForLoop(ts, sf, n, consts))
    else if (ts.isWhileStatement(n) || ts.isDoStatement(n)) results.push(analyzeWhileLike(ts, sf, n, consts, initBools))
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return results
}
