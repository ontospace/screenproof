// lemmascript-exempt(io-adapter): AST guard polarity, post-await control-flow reachability, and local cleanup indirection analysis for P11 React effects.
import type { SetterCallInfo } from "./types"

export type TsModule = typeof import("typescript")
export type TsNode = import("typescript").Node
export type TsSourceFile = import("typescript").SourceFile
export type TsFnBody = import("typescript").Block | import("typescript").Expression

export const getLine = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const isFnBoundary = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)

const ABORT_TRUE_RE = /^(?:cancelled|canceled|aborted|disposed)$/
const ALIVE_TRUE_RE = /^(?:mounted|isMounted|active|isActive)$/

interface GuardPolarity {
  readonly abortWhenTrue: boolean
  readonly varName: string
}

/** Parse a guard expression with polarity: `abortWhenTrue=true` for `cancelled`, `signal.aborted`, `!mounted`. */
export const parseCancelGuardExpr = (ts: TsModule, sf: TsSourceFile, expr: import("typescript").Expression, negated = false): GuardPolarity | undefined => {
  if (ts.isParenthesizedExpression(expr)) return parseCancelGuardExpr(ts, sf, expr.expression, negated)
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) {
    return parseCancelGuardExpr(ts, sf, expr.operand, !negated)
  }
  if (ts.isBinaryExpression(expr)) {
    const op = expr.operatorToken.kind
    if (op === ts.SyntaxKind.BarBarToken || op === ts.SyntaxKind.AmpersandAmpersandToken) {
      const l = parseCancelGuardExpr(ts, sf, expr.left, negated)
      const r = parseCancelGuardExpr(ts, sf, expr.right, negated)
      const wantAbort = (!negated && op === ts.SyntaxKind.BarBarToken) || (negated && op === ts.SyntaxKind.AmpersandAmpersandToken)
      if (l !== undefined && l.abortWhenTrue === wantAbort) return l
      if (r !== undefined && r.abortWhenTrue === wantAbort) return r
      return undefined
    }
  }
  const text = expr.getText(sf).trim()
  if (ABORT_TRUE_RE.test(text) || /(?:^|\.)aborted$/.test(text)) {
    return { abortWhenTrue: !negated, varName: text }
  }
  if (ALIVE_TRUE_RE.test(text)) {
    return { abortWhenTrue: negated, varName: text }
  }
  return undefined
}

const stmtUnconditionallyReturns = (ts: TsModule, stmt: import("typescript").Statement): boolean => {
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) return true
  if (ts.isBlock(stmt)) return stmt.statements.some((s) => stmtUnconditionallyReturns(ts, s))
  return false
}

export const extractEnclosingGuard = (
  ts: TsModule,
  sf: TsSourceFile,
  node: TsNode,
  boundary: TsNode
): { readonly guarded: boolean; readonly varName?: string; readonly cond?: string } => {
  let cur: TsNode = node
  let firstCond: string | undefined
  while (cur !== boundary && cur.parent !== undefined) {
    const parent = cur.parent
    if (ts.isIfStatement(parent)) {
      const condText = parent.expression.getText(sf)
      if (firstCond === undefined) firstCond = condText
      const pol = parseCancelGuardExpr(ts, sf, parent.expression)
      if (pol !== undefined) {
        const inThen = cur === parent.thenStatement
        // Alive in then-branch iff `!abortWhenTrue`; alive in else-branch iff `abortWhenTrue`.
        const isAlive = inThen ? !pol.abortWhenTrue : pol.abortWhenTrue
        return { guarded: isAlive, varName: pol.varName, cond: condText }
      }
    }
    if (ts.isBlock(parent)) {
      const idx = parent.statements.findIndex((s) => s === cur)
      for (let i = 0; i < idx; i += 1) {
        const prev = parent.statements[i]!
        if (ts.isIfStatement(prev) && stmtUnconditionallyReturns(ts, prev.thenStatement)) {
          const pol = parseCancelGuardExpr(ts, sf, prev.expression)
          if (pol !== undefined && pol.abortWhenTrue) {
            return { guarded: true, varName: pol.varName, cond: prev.expression.getText(sf) }
          }
        }
      }
    }
    if (isFnBoundary(ts, parent) && parent !== boundary) break
    cur = parent
  }
  return { guarded: false, ...(firstCond !== undefined ? { cond: firstCond } : {}) }
}

export const isCancelCleanupSatisfied = (varName: string | undefined, hasCancelFlag: boolean, hasAbort: boolean): boolean => {
  if (varName !== undefined && /aborted$/.test(varName)) return hasAbort
  return hasCancelFlag || hasAbort
}

/** Collect setter call sites that are control-flow reachable AFTER `awaitNode` within the enclosing async function. */
export const collectPostAwaitSetters = (
  ts: TsModule,
  sf: TsSourceFile,
  awaitNode: TsNode,
  boundary: TsNode,
  setterToState: ReadonlyMap<string, string>,
  effectIndex: number,
  awaitId: string,
  hasCancelFlag: boolean,
  hasAbort: boolean
): SetterCallInfo[] => {
  const out: SetterCallInfo[] = []
  const seenLines = new Set<number>()
  const scanSubtree = (root: TsNode, guardBoundary: TsNode): void => {
    const visit = (n: TsNode): void => {
      if (isFnBoundary(ts, n) && n !== guardBoundary) return
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) {
        const stateName = setterToState.get(n.expression.text)
        const ln = getLine(sf, n)
        if (stateName !== undefined && !seenLines.has(ln)) {
          seenLines.add(ln)
          const guard = extractEnclosingGuard(ts, sf, n, guardBoundary)
          out.push({
            setter: n.expression.text,
            stateName,
            line: ln,
            isFunctional: n.arguments[0] !== undefined && (ts.isArrowFunction(n.arguments[0]) || ts.isFunctionExpression(n.arguments[0])),
            argText: n.arguments[0]?.getText(sf) ?? "",
            readsStateDirectly: false,
            blockKey: awaitId,
            guardedByCancel: guard.guarded && isCancelCleanupSatisfied(guard.varName, hasCancelFlag, hasAbort),
            ...(guard.varName !== undefined ? { guardVar: guard.varName } : {}),
            insideEffectIndex: effectIndex,
            inLoopOrAsync: true,
          })
        }
      }
      ts.forEachChild(n, visit)
    }
    visit(root)
  }

  let fnBoundary: TsNode = boundary
  let cur: TsNode = awaitNode
  while (cur.parent !== undefined && cur !== boundary) {
    if (isFnBoundary(ts, cur.parent)) {
      fnBoundary = cur.parent
      break
    }
    cur = cur.parent
  }

  cur = awaitNode
  while (cur !== fnBoundary && cur.parent !== undefined) {
    const parent = cur.parent
    if (ts.isBlock(parent)) {
      const idx = parent.statements.findIndex((s) => s === cur)
      if (idx >= 0) {
        for (let i = idx + 1; i < parent.statements.length; i += 1) scanSubtree(parent.statements[i]!, fnBoundary)
      }
    } else if (ts.isTryStatement(parent) && cur === parent.tryBlock) {
      if (parent.catchClause !== undefined) scanSubtree(parent.catchClause.block, fnBoundary)
      if (parent.finallyBlock !== undefined) scanSubtree(parent.finallyBlock, fnBoundary)
    } else if (ts.isForStatement(parent) || ts.isForOfStatement(parent) || ts.isForInStatement(parent) || ts.isWhileStatement(parent) || ts.isDoStatement(parent)) {
      scanSubtree(parent.statement, fnBoundary)
    }
    if (parent === fnBoundary) break
    cur = parent
  }
  return out
}

export interface EffectCleanupInfo {
  readonly hasCleanupReturn: boolean
  readonly hasCancelFlagSet: boolean
  readonly hasAbort: boolean
  readonly subReleases: number
  readonly timeoutReleases: number
  readonly intervalReleases: number
}

/** Analyze effect cleanup return expressions, following local variable references and counting releases. */
export const collectCleanupInfo = (ts: TsModule, sf: TsSourceFile, body: TsFnBody): EffectCleanupInfo => {
  const localDefs = new Map<string, TsNode>()
  const subscribeVars = new Set<string>()
  const returnExprs: import("typescript").Expression[] = []
  if (ts.isBlock(body)) {
    const collectDefs = (n: TsNode): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
        localDefs.set(n.name.text, n.initializer)
        if (ts.isCallExpression(n.initializer)) {
          const tail = n.initializer.expression.getText(sf).split(".").pop() ?? ""
          if (tail === "subscribe" || tail === "on") subscribeVars.add(n.name.text)
        }
      }
      if (isFnBoundary(ts, n)) return
      ts.forEachChild(n, collectDefs)
    }
    for (const stmt of body.statements) {
      collectDefs(stmt)
      if (ts.isReturnStatement(stmt) && stmt.expression !== undefined) returnExprs.push(stmt.expression)
    }
  }
  let hasCancelFlagSet = false
  let hasAbort = false
  let subReleases = 0
  let timeoutReleases = 0
  let intervalReleases = 0
  const visitedDefs = new Set<string>()

  const inspectCleanupNode = (n: TsNode): void => {
    if (ts.isIdentifier(n)) {
      const def = localDefs.get(n.text)
      if (def !== undefined && !visitedDefs.has(n.text)) {
        visitedDefs.add(n.text)
        if (subscribeVars.has(n.text)) subReleases += 1
        else inspectCleanupNode(def)
      }
      return
    }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(n.left)) {
      const name = n.left.text
      const rhs = n.right.kind
      if (ABORT_TRUE_RE.test(name) && rhs === ts.SyntaxKind.TrueKeyword) hasCancelFlagSet = true
      if (ALIVE_TRUE_RE.test(name) && rhs === ts.SyntaxKind.FalseKeyword) hasCancelFlagSet = true
    }
    if (ts.isCallExpression(n)) {
      const callee = n.expression.getText(sf)
      const tail = callee.split(".").pop() ?? ""
      if (tail === "abort") hasAbort = true
      else if (tail === "removeEventListener" || tail === "unsubscribe" || tail === "off" || tail === "unsub") subReleases += 1
      else if (tail === "clearTimeout") timeoutReleases += 1
      else if (tail === "clearInterval") intervalReleases += 1
      else if (ts.isIdentifier(n.expression) && subscribeVars.has(n.expression.text)) subReleases += 1
      else if (ts.isIdentifier(n.expression) && localDefs.has(n.expression.text) && !visitedDefs.has(n.expression.text)) {
        visitedDefs.add(n.expression.text)
        inspectCleanupNode(localDefs.get(n.expression.text)!)
      }
      for (const a of n.arguments) inspectCleanupNode(a)
      return
    }
    ts.forEachChild(n, inspectCleanupNode)
  }
  for (const expr of returnExprs) inspectCleanupNode(expr)
  return { hasCleanupReturn: returnExprs.length > 0, hasCancelFlagSet, hasAbort, subReleases, timeoutReleases, intervalReleases }
}
