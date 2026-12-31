// lemmascript-exempt(io-adapter): AST guard polarity, post-await control-flow reachability, and local cleanup indirection analysis for P11 React effects.
import type { SetterCallInfo } from "./types"

export type TsModule = typeof import("typescript")
export type TsNode = import("typescript").Node
export type TsSourceFile = import("typescript").SourceFile
export type TsFnBody = import("typescript").Block | import("typescript").Expression

export const getLine = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const isFnBoundary = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)

const ABORT_TRUE_RE = /^(?:cancelled|canceled|aborted|disposed|closed|isClosed|stopped|isStopped)$/
const ALIVE_TRUE_RE = /^(?:mounted|isMounted|active|isActive|alive|isAlive|live|isLive)$/
const SUB_ACQUIRE_TAILS = new Set(["subscribe", "on", "addEventListener", "addListener"])
const SUB_RELEASE_TAILS = new Set([
  "removeEventListener",
  "removeListener",
  "remove",
  "unsubscribe",
  "off",
  "unsub",
  "close",
  "disconnect",
  "dispose",
  "destroy",
  "cancel",
  "removeAllListeners",
])
const TEARDOWN_RECEIVER_TAILS = new Set(["destroy", "dispose", "disconnect", "close", "removeAllListeners"])
const NON_LOOP_CB_TAILS = new Set(["addEventListener", "addListener", "subscribe", "on", "once", "then", "catch", "finally"])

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

const findPrecedingEarlyReturnCond = (ts: TsModule, sf: TsSourceFile, block: import("typescript").Block, stmt: TsNode): string | undefined => {
  const idx = block.statements.findIndex((s) => s === stmt)
  for (let i = 0; i < idx; i += 1) {
    const prev = block.statements[i]!
    if (ts.isIfStatement(prev) && stmtUnconditionallyReturns(ts, prev.thenStatement)) {
      return `!(${prev.expression.getText(sf).trim()})`
    }
  }
  return undefined
}

const isAsyncFnNode = (ts: TsModule, n: TsNode): boolean =>
  isFnBoundary(ts, n) && (n as import("typescript").FunctionLikeDeclaration).modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) === true

const calleeTailOf = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression): string => {
  const txt = call.expression.getText(sf)
  const dot = txt.lastIndexOf(".")
  return dot >= 0 ? txt.slice(dot + 1) : txt
}

const isEventOrPromiseCb = (ts: TsModule, sf: TsSourceFile, fnNode: TsNode): boolean => {
  const p = fnNode.parent
  if (p === undefined || !ts.isCallExpression(p)) return false
  return NON_LOOP_CB_TAILS.has(calleeTailOf(ts, sf, p))
}

const isNonLoopCallbackNode = (ts: TsModule, sf: TsSourceFile, cur: TsNode): boolean => isAsyncFnNode(ts, cur) || (isFnBoundary(ts, cur) && isEventOrPromiseCb(ts, sf, cur))

/** Return true if a setter call inside `useEffect` sits inside an event/subscription/promise/async callback rather than running synchronously on every effect tick. */
export const isInsideNonLoopEffectCallback = (ts: TsModule, sf: TsSourceFile, node: TsNode, boundary: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && cur !== boundary) {
    if (isNonLoopCallbackNode(ts, sf, cur)) return true
    cur = cur.parent
  }
  return false
}

const condFromAncestor = (ts: TsModule, sf: TsSourceFile, cur: TsNode, parent: TsNode): string | undefined => {
  if (ts.isIfStatement(parent)) return parent.expression.getText(sf).trim()
  return ts.isBlock(parent) ? findPrecedingEarlyReturnCond(ts, sf, parent, cur) : undefined
}

/** Extract any enclosing `if (...)` or preceding early-return `if (...) return` guard up to `boundary` (including across timer callbacks). */
export const extractEffectWriteGuard = (ts: TsModule, sf: TsSourceFile, node: TsNode, boundary: TsNode): string | undefined => {
  let cur: TsNode = node
  while (cur !== boundary && cur.parent !== undefined) {
    const cond = condFromAncestor(ts, sf, cur, cur.parent)
    if (cond !== undefined) return cond
    cur = cur.parent
  }
  return undefined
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
  readonly tornDownReceivers: ReadonlySet<string>
  readonly clearedTimeoutVars: ReadonlySet<string>
  readonly clearedIntervalVars: ReadonlySet<string>
}

const receiverTextOf = (ts: TsModule, sf: TsSourceFile, expr: import("typescript").Expression): string | undefined =>
  ts.isPropertyAccessExpression(expr) ? expr.expression.getText(sf).trim().replaceAll("?.", ".") : undefined

/** Analyze effect cleanup return expressions, following local variable references and counting releases. */
export const collectCleanupInfo = (ts: TsModule, sf: TsSourceFile, body: TsFnBody): EffectCleanupInfo => {
  const localDefs = new Map<string, TsNode>()
  const subscribeVars = new Set<string>()
  const returnExprs: import("typescript").Expression[] = []
  const directReturnExprs: import("typescript").Expression[] = []
  if (ts.isBlock(body)) {
    const collectDefs = (n: TsNode): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
        localDefs.set(n.name.text, n.initializer)
        if (ts.isCallExpression(n.initializer)) {
          const tail = calleeTailOf(ts, sf, n.initializer)
          if (SUB_ACQUIRE_TAILS.has(tail)) subscribeVars.add(n.name.text)
        }
      }
      if (ts.isReturnStatement(n) && n.expression !== undefined) {
        returnExprs.push(n.expression)
        directReturnExprs.push(n.expression)
      }
      if (isFnBoundary(ts, n)) return
      ts.forEachChild(n, collectDefs)
    }
    for (const stmt of body.statements) collectDefs(stmt)
  }
  let hasCancelFlagSet = false
  let hasAbort = false
  let subReleases = 0
  let timeoutReleases = 0
  let intervalReleases = 0
  const tornDownReceivers = new Set<string>()
  const clearedTimeoutVars = new Set<string>()
  const clearedIntervalVars = new Set<string>()
  const visitedDefs = new Set<string>()

  for (const expr of directReturnExprs) {
    const unwrapped = ts.isParenthesizedExpression(expr) ? expr.expression : expr
    if (ts.isCallExpression(unwrapped) && SUB_ACQUIRE_TAILS.has(calleeTailOf(ts, sf, unwrapped))) {
      subReleases += 1
    }
  }

  const isForLoopNode = (n: TsNode): boolean => ts.isForOfStatement(n) || ts.isForInStatement(n) || ts.isForStatement(n)
  const isForEachCall = (n: TsNode): boolean => ts.isCallExpression(n) && calleeTailOf(ts, sf, n) === "forEach"
  const isLoopOrForEachNode = (n: TsNode): boolean => isForLoopNode(n) || isForEachCall(n)
  const isInLoopOrForEach = (n: TsNode): boolean => {
    let cur: TsNode | undefined = n.parent
    while (cur !== undefined && cur !== body) {
      if (isLoopOrForEachNode(cur)) return true
      cur = cur.parent
    }
    return false
  }

  const releaseDelta = (n: TsNode): number => (isInLoopOrForEach(n) ? 1000 : 1)

  const inspectCleanupNode = (n: TsNode): void => {
    if (ts.isIdentifier(n)) {
      if (n.text === "clearTimeout" || n.text === "cancelAnimationFrame") {
        timeoutReleases += releaseDelta(n)
        return
      }
      if (n.text === "clearInterval") {
        intervalReleases += releaseDelta(n)
        return
      }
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
      const tail = calleeTailOf(ts, sf, n)
      if (tail === "abort") hasAbort = true
      else if (SUB_RELEASE_TAILS.has(tail)) {
        subReleases += releaseDelta(n)
        if (TEARDOWN_RECEIVER_TAILS.has(tail)) {
          const rcv = receiverTextOf(ts, sf, n.expression)
          if (rcv !== undefined) tornDownReceivers.add(rcv)
        }
      } else if (tail === "clearTimeout" || tail === "cancelAnimationFrame") {
        timeoutReleases += releaseDelta(n)
        if (n.arguments[0] !== undefined && ts.isIdentifier(n.arguments[0])) clearedTimeoutVars.add(n.arguments[0].text)
      } else if (tail === "clearInterval") {
        intervalReleases += releaseDelta(n)
        if (n.arguments[0] !== undefined && ts.isIdentifier(n.arguments[0])) clearedIntervalVars.add(n.arguments[0].text)
      } else if (ts.isIdentifier(n.expression) && subscribeVars.has(n.expression.text)) subReleases += 1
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
  return {
    hasCleanupReturn: returnExprs.length > 0,
    hasCancelFlagSet,
    hasAbort,
    subReleases,
    timeoutReleases,
    intervalReleases,
    tornDownReceivers,
    clearedTimeoutVars,
    clearedIntervalVars,
  }
}
