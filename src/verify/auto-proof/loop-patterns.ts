// Loop-shrink, owner-method, and stride-loop pattern helpers for auto-proof termination and bounds checks.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { colExprKey, evalLoopLowBound, getLC, isIdent, parseIdentPlusOffset, signedNum, type ConstValueMap } from "./mutation-guards"
import type { LoopInvariant } from "./types"

/** True when `body` shrinks `target` via `.pop()`, `.shift()`, `.splice()`, `.clear()`, or `.slice()`/`.substring()` reassignment. */
export const shrinksTarget = (ts: TsModule, body: TsNode, target: string): boolean => {
  let shrinks = false
  const visit = (n: TsNode): void => {
    if (shrinks || (ts.isFunctionLike(n) && n !== body)) return
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && /^(?:pop|shift|splice|clear)$/.test(n.expression.name.text)) {
      if (colExprKey(ts, n.expression.expression) === target) {
        shrinks = true
        return
      }
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && colExprKey(ts, n.left) === target) {
      const rhs = unwrapExpr(ts, n.right)
      if (ts.isCallExpression(rhs) && ts.isPropertyAccessExpression(rhs.expression)) {
        if (colExprKey(ts, rhs.expression.expression) === target && (rhs.expression.name.text === "slice" || rhs.expression.name.text === "substring")) {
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

/** True when `col` is `owner.prop` (e.g. `this.bursts`) and `body` calls a method on `owner` (e.g. `this.retire(0)`). */
export const callsMethodOnOwner = (ts: TsModule, body: TsNode, col: string): boolean => {
  const dot = col.lastIndexOf(".")
  if (dot <= 0) return false
  const owner = col.slice(0, dot)
  let found = false
  const visit = (n: TsNode): void => {
    if (found || (ts.isFunctionLike(n) && n !== body)) return
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && colExprKey(ts, n.expression.expression) === owner) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return found
}

/** Check whether a loop body uses the `arr.splice(i--, 1)` shrink idiom without competing decrements or growth. */
export const isSpliceShrinkOrGrow = (ts: TsModule, body: TsNode, idxVar: string, col: string, consts?: ConstValueMap): "shrink" | "grow" | "none" => {
  let sawSplice = false
  let sawGrow = false
  let otherDec = false
  const isIdxDec = (e: TsExpression): boolean =>
    (ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) &&
    e.operator === ts.SyntaxKind.MinusMinusToken &&
    isIdent(ts, unwrapExpr(ts, e.operand)) &&
    (unwrapExpr(ts, e.operand) as import("typescript").Identifier).text === idxVar
  const visit = (n: TsNode): void => {
    if (otherDec || (ts.isFunctionLike(n) && n !== body)) return
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && colExprKey(ts, n.expression.expression) === col) {
      const m = n.expression.name.text
      if (m === "splice" && n.arguments.length >= 2) {
        const del = signedNum(ts, n.arguments[1]!, consts)
        if (isIdxDec(unwrapExpr(ts, n.arguments[0]!)) && del !== undefined && del >= 1) {
          sawSplice = true
          return
        }
      } else if (m === "push" || m === "unshift") {
        sawGrow = true
      }
    }
    if ((ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) && n.operator === ts.SyntaxKind.MinusMinusToken) {
      const op = unwrapExpr(ts, n.operand)
      if (isIdent(ts, op) && op.text === idxVar) otherDec = true
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken) {
      const lhs = unwrapExpr(ts, n.left)
      const r = signedNum(ts, n.right, consts)
      if (isIdent(ts, lhs) && lhs.text === idxVar && r !== undefined && r > 0) otherDec = true
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  if (!sawSplice || otherDec) return "none"
  return sawGrow ? "grow" : "shrink"
}

/** Collect `file:line:col` keys of `arr[i + k]` accesses inside a stride-3/4 loop where every offset is in `[0, step)`. */
export const collectSafeStrideAccessKeys = (
  ts: TsModule,
  sf: TsSourceFile,
  stmt: import("typescript").ForStatement,
  inv: LoopInvariant,
  filePath: string,
  consts: ConstValueMap
): Set<string> => {
  const empty = new Set<string>()
  if (inv.kind !== "for-up" || inv.upperInclusive || inv.bodyMutated || inv.collectionMutated) return empty
  if (inv.step !== 3 && inv.step !== 4) return empty
  if (inv.indexVar.length === 0 || inv.targetCollection === undefined || inv.lowerBound === undefined) return empty
  if (evalLoopLowBound(ts, inv.lowerBound, consts) !== 0) return empty
  const keys = new Set<string>()
  let unsafe = false
  const visit = (n: TsNode): void => {
    if (unsafe || ts.isFunctionLike(n)) return
    if (ts.isElementAccessExpression(n) && n.argumentExpression !== undefined && colExprKey(ts, n.expression) === inv.targetCollection) {
      const plus = parseIdentPlusOffset(ts, unwrapExpr(ts, n.argumentExpression))
      if (plus !== undefined && plus.name === inv.indexVar) {
        if (plus.offset >= inv.step!) {
          unsafe = true
          return
        }
        const lc = getLC(sf, n)
        keys.add(`${filePath}:${lc.line}:${lc.column}`)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(stmt.statement)
  return unsafe ? empty : keys
}

/** Remove newly emitted `ts/bounds-out-of-range` findings matching safe stride-loop access keys. */
export const dropSafeStrideFindings = (findings: import("../../receipt").ReceiptFinding[], prevLen: number, safeKeys: ReadonlySet<string>): void => {
  if (safeKeys.size === 0) return
  for (let fi = findings.length - 1; fi >= prevLen; fi -= 1) {
    const f = findings[fi]!
    if (f.code === "ts/bounds-out-of-range" && f.column !== undefined && safeKeys.has(`${f.location}:${f.column}`)) {
      findings.splice(fi, 1)
    }
  }
}
