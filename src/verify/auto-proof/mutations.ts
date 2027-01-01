// Helpers for array/map mutation effects, aliasing, and length-setting expressions.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode } from "../ast-utils"
import { clearKeyAndDependents, resolveAliasGroup } from "./affine"
import type { PathState } from "./path-state"
import { canonKey, evalConstExpr, symKey, toSmtSym } from "./smt-encode"
import type { FunctionSummary } from "./types"

/** Collect identifiers reassigned or incremented inside any nested function under `root`. */
export const collectClosureMutatedVars = (ts: TsModule, root: TsNode): Set<string> => {
  const out = new Set<string>()
  const visit = (n: TsNode, inNested: boolean): void => {
    const nested = inNested || (n !== root && ts.isFunctionLike(n))
    if (nested) {
      if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) {
        const op = unwrapExpr(ts, n.operand)
        if (ts.isIdentifier(op)) out.add(op.text)
      } else if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
        const lhs = unwrapExpr(ts, n.left)
        if (ts.isIdentifier(lhs)) out.add(lhs.text)
      }
    }
    ts.forEachChild(n, (c) => visit(c, nested))
  }
  visit(root, false)
  return out
}

/** True when `root` executes a call, constructor, or await outside nested function bodies. */
export const hasCallLike = (ts: TsModule, root: TsNode): boolean => {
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

/** Clear cached abstract facts for all closure-mutated variables on `state`. */
export const invalidateClosureMutated = (state: PathState): void => {
  if (state.closureMutated.size === 0) return
  const syms = new Set<string>()
  for (const name of state.closureMutated) {
    state.consts.delete(name)
    state.nonZero.delete(name)
    state.maybeZero.delete(name)
    state.nonNull.delete(name)
    state.aliases.delete(name)
    syms.add(toSmtSym(name))
  }
  if (state.smtConds.length > 0) {
    const kept = state.smtConds.filter((cond) => !cond.split(/[^A-Za-z0-9_]+/).some((tok) => syms.has(tok)))
    if (kept.length !== state.smtConds.length) {
      state.smtConds.length = 0
      state.smtConds.push(...kept)
    }
  }
}

/** Remove exact and offset bounds (e.g. `i`, `i+1`) keyed on `name`. */
export const clearBoundsFor = (map: Map<string, Set<string>>, name: string): void => {
  map.delete(name)
  const prefix = `${name}+`
  for (const k of [...map.keys()]) {
    if (k.startsWith(prefix)) map.delete(k)
  }
}

/** Clear cached variable facts and collection lengths for mutations occurring inside a loop body. */
export const invalidateLoopMutations = (ts: TsModule, root: TsNode, target: PathState, extra?: TsNode): void => {
  const clearVar = (name: string): void => {
    clearKeyAndDependents(target, name, true)
  }
  const visit = (n: TsNode): void => {
    if (ts.isFunctionLike(n)) return
    if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) {
      const op = unwrapExpr(ts, n.operand)
      const k = symKey(ts, op)
      if (k !== undefined) clearVar(k)
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const lhs = unwrapExpr(ts, n.left)
      if (ts.isPropertyAccessExpression(lhs) && lhs.name.text === "length") {
        const recv = symKey(ts, lhs.expression)
        if (recv !== undefined) {
          target.arrayLengths.delete(recv)
          target.minLengths.delete(recv)
          target.nonEmpty.delete(recv)
          target.possiblyEmpty.add(recv)
        }
      } else {
        const k = symKey(ts, lhs)
        if (k !== undefined) clearVar(k)
      }
    } else if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const recv = symKey(ts, n.expression.expression)
      const m = n.expression.name.text
      if (recv !== undefined && /^(?:push|unshift|pop|shift|splice|clear|delete|set)$/.test(m)) {
        target.arrayLengths.delete(recv)
        target.consts.delete(recv)
        if (m === "push" || m === "unshift") target.possiblyEmpty.delete(recv)
        if (m === "pop" || m === "shift" || m === "splice" || m === "clear") {
          target.minLengths.delete(recv)
          target.nonEmpty.delete(recv)
          target.possiblyEmpty.add(recv)
        }
        if (m === "delete" || m === "clear") {
          const prefix = `${recv}::`
          for (const k of [...target.hasKeys]) if (k.startsWith(prefix)) target.hasKeys.delete(k)
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  if (extra !== undefined) visit(extra)
}

const isDistinctLiteralKey = (ts: TsModule, expr: TsExpression, existingKey: string): boolean => {
  const u = unwrapExpr(ts, expr)
  if (!ts.isStringLiteral(u) && !ts.isNumericLiteral(u) && u.kind !== ts.SyntaxKind.TrueKeyword && u.kind !== ts.SyntaxKind.FalseKeyword) {
    return false
  }
  const cand = canonKey(u)
  const isOtherLit = /^(?:"[^"]*"|'[^']*'|`[^`]*`|\d+(?:\.\d+)?|true|false)$/.test(existingKey)
  return isOtherLit && existingKey !== cand
}

const shrinkCollection = (state: PathState, recv: string): void => {
  for (const name of resolveAliasGroup(state, recv)) {
    const known = state.arrayLengths.get(name)
    if (known !== undefined) {
      const next = Math.max(0, known - 1)
      state.arrayLengths.set(name, next)
      if (next === 0) {
        state.nonEmpty.delete(name)
        state.minLengths.delete(name)
        state.possiblyEmpty.add(name)
      }
    } else {
      const min = state.minLengths.get(name)
      if (min !== undefined && min > 1) {
        state.minLengths.set(name, min - 1)
      } else {
        state.minLengths.delete(name)
        state.nonEmpty.delete(name)
        state.possiblyEmpty.add(name)
      }
    }
  }
}

const invalidateCollectionLength = (state: PathState, recv: string, exactLen?: number): void => {
  for (const name of resolveAliasGroup(state, recv)) {
    for (const [a, t] of [...state.aliases]) if (t === `${name}.length`) state.aliases.delete(a)
    state.arrayLengths.delete(name)
    state.minLengths.delete(name)
    if (exactLen !== undefined) {
      state.arrayLengths.set(name, exactLen)
      if (exactLen === 0) {
        state.nonEmpty.delete(name)
        state.possiblyEmpty.add(name)
      } else {
        state.nonEmpty.add(name)
        state.possiblyEmpty.delete(name)
        state.minLengths.set(name, exactLen)
      }
    } else {
      state.nonEmpty.delete(name)
      state.possiblyEmpty.add(name)
    }
  }
}

/** Apply side effects of mutating calls (`delete`, `clear`, `set`, `pop`, `shift`, `splice`, `push`, `.length = n`) to `state`. */
export const applyExprMutations = (ts: TsModule, node: TsNode, state: PathState, summaries: ReadonlyMap<string, FunctionSummary>): void => {
  const visit = (n: TsNode): void => {
    if (ts.isFunctionLike(n)) return
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
      const recv = symKey(ts, n.expression.expression)
      const m = n.expression.name.text
      if (recv !== undefined) {
        if (m === "set" && n.arguments.length >= 2) {
          state.hasKeys.add(`${recv}::${canonKey(n.arguments[0]!)}`)
        } else if (m === "delete" && n.arguments.length >= 1) {
          const prefix = `${recv}::`
          for (const k of [...state.hasKeys]) {
            if (!k.startsWith(prefix)) continue
            const existingKey = k.slice(prefix.length)
            if (!isDistinctLiteralKey(ts, n.arguments[0]!, existingKey)) {
              state.hasKeys.delete(k)
            }
          }
          state.groupByKeys.delete(recv)
        } else if (m === "clear") {
          const prefix = `${recv}::`
          for (const k of [...state.hasKeys]) if (k.startsWith(prefix)) state.hasKeys.delete(k)
          state.groupByKeys.delete(recv)
          invalidateCollectionLength(state, recv, 0)
        } else if (m === "pop" || m === "shift") {
          shrinkCollection(state, recv)
        } else if (m === "splice") {
          const delCount = n.arguments.length >= 2 ? evalConstExpr(ts, n.arguments[1]!, state.consts, summaries) : undefined
          if (delCount !== 0) invalidateCollectionLength(state, recv)
        } else if (m === "push" || m === "unshift") {
          for (const [mapName, info] of [...state.groupByKeys]) {
            if (info.source === recv) state.groupByKeys.delete(mapName)
          }
          for (const name of resolveAliasGroup(state, recv)) {
            const known = state.arrayLengths.get(name)
            if (known !== undefined && !n.arguments.some((a) => ts.isSpreadElement(a))) {
              state.arrayLengths.set(name, known + n.arguments.length)
            } else {
              state.arrayLengths.delete(name)
            }
            if (n.arguments.length > 0) {
              state.nonEmpty.add(name)
              state.possiblyEmpty.delete(name)
              const prevMin = state.minLengths.get(name) ?? 0
              state.minLengths.set(name, Math.max(prevMin, 1))
            }
          }
        }
      }
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(unwrapExpr(ts, n.left))) {
      const lhs = unwrapExpr(ts, n.left) as import("typescript").PropertyAccessExpression
      if (lhs.name.text === "length") {
        const recv = symKey(ts, lhs.expression)
        if (recv !== undefined) {
          const newLen = evalConstExpr(ts, n.right, state.consts, summaries)
          if (typeof newLen === "number" && Number.isInteger(newLen) && newLen >= 0) {
            invalidateCollectionLength(state, recv, newLen)
          } else {
            invalidateCollectionLength(state, recv)
          }
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
}

/** Propagate mutations across top-level module expressions (e.g. `ARR.pop()`). */
export const TYPED_ARRAY_NAMES = new Set([
  "Array",
  "Uint8Array",
  "Int8Array",
  "Uint8ClampedArray",
  "Int16Array",
  "Uint16Array",
  "Int32Array",
  "Uint32Array",
  "Float32Array",
  "Float64Array",
  "BigInt64Array",
  "BigUint64Array",
])

export const MAX_ARRAY_LENGTH = 0xffff_ffff

/** True when `expr` is proved to never be `null` or `undefined` on the current path. */
export const isProvedNonNullExpr = (ts: TsModule, expr: TsExpression, state: PathState, summaries: ReadonlyMap<string, FunctionSummary>): boolean => {
  const u = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(u) || ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return true
  if (u.kind === ts.SyntaxKind.TrueKeyword || u.kind === ts.SyntaxKind.FalseKeyword) return true
  if (ts.isObjectLiteralExpression(u) || ts.isArrayLiteralExpression(u) || ts.isNewExpression(u)) return true
  if (ts.isTemplateExpression(u) || ts.isArrowFunction(u) || ts.isFunctionExpression(u)) return true
  if (ts.isCallExpression(u) && ts.isIdentifier(u.expression)) {
    return summaries.get(u.expression.text)?.returnsNonNull === true
  }
  if (ts.isPropertyAccessExpression(u) && u.name.text === "length") {
    const inner = unwrapExpr(ts, u.expression)
    if (ts.isConditionalExpression(inner)) {
      const branchMaybeZero = (b: TsExpression): boolean => {
        const bu = unwrapExpr(ts, b)
        if (ts.isArrayLiteralExpression(bu)) return bu.elements.every((el) => ts.isSpreadElement(el))
        if (ts.isStringLiteral(bu) || ts.isNoSubstitutionTemplateLiteral(bu)) return bu.text.length === 0
        const bk = symKey(ts, bu)
        if (bk === undefined) return true
        return !(state.nonEmpty.has(bk) || (state.minLengths.get(bk) ?? 0) > 0 || (state.arrayLengths.get(bk) ?? 0) > 0)
      }
      return branchMaybeZero(inner.whenTrue) || branchMaybeZero(inner.whenFalse)
    }
  }
  const k = symKey(ts, u)
  if (k !== undefined) {
    if (state.nullMaybe.has(k) || state.undefMaybe.has(k)) return false
    return state.nonNull.has(k)
  }
  return false
}

/** True when a divisor expression could evaluate to `0` on the current path. */
export const exprMaybeZero = (ts: TsModule, expr: TsExpression, state: PathState, summaries: ReadonlyMap<string, FunctionSummary>): boolean => {
  const u = unwrapExpr(ts, expr)
  const c = evalConstExpr(ts, u, state.consts, summaries)
  if (typeof c === "number") return c === 0
  if (ts.isConditionalExpression(u)) {
    return exprMaybeZero(ts, u.whenTrue, state, summaries) || exprMaybeZero(ts, u.whenFalse, state, summaries)
  }
  if (ts.isBinaryExpression(u) && (u.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || u.operatorToken.kind === ts.SyntaxKind.BarBarToken)) {
    return exprMaybeZero(ts, u.right, state, summaries)
  }
  if (ts.isPropertyAccessExpression(u) && u.name.text === "length") {
    const inner = unwrapExpr(ts, u.expression)
    if (ts.isConditionalExpression(inner)) {
      const branchMaybeZero = (b: TsExpression): boolean => {
        const bu = unwrapExpr(ts, b)
        if (ts.isArrayLiteralExpression(bu)) return bu.elements.every((el) => ts.isSpreadElement(el))
        if (ts.isStringLiteral(bu) || ts.isNoSubstitutionTemplateLiteral(bu)) return bu.text.length === 0
        const bk = symKey(ts, bu)
        if (bk === undefined) return true
        return !(state.nonEmpty.has(bk) || (state.minLengths.get(bk) ?? 0) > 0 || (state.arrayLengths.get(bk) ?? 0) > 0)
      }
      return branchMaybeZero(inner.whenTrue) || branchMaybeZero(inner.whenFalse)
    }
  }
  const k = symKey(ts, u)
  if (k !== undefined) {
    if (state.nonZero.has(k)) return false
    if (state.maybeZero.has(k)) return true
    if (k.endsWith(".length")) {
      const base = k.slice(0, -7)
      if (state.nonEmpty.has(base) || (state.minLengths.get(base) ?? 0) > 0 || (state.arrayLengths.get(base) ?? 0) > 0) {
        return false
      }
      return true
    }
  }
  return false
}

export {
  countMandatoryRegexGroups,
  extractRequiresPreconditions,
  extractTupleMinLen,
  guardElKey,
  isDeclGuardedByNext,
  isElementAccessTruthinessGuard,
  isOptOrNullishIndexed,
  parseIdentPlusOffset,
  parseIdentPlusVar,
  parseLenMinusOffset,
} from "./mutation-guards"
