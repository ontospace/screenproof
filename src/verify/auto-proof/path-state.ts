// Path-sensitive abstract state tracking for auto-proof safety verification.
import { unwrapExpr, type TsExpression, type TsModule } from "../ast-utils"
import { propagateGuardNarrowing, recordMaxNum, recordMinNum, type AffineExpr } from "./affine"
import { applyOrMinLength, pushSmtCond } from "./path-state-merge"
import { extractOptChainElBase, guardElKey, isNonNullishLiteral, parseIdentPlusOffset, parseIdentPlusVar, parseLenMinusOffset, type GroupByInfo } from "./mutation-guards"
import { canonKey, isOptionalChain, symKey, toSmtSym, type SmtSort } from "./smt-encode"
export { applyOrMinLength, extractOptionalProps, extractSmtSort, isCollectionType, mergeBranchInto, nullableType, pushSmtCond, stmtExits } from "./path-state-merge"

export interface PathState {
  readonly consts: Map<string, number | string | boolean | null | undefined>
  readonly constVars: Set<string>
  readonly closureMutated: Set<string>
  readonly nonZero: Set<string>
  readonly maybeZero: Set<string>
  readonly nullMaybe: Set<string>
  readonly undefMaybe: Set<string>
  readonly nonNull: Set<string>
  readonly hasKeys: Set<string>
  readonly nonEmpty: Set<string>
  readonly possiblyEmpty: Set<string>
  readonly arrayLengths: Map<string, number>
  readonly minLengths: Map<string, number>
  readonly elemMinLengths: Map<string, number>
  readonly minNums: Map<string, number>
  readonly maxNums: Map<string, number>
  readonly regexMatches: Set<string>
  readonly regexPatterns: Map<string, string>
  readonly groupByKeys: Map<string, GroupByInfo>
  readonly pendingFalseGuards: Map<string, TsExpression>
  readonly impliedNonNull: Map<string, string[]>
  readonly knownCollections: Set<string>
  readonly optionalProps: Map<string, Set<string>>
  readonly declaredNullable: Map<string, { readonly null: boolean; readonly undef: boolean }>
  readonly aliases: Map<string, string>
  readonly affine: Map<string, AffineExpr>
  readonly loopSteps: Map<string, number>
  readonly smtConds: string[]
  readonly smtVars: Map<string, string>
  readonly smtLengths: Set<string>
  readonly smtTypes: Map<string, SmtSort>
  readonly ltBounds: Map<string, Set<string>>
  readonly leBounds: Map<string, Set<string>>
  readonly unreachable: boolean
}

export const emptyState = (): PathState => ({
  consts: new Map(),
  constVars: new Set(),
  closureMutated: new Set(),
  nonZero: new Set(),
  maybeZero: new Set(),
  nullMaybe: new Set(),
  undefMaybe: new Set(),
  nonNull: new Set(),
  hasKeys: new Set(),
  nonEmpty: new Set(),
  possiblyEmpty: new Set(),
  arrayLengths: new Map(),
  minLengths: new Map(),
  elemMinLengths: new Map(),
  minNums: new Map(),
  maxNums: new Map(),
  regexMatches: new Set(),
  regexPatterns: new Map(),
  groupByKeys: new Map(),
  pendingFalseGuards: new Map(),
  impliedNonNull: new Map(),
  knownCollections: new Set(),
  optionalProps: new Map(),
  declaredNullable: new Map(),
  aliases: new Map(),
  affine: new Map(),
  loopSteps: new Map(),
  smtConds: [],
  smtVars: new Map(),
  smtLengths: new Set(),
  smtTypes: new Map(),
  ltBounds: new Map(),
  leBounds: new Map(),
  unreachable: false,
})

export const cloneState = (s: PathState): PathState => ({
  consts: new Map(s.consts),
  constVars: new Set(s.constVars),
  closureMutated: new Set(s.closureMutated),
  nonZero: new Set(s.nonZero),
  maybeZero: new Set(s.maybeZero),
  nullMaybe: new Set(s.nullMaybe),
  undefMaybe: new Set(s.undefMaybe),
  nonNull: new Set(s.nonNull),
  hasKeys: new Set(s.hasKeys),
  nonEmpty: new Set(s.nonEmpty),
  possiblyEmpty: new Set(s.possiblyEmpty),
  arrayLengths: new Map(s.arrayLengths),
  minLengths: new Map(s.minLengths),
  elemMinLengths: new Map(s.elemMinLengths),
  minNums: new Map(s.minNums),
  maxNums: new Map(s.maxNums),
  regexMatches: new Set(s.regexMatches),
  regexPatterns: new Map(s.regexPatterns),
  groupByKeys: new Map(s.groupByKeys),
  pendingFalseGuards: new Map(s.pendingFalseGuards),
  impliedNonNull: new Map([...s.impliedNonNull].map(([k, v]) => [k, [...v]])),
  knownCollections: new Set(s.knownCollections),
  optionalProps: new Map([...s.optionalProps].map(([k, v]) => [k, new Set(v)])),
  declaredNullable: new Map(s.declaredNullable),
  aliases: new Map(s.aliases),
  affine: new Map(s.affine),
  loopSteps: new Map(s.loopSteps),
  smtConds: [...s.smtConds],
  smtVars: new Map(s.smtVars),
  smtLengths: new Set(s.smtLengths),
  smtTypes: new Map(s.smtTypes),
  ltBounds: new Map([...s.ltBounds].map(([k, v]) => [k, new Set(v)])),
  leBounds: new Map([...s.leBounds].map(([k, v]) => [k, new Set(v)])),
  unreachable: s.unreachable,
})

const addBound = (map: Map<string, Set<string>>, k: string, v: string): void => {
  const s = map.get(k) ?? new Set<string>()
  s.add(v)
  map.set(k, s)
}

export const markNonEmpty = (state: PathState, lk: string): void => {
  if (!lk.endsWith(".length")) return
  const arr = lk.slice(0, -7)
  state.nonEmpty.add(arr)
  state.possiblyEmpty.delete(arr)
  state.nonZero.add(lk)
  state.maybeZero.delete(lk)
}

export const markMaybeEmpty = (state: PathState, lk: string, force: boolean): void => {
  if (!lk.endsWith(".length")) return
  const arr = lk.slice(0, -7)
  if (force || !state.nonEmpty.has(arr)) {
    state.possiblyEmpty.add(arr)
    if (force) {
      state.nonEmpty.delete(arr)
      state.minLengths.delete(arr)
    }
  }
}

export const setMinLength = (state: PathState, lk: string, minLen: number): void => {
  if (!lk.endsWith(".length") || !Number.isFinite(minLen) || minLen <= 0) return
  const arr = lk.slice(0, -7)
  const prev = state.minLengths.get(arr) ?? 0
  if (minLen > prev) state.minLengths.set(arr, minLen)
  const knownLen = state.arrayLengths.get(arr)
  if (knownLen !== undefined && knownLen < minLen) state.arrayLengths.delete(arr)
  state.nonEmpty.add(arr)
  state.possiblyEmpty.delete(arr)
  state.nonZero.add(lk)
  state.maybeZero.delete(lk)
}

const readSignedNum = (ts: TsModule, e: TsExpression): number | undefined => {
  const u = unwrapExpr(ts, e)
  if (ts.isNumericLiteral(u)) return Number(u.text)
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken) {
    const inner = unwrapExpr(ts, u.operand)
    if (ts.isNumericLiteral(inner)) return -Number(inner.text)
  }
  return undefined
}

const flipOp = (ts: TsModule, op: number): number => {
  if (op === ts.SyntaxKind.LessThanToken) return ts.SyntaxKind.GreaterThanToken
  if (op === ts.SyntaxKind.LessThanEqualsToken) return ts.SyntaxKind.GreaterThanEqualsToken
  if (op === ts.SyntaxKind.GreaterThanToken) return ts.SyntaxKind.LessThanToken
  if (op === ts.SyntaxKind.GreaterThanEqualsToken) return ts.SyntaxKind.LessThanEqualsToken
  return op
}

const isNullishOrNumLit = (ts: TsModule, expr: TsExpression): boolean => {
  const u = unwrapExpr(ts, expr)
  return u.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(u) && u.text === "undefined") || readSignedNum(ts, u) !== undefined
}

const applyBinaryGuard = (ts: TsModule, u: import("typescript").BinaryExpression, state: PathState, truthy: boolean): void => {
  const opRaw = u.operatorToken.kind
  if ((truthy && opRaw === ts.SyntaxKind.AmpersandAmpersandToken) || (!truthy && opRaw === ts.SyntaxKind.BarBarToken)) {
    applyGuard(ts, u.left, state, truthy)
    applyGuard(ts, u.right, state, truthy)
    return
  }
  if (!truthy && opRaw === ts.SyntaxKind.AmpersandAmpersandToken) {
    const guardK = symKey(ts, u.left)
    if (guardK !== undefined) state.pendingFalseGuards.set(guardK, u.right)
    return
  }
  if (truthy && opRaw === ts.SyntaxKind.BarBarToken) {
    applyOrMinLength(ts, u, state, setMinLength)
    return
  }
  const reversed = isNullishOrNumLit(ts, u.left) && !isNullishOrNumLit(ts, u.right) && symKey(ts, u.right) !== undefined
  const lhsExpr = reversed ? u.right : u.left
  const rhsExpr = reversed ? u.left : u.right
  const op = reversed ? flipOp(ts, opRaw) : opRaw
  const lk = symKey(ts, lhsExpr)
  const rk = symKey(ts, rhsExpr)
  const rLit = unwrapExpr(ts, rhsExpr)
  const isNull = rLit.kind === ts.SyntaxKind.NullKeyword
  const isUndef = ts.isIdentifier(rLit) && rLit.text === "undefined"
  const rNum = readSignedNum(ts, rLit)
  const isZ = rNum === 0
  if (lk !== undefined) {
    const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    const loose = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    if ((truthy && isNeq) || (!truthy && isEq)) {
      if (isNull) {
        state.nullMaybe.delete(lk)
        if (loose) state.undefMaybe.delete(lk)
        if (loose || !state.undefMaybe.has(lk)) {
          state.nonNull.add(lk)
          propagateGuardNarrowing(state, lk, "nonNull")
        }
      } else if (isUndef) {
        state.undefMaybe.delete(lk)
        if (loose) state.nullMaybe.delete(lk)
        if (loose || !state.nullMaybe.has(lk)) {
          state.nonNull.add(lk)
          propagateGuardNarrowing(state, lk, "nonNull")
        }
      } else if (isZ) {
        state.nonZero.add(lk)
        state.maybeZero.delete(lk)
        markNonEmpty(state, lk)
        setMinLength(state, lk, 1)
        propagateGuardNarrowing(state, lk, "nonZero")
        propagateGuardNarrowing(state, lk, "neqNum", 0)
      } else if (rNum !== undefined) {
        propagateGuardNarrowing(state, lk, "neqNum", rNum)
      }
    } else if ((truthy && isEq) || (!truthy && isNeq)) {
      if (isZ) {
        state.maybeZero.add(lk)
        state.nonZero.delete(lk)
        markMaybeEmpty(state, lk, true)
        recordMinNum(state, lk, 0)
        recordMaxNum(state, lk, 0)
        propagateGuardNarrowing(state, lk, "maybeZero")
        propagateGuardNarrowing(state, lk, "eqNum", 0)
      } else if (isNull) {
        state.nullMaybe.add(lk)
        propagateGuardNarrowing(state, lk, "nullMaybe")
      } else if (isUndef) {
        state.undefMaybe.add(lk)
        propagateGuardNarrowing(state, lk, "undefMaybe")
      } else if (rNum !== undefined) {
        recordMinNum(state, lk, rNum)
        recordMaxNum(state, lk, rNum)
        if (rNum > 0) setMinLength(state, lk, rNum)
        propagateGuardNarrowing(state, lk, "eqNum", rNum)
      }
    } else if ((truthy && op === ts.SyntaxKind.GreaterThanToken) || (!truthy && op === ts.SyntaxKind.LessThanEqualsToken)) {
      if (rNum !== undefined) {
        const minVal = rNum + 1
        recordMinNum(state, lk, minVal)
        if (minVal > 0) {
          state.nonZero.add(lk)
          state.maybeZero.delete(lk)
          markNonEmpty(state, lk)
          setMinLength(state, lk, minVal)
          propagateGuardNarrowing(state, lk, "nonZero")
        } else if (minVal === 0 && !state.nonZero.has(lk)) {
          state.maybeZero.add(lk)
          propagateGuardNarrowing(state, lk, "maybeZeroWeak")
        }
        propagateGuardNarrowing(state, lk, "min", minVal)
      }
    } else if ((truthy && op === ts.SyntaxKind.GreaterThanEqualsToken) || (!truthy && op === ts.SyntaxKind.LessThanToken)) {
      if (rNum !== undefined) {
        recordMinNum(state, lk, rNum)
        if (rNum > 0) {
          state.nonZero.add(lk)
          state.maybeZero.delete(lk)
          markNonEmpty(state, lk)
          setMinLength(state, lk, rNum)
          propagateGuardNarrowing(state, lk, "nonZero")
        } else if (isZ && !state.nonZero.has(lk)) {
          state.maybeZero.add(lk)
          propagateGuardNarrowing(state, lk, "maybeZeroWeak")
        }
        propagateGuardNarrowing(state, lk, "min", rNum)
      }
    } else if ((truthy && op === ts.SyntaxKind.LessThanToken) || (!truthy && op === ts.SyntaxKind.GreaterThanEqualsToken)) {
      if (rNum !== undefined) {
        const maxVal = rNum - 1
        recordMaxNum(state, lk, maxVal)
        if (maxVal < 0) {
          state.nonZero.add(lk)
          state.maybeZero.delete(lk)
          propagateGuardNarrowing(state, lk, "nonZero")
        } else if (maxVal === 0 && !state.nonZero.has(lk)) {
          state.maybeZero.add(lk)
          propagateGuardNarrowing(state, lk, "maybeZeroWeak")
        }
        propagateGuardNarrowing(state, lk, "max", maxVal)
      }
    } else if ((truthy && op === ts.SyntaxKind.LessThanEqualsToken) || (!truthy && op === ts.SyntaxKind.GreaterThanToken)) {
      if (rNum !== undefined) {
        recordMaxNum(state, lk, rNum)
        if (rNum < 0) {
          state.nonZero.add(lk)
          state.maybeZero.delete(lk)
          propagateGuardNarrowing(state, lk, "nonZero")
        } else if (isZ) {
          if (!state.nonZero.has(lk)) {
            state.maybeZero.add(lk)
            propagateGuardNarrowing(state, lk, "maybeZeroWeak")
          }
          markMaybeEmpty(state, lk, true)
        }
        propagateGuardNarrowing(state, lk, "max", rNum)
      }
    }
    if (truthy && rk !== undefined && op === ts.SyntaxKind.LessThanToken) addBound(state.ltBounds, lk, rk)
    if (truthy && rk !== undefined && op === ts.SyntaxKind.LessThanEqualsToken) addBound(state.leBounds, lk, rk)
  }
  const effLt = (truthy && op === ts.SyntaxKind.LessThanToken) || (!truthy && op === ts.SyntaxKind.GreaterThanEqualsToken)
  const effLe = (truthy && op === ts.SyntaxKind.LessThanEqualsToken) || (!truthy && op === ts.SyntaxKind.GreaterThanToken)
  const effGt = (truthy && op === ts.SyntaxKind.GreaterThanToken) || (!truthy && op === ts.SyntaxKind.LessThanEqualsToken)
  const effGe = (truthy && op === ts.SyntaxKind.GreaterThanEqualsToken) || (!truthy && op === ts.SyntaxKind.LessThanToken)
  const lhsPlus = parseIdentPlusOffset(ts, lhsExpr)
  const rhsPlus = parseIdentPlusOffset(ts, rhsExpr)
  const lhsMinus = parseLenMinusOffset(ts, lhsExpr)
  const rhsMinus = parseLenMinusOffset(ts, rhsExpr)
  if (lk !== undefined && !truthy && op === ts.SyntaxKind.GreaterThanEqualsToken && rk !== undefined) addBound(state.ltBounds, lk, rk)
  if (lk !== undefined && !truthy && op === ts.SyntaxKind.GreaterThanToken && rk !== undefined) addBound(state.leBounds, lk, rk)
  if (lk !== undefined && effLe && rhsMinus !== undefined && rhsMinus.offset >= 1) addBound(state.ltBounds, lk, `${rhsMinus.base}.length`)
  const addPlusBounds = (name: string, maxOffset: number, upper: string): void => {
    for (let d = 1; d <= maxOffset; d += 1) addBound(state.ltBounds, `${name}+${d}`, upper)
  }
  if (lhsPlus !== undefined && effLt && rk !== undefined) addPlusBounds(lhsPlus.name, lhsPlus.offset, rk)
  if (lhsPlus !== undefined && effLe && rhsMinus !== undefined && rhsMinus.offset >= 1) {
    addPlusBounds(lhsPlus.name, lhsPlus.offset, `${rhsMinus.base}.length`)
  }
  if (rhsPlus !== undefined && effGt && lk !== undefined) addPlusBounds(rhsPlus.name, rhsPlus.offset, lk)
  if (rhsPlus !== undefined && effGe && lhsMinus !== undefined && lhsMinus.offset >= 1) {
    addPlusBounds(rhsPlus.name, rhsPlus.offset, `${lhsMinus.base}.length`)
  }
  const lhsPlusV = parseIdentPlusVar(ts, lhsExpr)
  if (lhsPlusV !== undefined && effLt && rk !== undefined) {
    const minAdd = state.minNums.get(lhsPlusV.addVar) ?? 0
    if (minAdd >= 1) addPlusBounds(lhsPlusV.name, minAdd, rk)
  }
  const uL = unwrapExpr(ts, lhsExpr)
  const uR = unwrapExpr(ts, rhsExpr)
  const isEqOp = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
  const isNeqOp = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
  const isLooseOp = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
  if (truthy && isEqOp && isOptionalChain(ts, uL) && !isNull && !isUndef) {
    const base = ts.isPropertyAccessExpression(uL) ? symKey(ts, uL.expression) : undefined
    if (base !== undefined) {
      state.nonNull.add(base)
      for (const dep of state.impliedNonNull.get(base) ?? []) {
        state.nonNull.add(dep)
        state.nullMaybe.delete(dep)
        state.undefMaybe.delete(dep)
      }
    }
  }
  if (truthy && ((isEqOp && (isNonNullishLiteral(ts, uR) || isNonNullishLiteral(ts, uL))) || (isNeqOp && (isUndef || (isLooseOp && isNull))))) {
    const elBase = extractOptChainElBase(ts, isOptionalChain(ts, uL) ? uL : isOptionalChain(ts, uR) ? uR : uL)
    if (elBase !== undefined) {
      state.nonNull.add(elBase.elKey)
      setMinLength(state, `${elBase.arr}.length`, elBase.index + 1)
    }
  }
  pushSmtCond(ts, state, u, truthy)
}

export const applyGuard = (ts: TsModule, cond: TsExpression, state: PathState, truthy: boolean): void => {
  const u = unwrapExpr(ts, cond)
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
    applyGuard(ts, u.operand, state, !truthy)
    return
  }
  if (ts.isBinaryExpression(u)) {
    if (truthy && u.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      applyGuard(ts, u.left, state, true)
      return
    }
    applyBinaryGuard(ts, u, state, truthy)
    return
  }
  if (truthy && isOptionalChain(ts, u)) {
    const elBase = extractOptChainElBase(ts, u)
    if (elBase !== undefined) {
      state.nonNull.add(elBase.elKey)
      setMinLength(state, `${elBase.arr}.length`, elBase.index + 1)
    }
  }
  const elK = guardElKey(ts, u)
  if (elK !== undefined && truthy) {
    state.nonNull.add(elK)
    return
  }
  if (ts.isElementAccessExpression(u) && u.argumentExpression !== undefined && truthy) {
    const tK = symKey(ts, u.expression)
    const plus = parseIdentPlusOffset(ts, u.argumentExpression)
    if (tK !== undefined && plus !== undefined) addBound(state.ltBounds, `${plus.name}+${plus.offset}`, `${tK}.length`)
    return
  }
  const k = symKey(ts, u)
  if (k !== undefined) {
    if (truthy) {
      state.nonNull.add(k)
      state.nullMaybe.delete(k)
      state.undefMaybe.delete(k)
      state.nonZero.add(k)
      state.maybeZero.delete(k)
      propagateGuardNarrowing(state, k, "nonNull")
      propagateGuardNarrowing(state, k, "nonZero")
      const pg = state.pendingFalseGuards.get(k)
      if (pg !== undefined) applyGuard(ts, pg, state, false)
      for (const dep of state.impliedNonNull.get(k) ?? []) {
        state.nonNull.add(dep)
        state.nullMaybe.delete(dep)
        state.undefMaybe.delete(dep)
      }
      if (k.endsWith(".length")) {
        const base = k.slice(0, -7)
        state.nonNull.add(base)
        state.nullMaybe.delete(base)
        state.undefMaybe.delete(base)
        markNonEmpty(state, k)
        setMinLength(state, k, 1)
      }
      const smt = toSmtSym(k)
      if (state.smtTypes.get(smt) === "Bool") pushSmtCond(ts, state, u, true)
    } else {
      if (k.endsWith(".length")) {
        state.maybeZero.add(k)
        state.nonZero.delete(k)
        markMaybeEmpty(state, k, true)
        propagateGuardNarrowing(state, k, "maybeZero")
      }
      const smt = toSmtSym(k)
      if (state.smtTypes.get(smt) === "Bool") pushSmtCond(ts, state, u, false)
    }
    return
  }
  if (truthy && ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression)) {
    const mapName = symKey(ts, u.expression.expression)
    const m = u.expression.name.text
    if (mapName !== undefined && m === "has" && u.arguments.length === 1) state.hasKeys.add(`${mapName}::${canonKey(u.arguments[0]!)}`)
    else if (mapName !== undefined && m === "some") setMinLength(state, `${mapName}.length`, 1)
  }
}

export const addFactStr = (ts: TsModule, state: PathState, raw: string): void => {
  const st = ts.createSourceFile("__f.ts", `if (${raw}) {}`, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS).statements[0]
  if (st !== undefined && ts.isIfStatement(st)) applyGuard(ts, st.expression, state, true)
}
