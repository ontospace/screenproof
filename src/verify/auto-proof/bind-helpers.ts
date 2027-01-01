// Helpers for collection/regex/conditional initializer tracking in auto-proof safety-checks.
import { unwrapExpr, type TsExpression, type TsModule, type TsSourceFile } from "../ast-utils"
import { clearKeyAndDependents, copyBindingFacts, pushAffineSmtEq, resolveRoot, syncAffineZeroFacts } from "./affine"
import { countMandatoryRegexGroups, extractTupleMinLen, type GroupByInfo } from "./mutation-guards"
import type { PathState } from "./path-state"
import { evalConstExpr, symKey } from "./smt-encode"
import type { FunctionSummary } from "./types"

const evalWithLengths = (ts: TsModule, expr: TsExpression, state: PathState, summaries: ReadonlyMap<string, FunctionSummary>): number | undefined => {
  const c = evalConstExpr(ts, expr, state.consts, summaries)
  if (typeof c === "number") return c
  const u = unwrapExpr(ts, expr)
  if (ts.isPropertyAccessExpression(u) && u.name.text === "length") {
    const base = symKey(ts, u.expression)
    if (base !== undefined) return state.arrayLengths.get(base)
  }
  if (ts.isBinaryExpression(u)) {
    const l = evalWithLengths(ts, u.left, state, summaries)
    const r = evalWithLengths(ts, u.right, state, summaries)
    if (l !== undefined && r !== undefined) {
      if (u.operatorToken.kind === ts.SyntaxKind.AsteriskToken) return l * r
      if (u.operatorToken.kind === ts.SyntaxKind.PlusToken) return l + r
      if (u.operatorToken.kind === ts.SyntaxKind.MinusToken) return l - r
    }
  }
  return undefined
}
const ARRAY_ITER_METHODS = new Set(["forEach", "map", "flatMap", "filter", "some", "every", "find", "findLast", "reduce"])

const extractRegexPattern = (ts: TsModule, rx: TsExpression, state: PathState): { readonly pat: string; readonly hasGlobal: boolean } | undefined => {
  const u = unwrapExpr(ts, rx)
  if (ts.isRegularExpressionLiteral(u)) {
    const lastSlash = u.text.lastIndexOf("/")
    return { pat: u.text.slice(1, lastSlash), hasGlobal: u.text.slice(lastSlash + 1).includes("g") }
  }
  if (ts.isNewExpression(u) && ts.isIdentifier(u.expression) && u.expression.text === "RegExp" && u.arguments?.[0] !== undefined) {
    const a0 = unwrapExpr(ts, u.arguments[0])
    if (ts.isStringLiteral(a0) || ts.isNoSubstitutionTemplateLiteral(a0)) {
      const flags = u.arguments[1] !== undefined ? unwrapExpr(ts, u.arguments[1]) : undefined
      const hasGlobal = flags !== undefined && ts.isStringLiteral(flags) && flags.text.includes("g")
      return { pat: a0.text, hasGlobal }
    }
  }
  if (ts.isIdentifier(u)) {
    const p = state.regexPatterns.get(u.text)
    if (p !== undefined) return { pat: p, hasGlobal: false }
  }
  return undefined
}

const inferIterElemMinLen = (ts: TsModule, expr: TsExpression, state: PathState, depth = 0): number | undefined => {
  if (depth > 6) return undefined
  const u = unwrapFreeze(ts, expr)
  if (ts.isArrayLiteralExpression(u) && u.elements.length === 1 && ts.isSpreadElement(u.elements[0]!)) {
    return inferIterElemMinLen(ts, u.elements[0]!.expression, state, depth + 1)
  }
  if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression)) {
    const m = u.expression.name.text
    if (m === "matchAll" && u.arguments[0] !== undefined) {
      const rxInfo = extractRegexPattern(ts, u.arguments[0], state)
      const mg = rxInfo !== undefined ? countMandatoryRegexGroups(rxInfo.pat) : 0
      return mg > 0 ? 1 + mg : undefined
    }
    if (m === "from" && ts.isIdentifier(u.expression.expression) && u.expression.expression.text === "Array" && u.arguments[0] !== undefined) {
      return inferIterElemMinLen(ts, u.arguments[0], state, depth + 1)
    }
    if (m === "filter" || m === "slice") return inferIterElemMinLen(ts, u.expression.expression, state, depth + 1)
  }
  const srcK = symKey(ts, u)
  const em = srcK !== undefined ? state.elemMinLengths.get(srcK) : undefined
  return em !== undefined && em > 0 ? em : undefined
}

const inferArrayLenRange = (
  ts: TsModule,
  expr: TsExpression,
  state: PathState,
  depth = 0
): { readonly min: number; readonly exact?: number; readonly isCollection: boolean } | undefined => {
  if (depth > 8) return undefined
  const u = unwrapFreeze(ts, expr)
  if (ts.isArrayLiteralExpression(u)) {
    const nonSpread = u.elements.filter((el) => !ts.isSpreadElement(el)).length
    return nonSpread === u.elements.length ? { min: nonSpread, exact: nonSpread, isCollection: true } : { min: nonSpread, isCollection: true }
  }
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) {
    return { min: u.text.length, exact: u.text.length, isCollection: true }
  }
  if (ts.isConditionalExpression(u)) {
    const t = inferArrayLenRange(ts, u.whenTrue, state, depth + 1)
    const f = inferArrayLenRange(ts, u.whenFalse, state, depth + 1)
    if (t === undefined || f === undefined) return undefined
    const min = Math.min(t.min, f.min)
    const exact = t.exact !== undefined && f.exact !== undefined && t.exact === f.exact ? t.exact : undefined
    return { min, ...(exact !== undefined ? { exact } : {}), isCollection: t.isCollection && f.isCollection }
  }
  const k = symKey(ts, u)
  if (k !== undefined) {
    const isCol = state.knownCollections.has(k) || state.arrayLengths.has(k) || state.minLengths.has(k)
    const exact = state.arrayLengths.get(k)
    if (exact !== undefined) return { min: exact, exact, isCollection: isCol }
    const min = state.minLengths.get(k) ?? (state.nonEmpty.has(k) ? 1 : undefined)
    if (min !== undefined) return { min, isCollection: isCol }
  }
  return undefined
}

const parseGroupByInfo = (ts: TsModule, u: import("typescript").CallExpression): GroupByInfo | undefined => {
  if (u.arguments.length < 2) return undefined
  const source = symKey(ts, u.arguments[0]!)
  if (source === undefined) return undefined
  const cb = unwrapExpr(ts, u.arguments[1]!)
  if (ts.isIdentifier(cb)) return { source, keyFn: cb.text }
  if (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) {
    const p0 = cb.parameters[0]?.name
    if (p0 === undefined || !ts.isIdentifier(p0)) return undefined
    const bodyExpr = ts.isBlock(cb.body)
      ? cb.body.statements.length === 1 && ts.isReturnStatement(cb.body.statements[0]!)
        ? cb.body.statements[0]!.expression
        : undefined
      : cb.body
    if (bodyExpr === undefined) return undefined
    const bodyU = unwrapExpr(ts, bodyExpr)
    if (ts.isIdentifier(bodyU) && bodyU.text === p0.text) return { source, isIdentity: true }
    if (ts.isPropertyAccessExpression(bodyU)) {
      const target = unwrapExpr(ts, bodyU.expression)
      if (ts.isIdentifier(target) && target.text === p0.text) return { source, keyProp: bodyU.name.text }
    }
  }
  return undefined
}

const addGroupByKeysForItem = (srcKey: string | undefined, itemParam: string, outerState: PathState, targetState: PathState): void => {
  if (srcKey === undefined) return
  for (const [mapName, info] of outerState.groupByKeys) {
    if (info.source !== srcKey) continue
    if (info.keyProp !== undefined) targetState.hasKeys.add(`${mapName}::${itemParam}.${info.keyProp}`)
    else if (info.isIdentity === true) targetState.hasKeys.add(`${mapName}::${itemParam}`)
    else if (info.keyFn !== undefined) targetState.hasKeys.add(`${mapName}::${info.keyFn}(${itemParam})`)
  }
}

/** Unwrap `Object.freeze(expr)` to expose the underlying literal expression. */
export const unwrapFreeze = (ts: TsModule, init: TsExpression): TsExpression => {
  const raw = unwrapExpr(ts, init)
  if (ts.isCallExpression(raw) && ts.isPropertyAccessExpression(raw.expression) && raw.expression.name.text === "freeze" && raw.arguments[0] !== undefined) {
    return unwrapExpr(ts, raw.arguments[0])
  }
  return raw
}

/** Record implied non-null guard dependencies for `const x = a && b ? ... : undefined`. */
export const recordImpliedNonNull = (ts: TsModule, name: string, u: TsExpression, state: PathState): void => {
  if (!ts.isConditionalExpression(u)) return
  const wf = unwrapExpr(ts, u.whenFalse)
  if (!ts.isIdentifier(wf) || wf.text !== "undefined") return
  const deps: string[] = []
  const collect = (e: TsExpression): void => {
    const x = unwrapExpr(ts, e)
    if (ts.isIdentifier(x)) deps.push(x.text)
    else if (ts.isBinaryExpression(x) && x.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
      collect(x.left)
      collect(x.right)
    }
  }
  collect(u.condition)
  if (deps.length > 0) state.impliedNonNull.set(name, deps)
}

/** Record length, non-emptiness, element-length, and regex-capture facts from a variable initializer. */
export const applyCollectionInitFacts = (
  ts: TsModule,
  sf: TsSourceFile,
  name: string,
  u: TsExpression,
  state: PathState,
  summaries: ReadonlyMap<string, FunctionSummary>
): void => {
  if (ts.isRegularExpressionLiteral(u)) {
    state.regexPatterns.set(name, u.text.slice(1, u.text.lastIndexOf("/")))
    return
  }
  if (ts.isNewExpression(u) && ts.isIdentifier(u.expression) && u.expression.text === "RegExp" && u.arguments?.[0] !== undefined) {
    const a0 = unwrapExpr(ts, u.arguments[0])
    if (ts.isStringLiteral(a0) || ts.isNoSubstitutionTemplateLiteral(a0)) state.regexPatterns.set(name, a0.text)
    return
  }
  if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && /^(?:exec|match)$/.test(u.expression.name.text)) {
    state.regexMatches.add(name)
    state.nullMaybe.add(name)
    state.nonNull.delete(name)
    const isMatch = u.expression.name.text === "match"
    const rxNode = isMatch && u.arguments[0] ? unwrapExpr(ts, u.arguments[0]) : unwrapExpr(ts, u.expression.expression)
    const rxInfo = extractRegexPattern(ts, rxNode, state)
    if (rxInfo !== undefined && (!isMatch || !rxInfo.hasGlobal)) {
      const mg = countMandatoryRegexGroups(rxInfo.pat)
      if (mg > 0) state.minLengths.set(name, 1 + mg)
    }
    return
  }
  if (
    ts.isCallExpression(u) &&
    ts.isPropertyAccessExpression(u.expression) &&
    u.expression.name.text === "groupBy" &&
    ts.isIdentifier(u.expression.expression) &&
    u.expression.expression.text === "Map"
  ) {
    const info = parseGroupByInfo(ts, u)
    if (info !== undefined) state.groupByKeys.set(name, info)
    return
  }
  if (ts.isConditionalExpression(u)) {
    const range = inferArrayLenRange(ts, u, state)
    if (range !== undefined && range.isCollection) {
      state.knownCollections.add(name)
      if (range.exact !== undefined) state.arrayLengths.set(name, range.exact)
      if (range.min > 0) {
        state.minLengths.set(name, range.min)
        state.nonEmpty.add(name)
        state.possiblyEmpty.delete(name)
        state.nonZero.add(`${name}.length`)
        state.maybeZero.delete(`${name}.length`)
      } else {
        state.possiblyEmpty.add(name)
        state.nonEmpty.delete(name)
      }
    }
    return
  }
  if (ts.isArrayLiteralExpression(u) && u.elements.length === 1 && ts.isSpreadElement(u.elements[0]!)) {
    const em = inferIterElemMinLen(ts, u, state)
    if (em !== undefined && em > 0) {
      state.knownCollections.add(name)
      state.elemMinLengths.set(name, em)
    }
  }
  if (
    ts.isCallExpression(u) &&
    ts.isPropertyAccessExpression(u.expression) &&
    u.expression.name.text === "from" &&
    ts.isIdentifier(u.expression.expression) &&
    u.expression.expression.text === "Array" &&
    u.arguments[0] !== undefined
  ) {
    const a0 = unwrapExpr(ts, u.arguments[0])
    const em = inferIterElemMinLen(ts, a0, state)
    if (em !== undefined && em > 0) {
      state.knownCollections.add(name)
      state.elemMinLengths.set(name, em)
    }
    if (ts.isObjectLiteralExpression(a0)) {
      const lp = a0.properties.find((p): p is import("typescript").PropertyAssignment => ts.isPropertyAssignment(p) && p.name.getText(sf) === "length")
      const lenVal = lp !== undefined ? evalWithLengths(ts, lp.initializer, state, summaries) : undefined
      if (typeof lenVal === "number" && Number.isInteger(lenVal) && lenVal > 0) {
        state.knownCollections.add(name)
        state.arrayLengths.set(name, lenVal)
        state.minLengths.set(name, lenVal)
        state.nonEmpty.add(name)
        state.possiblyEmpty.delete(name)
      }
    }
    return
  }
  if (ts.isElementAccessExpression(u)) {
    const arrK = symKey(ts, u.expression)
    const em = arrK !== undefined ? state.elemMinLengths.get(arrK) : undefined
    if (em !== undefined && em > 0) {
      state.minLengths.set(name, em)
      state.nonEmpty.add(name)
      state.possiblyEmpty.delete(name)
    }
    return
  }
  if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && u.expression.name.text === "split") {
    state.nonEmpty.add(name)
    state.possiblyEmpty.delete(name)
    state.knownCollections.add(name)
    return
  }
  if (ts.isArrayLiteralExpression(u)) {
    state.knownCollections.add(name)
    const nonSpread = u.elements.filter((el) => !ts.isSpreadElement(el))
    if (nonSpread.length === u.elements.length) {
      state.arrayLengths.set(name, u.elements.length)
      if (u.elements.length === 0) {
        state.possiblyEmpty.add(name)
        state.nonEmpty.delete(name)
      } else {
        state.nonEmpty.add(name)
        state.possiblyEmpty.delete(name)
        state.minLengths.set(name, u.elements.length)
        if (u.elements.every((el) => ts.isArrayLiteralExpression(unwrapExpr(ts, el)) && (unwrapExpr(ts, el) as import("typescript").ArrayLiteralExpression).elements.length > 0)) {
          state.elemMinLengths.set(name, Math.min(...u.elements.map((el) => (unwrapExpr(ts, el) as import("typescript").ArrayLiteralExpression).elements.length)))
        }
      }
    } else if (nonSpread.length > 0) {
      state.nonEmpty.add(name)
      state.possiblyEmpty.delete(name)
      state.minLengths.set(name, nonSpread.length)
    }
    return
  }
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) {
    state.knownCollections.add(name)
    state.arrayLengths.set(name, u.text.length)
    if (u.text.length > 0) {
      state.nonEmpty.add(name)
      state.possiblyEmpty.delete(name)
      state.minLengths.set(name, u.text.length)
    } else state.possiblyEmpty.add(name)
  }
}

/** Apply tuple min-length facts from a TypeScript type annotation onto `state`. */
export const applyTupleTypeFacts = (ts: TsModule, name: string, type: import("typescript").TypeNode | undefined, state: PathState): void => {
  const tup = extractTupleMinLen(ts, type)
  if (tup.self !== undefined) {
    state.minLengths.set(name, tup.self)
    state.nonEmpty.add(name)
    state.possiblyEmpty.delete(name)
  }
  if (tup.elem !== undefined) state.elemMinLengths.set(name, tup.elem)
}

/** Apply `for (const x of iter)` element-length and `matchAll` regex-capture facts onto loop state. */
export const applyForOfElemFacts = (ts: TsModule, stmt: import("typescript").ForOfStatement, state: PathState, lSt: PathState): void => {
  if (!ts.isVariableDeclarationList(stmt.initializer) || stmt.initializer.declarations.length !== 1) return
  const d = stmt.initializer.declarations[0]!
  if (!ts.isIdentifier(d.name)) return
  const iterE = unwrapExpr(ts, stmt.expression)
  const srcK = symKey(ts, iterE)
  const em = inferIterElemMinLen(ts, iterE, state)
  if (em !== undefined && em > 0) {
    lSt.minLengths.set(d.name.text, em)
    lSt.nonEmpty.add(d.name.text)
    lSt.possiblyEmpty.delete(d.name.text)
  }
  addGroupByKeysForItem(srcK, d.name.text, state, lSt)
}

/** Apply element-length and `Map.groupBy` key facts for callbacks passed to `.map`/`.forEach`/etc. or `Array.from(iter, cb)`. */
export const applyCallbackElemFacts = (ts: TsModule, fn: import("typescript").FunctionLikeDeclaration, outerState: PathState, child: PathState): void => {
  const p0 = fn.parameters[0]?.name
  if (p0 === undefined || !ts.isIdentifier(p0)) return
  const call = fn.parent
  if (call === undefined || !ts.isCallExpression(call) || !ts.isPropertyAccessExpression(call.expression)) return
  const m = call.expression.name.text
  let recv: TsExpression | undefined
  if (ARRAY_ITER_METHODS.has(m) && call.arguments[0] === fn) recv = call.expression.expression
  else if (
    m === "from" &&
    ts.isIdentifier(call.expression.expression) &&
    call.expression.expression.text === "Array" &&
    call.arguments[1] === fn &&
    call.arguments[0] !== undefined
  ) {
    recv = call.arguments[0]
  }
  if (recv === undefined) return
  const em = inferIterElemMinLen(ts, recv, outerState)
  if (em !== undefined && em > 0) {
    child.minLengths.set(p0.text, em)
    child.nonEmpty.add(p0.text)
    child.possiblyEmpty.delete(p0.text)
  }
  addGroupByKeysForItem(symKey(ts, recv), p0.text, outerState, child)
}

/** Copy `hasKeys` entries from `outerState` into `child` for `const` maps not cleared/deleted inside `fnBody`. */
export const copySafeOuterHasKeys = (ts: TsModule, fnBody: import("typescript").Node, outerState: PathState, child: PathState): void => {
  if (outerState.hasKeys.size === 0) return
  const mutatedMaps = new Set<string>()
  const visit = (n: import("typescript").Node): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && (n.expression.name.text === "delete" || n.expression.name.text === "clear")) {
      const recv = symKey(ts, n.expression.expression)
      if (recv !== undefined) mutatedMaps.add(recv)
    }
    ts.forEachChild(n, visit)
  }
  visit(fnBody)
  for (const entry of outerState.hasKeys) {
    const sep = entry.indexOf("::")
    if (sep <= 0) continue
    const recv = entry.slice(0, sep)
    if (outerState.constVars.has(recv) && !mutatedMaps.has(recv)) child.hasKeys.add(entry)
  }
}

/** Bind `(m = rx.exec(s))` / `(m = s.match(rx))` assignments embedded inside loop/branch conditions. */
export const applyCondAssignments = (
  ts: TsModule,
  sf: TsSourceFile,
  cond: TsExpression,
  state: PathState,
  summaries: ReadonlyMap<string, FunctionSummary>,
  truthy = true
): void => {
  const u = unwrapExpr(ts, cond)
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
    applyCondAssignments(ts, sf, u.operand, state, summaries, !truthy)
    return
  }
  if (ts.isBinaryExpression(u)) {
    const op = u.operatorToken.kind
    if ((truthy && op === ts.SyntaxKind.AmpersandAmpersandToken) || (!truthy && op === ts.SyntaxKind.BarBarToken)) {
      applyCondAssignments(ts, sf, u.left, state, summaries, truthy)
      applyCondAssignments(ts, sf, u.right, state, summaries, truthy)
      return
    }
    if (op === ts.SyntaxKind.EqualsToken && ts.isIdentifier(unwrapExpr(ts, u.left))) {
      const lhs = unwrapExpr(ts, u.left) as import("typescript").Identifier
      const rhs = unwrapFreeze(ts, u.right)
      if (ts.isCallExpression(rhs) && ts.isPropertyAccessExpression(rhs.expression) && /^(?:exec|match)$/.test(rhs.expression.name.text)) {
        applyCollectionInitFacts(ts, sf, lhs.text, rhs, state, summaries)
        if (truthy) {
          state.nonNull.add(lhs.text)
          state.nullMaybe.delete(lhs.text)
          state.undefMaybe.delete(lhs.text)
        }
      }
      return
    }
    const isNullish = (e: TsExpression): boolean => e.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(e) && e.text === "undefined")
    const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
    const isNeq = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
    if (isEq || isNeq) {
      const l = unwrapExpr(ts, u.left)
      const r = unwrapExpr(ts, u.right)
      if (isNullish(r)) applyCondAssignments(ts, sf, l, state, summaries, isNeq ? truthy : !truthy)
      else if (isNullish(l)) applyCondAssignments(ts, sf, r, state, summaries, isNeq ? truthy : !truthy)
    }
  }
}

/** Bind `targetName` as an alias or affine copy of an existing symbolic key `srcKey`. */
export const bindAliasFromKey = (state: PathState, targetName: string, srcKey: string, isClosureMut: boolean): void => {
  const existingAff = state.affine.get(srcKey)
  if (existingAff !== undefined) {
    const aff = { base: resolveRoot(state, existingAff.base), offset: existingAff.offset }
    if (aff.offset !== 0) {
      state.affine.set(targetName, aff)
      syncAffineZeroFacts(state, targetName, aff)
      if (!isClosureMut) pushAffineSmtEq(state, targetName, aff)
    } else if (aff.base !== targetName) {
      state.aliases.set(targetName, aff.base)
    }
    if (!isClosureMut) copyBindingFacts(state, targetName, srcKey)
    return
  }
  const root = resolveRoot(state, srcKey)
  if (root !== targetName) state.aliases.set(targetName, root)
  if (!isClosureMut) copyBindingFacts(state, targetName, srcKey)
}

/** Bind object destructuring elements from tracked object fields and optional property metadata. */
export const bindDestructuredPattern = (ts: TsModule, pattern: import("typescript").ObjectBindingPattern, init: TsExpression | undefined, state: PathState): void => {
  if (init === undefined) return
  const srcKey = symKey(ts, init)
  const opts = srcKey !== undefined ? state.optionalProps.get(srcKey) : undefined
  for (const el of pattern.elements) {
    if (!ts.isIdentifier(el.name)) continue
    const propName = el.propertyName !== undefined && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name.text
    const targetName = el.name.text
    clearKeyAndDependents(state, targetName, true)
    if (srcKey !== undefined && el.initializer === undefined) {
      const fieldKey = `${srcKey}.${propName}`
      if (state.aliases.has(fieldKey) || state.affine.has(fieldKey) || state.consts.has(fieldKey) || state.nonZero.has(fieldKey) || state.maybeZero.has(fieldKey)) {
        bindAliasFromKey(state, targetName, fieldKey, state.closureMutated.has(targetName))
      }
    }
    if (opts?.has(propName) && el.initializer === undefined) {
      state.undefMaybe.add(targetName)
      state.nonNull.delete(targetName)
    }
  }
}
