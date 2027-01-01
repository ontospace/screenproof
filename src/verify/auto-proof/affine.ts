// Affine expression tracking, bidirectional alias propagation, and object-field helpers for auto-proof.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { PathState } from "./path-state"
import { markMaybeEmpty, markNonEmpty, setMinLength } from "./path-state"
import { evalConstExpr, symKey, toSmtSym } from "./smt-encode"
import type { AutoProofRuleId, FunctionSummary } from "./types"

export interface AffineExpr {
  readonly base: string
  readonly offset: number
}

/** Follow `state.aliases` defensively to the root symbolic key. */
export const resolveRoot = (state: PathState, key: string): string => {
  let cur = key
  const seen = new Set<string>()
  while (!seen.has(cur)) {
    seen.add(cur)
    const next = state.aliases.get(cur)
    if (next === undefined || next === cur) break
    cur = next
  }
  return cur
}

/** Collect every symbolic key in the same alias equivalence class as `key`. */
export const resolveAliasGroup = (state: PathState, key: string): Set<string> => {
  const root = resolveRoot(state, key)
  const group = new Set<string>([key, root])
  for (const [alias, target] of state.aliases) {
    const tRoot = resolveRoot(state, target)
    if (tRoot === root || target === key || alias === root) group.add(alias)
  }
  return group
}

const dropBoundsFor = (map: Map<string, Set<string>>, key: string, includePrefix: boolean): void => {
  const prefixPlus = `${key}+`
  const prefixDot = `${key}.`
  for (const k of [...map.keys()]) {
    if (k === key || k.startsWith(prefixPlus) || (includePrefix && k.startsWith(prefixDot))) {
      map.delete(k)
    }
  }
}

const dropSmtCondsFor = (state: PathState, keys: ReadonlySet<string>, prefixes: readonly string[]): void => {
  if (state.smtConds.length === 0) return
  const syms = new Set<string>()
  for (const k of keys) syms.add(toSmtSym(k))
  const symPrefixes = prefixes.map((p) => toSmtSym(p))
  const matches = (tok: string): boolean => syms.has(tok) || symPrefixes.some((p) => tok.startsWith(p))
  const kept = state.smtConds.filter((cond) => !cond.split(/[^A-Za-z0-9_]+/).some(matches))
  if (kept.length !== state.smtConds.length) {
    state.smtConds.length = 0
    state.smtConds.push(...kept)
  }
}

/** Remove all abstract facts for `key` (and optionally its `key.*` fields) plus dependent aliases/affine entries. */
export const clearKeyAndDependents = (state: PathState, key: string, includePrefix = false): void => {
  const dotPrefix = `${key}.`
  const isTarget = (k: string): boolean => k === key || (includePrefix && k.startsWith(dotPrefix))
  const dropped = new Set<string>([key])
  const collectDropped = (k: string): void => {
    if (isTarget(k)) dropped.add(k)
  }
  for (const k of state.consts.keys()) collectDropped(k)
  for (const k of state.nonZero) collectDropped(k)
  for (const k of state.maybeZero) collectDropped(k)
  for (const k of state.nonNull) collectDropped(k)
  for (const k of state.nullMaybe) collectDropped(k)
  for (const k of state.undefMaybe) collectDropped(k)
  for (const k of state.minNums.keys()) collectDropped(k)
  for (const k of state.maxNums.keys()) collectDropped(k)
  for (const k of state.aliases.keys()) collectDropped(k)
  for (const k of state.affine.keys()) collectDropped(k)

  for (const [alias, target] of [...state.aliases]) {
    if (isTarget(alias) || isTarget(target) || target === `${key}.length`) {
      state.aliases.delete(alias)
      dropped.add(alias)
    }
  }
  for (const [target, aff] of [...state.affine]) {
    if (isTarget(target) || isTarget(aff.base) || aff.base === `${key}.length`) {
      state.affine.delete(target)
      dropped.add(target)
    }
  }
  for (const k of dropped) {
    state.consts.delete(k)
    state.nonZero.delete(k)
    state.maybeZero.delete(k)
    state.nonNull.delete(k)
    state.nullMaybe.delete(k)
    state.undefMaybe.delete(k)
    state.minNums.delete(k)
    state.maxNums.delete(k)
    state.optionalProps.delete(k)
    state.knownCollections.delete(k)
    state.arrayLengths.delete(k)
    state.minLengths.delete(k)
    state.nonEmpty.delete(k)
    state.possiblyEmpty.delete(k)
    state.groupByKeys.delete(k)
  }
  for (const [mapName, info] of [...state.groupByKeys]) {
    if (isTarget(info.source)) state.groupByKeys.delete(mapName)
  }
  for (const entry of [...state.hasKeys]) {
    const sep = entry.indexOf("::")
    if (sep <= 0) continue
    const keyPart = entry.slice(sep + 2)
    if (isTarget(entry.slice(0, sep)) || isTarget(keyPart) || keyPart.startsWith(`${key}.`)) state.hasKeys.delete(entry)
  }
  dropBoundsFor(state.ltBounds, key, includePrefix)
  dropBoundsFor(state.leBounds, key, includePrefix)
  dropSmtCondsFor(state, dropped, includePrefix ? [dotPrefix] : [])
}

/** Reduce a pure linear expression (`base +/- const`) against known constants, aliases, and affine facts. */
export const parseAffineExpr = (ts: TsModule, expr: TsExpression, state: PathState, summaries: ReadonlyMap<string, FunctionSummary>, depth = 0): AffineExpr | undefined => {
  if (depth > 8) return undefined
  const u = unwrapExpr(ts, expr)
  const k = symKey(ts, u)
  if (k !== undefined) {
    if (state.consts.has(k)) return undefined
    const existing = state.affine.get(k)
    if (existing !== undefined) return { base: resolveRoot(state, existing.base), offset: existing.offset }
    return { base: resolveRoot(state, k), offset: 0 }
  }
  if (!ts.isBinaryExpression(u)) return undefined
  const op = u.operatorToken.kind
  if (op !== ts.SyntaxKind.PlusToken && op !== ts.SyntaxKind.MinusToken) return undefined
  const lConst = evalConstExpr(ts, u.left, state.consts, summaries)
  const rConst = evalConstExpr(ts, u.right, state.consts, summaries)
  if (typeof rConst === "number" && Number.isInteger(rConst)) {
    const lAff = parseAffineExpr(ts, u.left, state, summaries, depth + 1)
    if (lAff === undefined) return undefined
    const nextOffset = op === ts.SyntaxKind.PlusToken ? lAff.offset + rConst : lAff.offset - rConst
    return Number.isSafeInteger(nextOffset) ? { base: lAff.base, offset: nextOffset } : undefined
  }
  if (op === ts.SyntaxKind.PlusToken && typeof lConst === "number" && Number.isInteger(lConst)) {
    const rAff = parseAffineExpr(ts, u.right, state, summaries, depth + 1)
    if (rAff === undefined) return undefined
    const nextOffset = rAff.offset + lConst
    return Number.isSafeInteger(nextOffset) ? { base: rAff.base, offset: nextOffset } : undefined
  }
  return undefined
}

/** Record a lower bound `key >= minVal` without clamping negative values. */
export const recordMinNum = (state: PathState, key: string, minVal: number): void => {
  if (!Number.isFinite(minVal)) return
  const prev = state.minNums.get(key)
  if (prev === undefined || minVal > prev) state.minNums.set(key, minVal)
}

/** Record an upper bound `key <= maxVal`. */
export const recordMaxNum = (state: PathState, key: string, maxVal: number): void => {
  if (!Number.isFinite(maxVal)) return
  const prev = state.maxNums.get(key)
  if (prev === undefined || maxVal < prev) state.maxNums.set(key, maxVal)
}

const effectiveBounds = (state: PathState, key: string): { readonly min: number | undefined; readonly max: number | undefined } => {
  let min = state.minNums.get(key)
  let max = state.maxNums.get(key)
  if (key.endsWith(".length")) {
    const arr = key.slice(0, -7)
    const exact = state.arrayLengths.get(arr)
    if (exact !== undefined) {
      min = min === undefined ? exact : Math.max(min, exact)
      max = max === undefined ? exact : Math.min(max, exact)
    } else {
      const mLen = state.minLengths.get(arr) ?? (state.nonEmpty.has(arr) ? 1 : state.knownCollections.has(arr) ? 0 : undefined)
      if (mLen !== undefined) min = min === undefined ? mLen : Math.max(min, mLen)
    }
  }
  return { min, max }
}

/** Update zero/non-zero facts for an affine target `target = aff.base + aff.offset` from `aff.base` bounds. */
export const syncAffineZeroFacts = (state: PathState, target: string, aff: AffineExpr): void => {
  const baseRoot = resolveRoot(state, aff.base)
  const { min: bMin, max: bMax } = effectiveBounds(state, baseRoot)
  if (bMin === undefined && bMax === undefined) return
  const tMin = bMin !== undefined ? bMin + aff.offset : undefined
  const tMax = bMax !== undefined ? bMax + aff.offset : undefined
  if (tMin !== undefined) recordMinNum(state, target, tMin)
  if (tMax !== undefined) recordMaxNum(state, target, tMax)
  if ((tMin !== undefined && tMin > 0) || (tMax !== undefined && tMax < 0)) {
    state.nonZero.add(target)
    state.maybeZero.delete(target)
    return
  }
  const zeroReachable = (tMin === undefined || tMin <= 0) && (tMax === undefined || tMax >= 0)
  if (zeroReachable && !state.nonZero.has(target)) {
    state.maybeZero.add(target)
  }
}

/** Push `(= target (+ base offset))` into `state.smtConds` so Z3 sees the exact affine relation. */
export const pushAffineSmtEq = (state: PathState, target: string, aff: AffineExpr): void => {
  const tSmt = toSmtSym(target)
  const bSmt = toSmtSym(aff.base)
  state.smtVars.set(tSmt, target)
  state.smtVars.set(bSmt, aff.base)
  if (aff.base.endsWith(".length") && state.knownCollections.has(aff.base.slice(0, -7))) {
    state.smtLengths.add(bSmt)
  }
  const rhs = aff.offset === 0 ? bSmt : aff.offset > 0 ? `(+ ${bSmt} ${aff.offset})` : `(- ${bSmt} ${Math.abs(aff.offset)})`
  state.smtConds.push(`(= ${tSmt} ${rhs})`)
}

/** Copy abstract facts from `src` to `target` without losing target-specific aliasing. */
export const copyBindingFacts = (state: PathState, target: string, src: string): void => {
  if (state.consts.has(src)) state.consts.set(target, state.consts.get(src)!)
  if (state.knownCollections.has(src)) state.knownCollections.add(target)
  if (state.arrayLengths.has(src)) state.arrayLengths.set(target, state.arrayLengths.get(src)!)
  if (state.minLengths.has(src)) state.minLengths.set(target, state.minLengths.get(src)!)
  if (state.nonEmpty.has(src)) state.nonEmpty.add(target)
  if (state.possiblyEmpty.has(src)) state.possiblyEmpty.add(target)
  if (state.nullMaybe.has(src)) state.nullMaybe.add(target)
  else state.nullMaybe.delete(target)
  if (state.undefMaybe.has(src)) state.undefMaybe.add(target)
  else state.undefMaybe.delete(target)
  if (state.nonNull.has(src)) state.nonNull.add(target)
  else state.nonNull.delete(target)
  if (state.nonZero.has(src)) {
    state.nonZero.add(target)
    state.maybeZero.delete(target)
  } else if (state.maybeZero.has(src)) {
    state.maybeZero.add(target)
    state.nonZero.delete(target)
  } else {
    state.nonZero.delete(target)
    state.maybeZero.delete(target)
  }
  if (state.minNums.has(src)) state.minNums.set(target, state.minNums.get(src)!)
  if (state.maxNums.has(src)) state.maxNums.set(target, state.maxNums.get(src)!)
  if (state.optionalProps.has(src)) state.optionalProps.set(target, new Set(state.optionalProps.get(src)!))
}

const syncLengthAliasFact = (state: PathState, member: string): void => {
  if (!member.endsWith(".length")) return
  if (state.nonZero.has(member)) markNonEmpty(state, member)
  const min = state.minNums.get(member)
  if (min !== undefined && min > 0) setMinLength(state, member, min)
  if (state.maybeZero.has(member)) markMaybeEmpty(state, member, true)
}

export type GuardNarrowKind = "nonZero" | "maybeZero" | "maybeZeroWeak" | "nonNull" | "nullMaybe" | "undefMaybe" | "min" | "max" | "eqNum" | "neqNum"

/** Propagate guard narrowing across an alias equivalence class and dependent affine bindings. */
export const propagateGuardNarrowing = (state: PathState, lk: string, kind: GuardNarrowKind, numVal?: number): void => {
  const group = resolveAliasGroup(state, lk)
  const root = resolveRoot(state, lk)
  for (const m of group) {
    if (m === lk) continue
    if (kind === "nonZero") {
      state.nonZero.add(m)
      state.maybeZero.delete(m)
    } else if (kind === "maybeZero") {
      state.maybeZero.add(m)
      state.nonZero.delete(m)
    } else if (kind === "maybeZeroWeak") {
      if (!state.nonZero.has(m)) state.maybeZero.add(m)
    } else if (kind === "nonNull") {
      state.nonNull.add(m)
      state.nullMaybe.delete(m)
      state.undefMaybe.delete(m)
    } else if (kind === "nullMaybe") {
      state.nullMaybe.add(m)
      state.nonNull.delete(m)
    } else if (kind === "undefMaybe") {
      state.undefMaybe.add(m)
      state.nonNull.delete(m)
    } else if (kind === "min" && numVal !== undefined) {
      recordMinNum(state, m, numVal)
      if (numVal > 0) {
        state.nonZero.add(m)
        state.maybeZero.delete(m)
      }
    } else if (kind === "max" && numVal !== undefined) {
      recordMaxNum(state, m, numVal)
      if (numVal < 0) {
        state.nonZero.add(m)
        state.maybeZero.delete(m)
      }
    }
    syncLengthAliasFact(state, m)
  }

  // If `lk` itself is affine `base + offset`, translate the bound back to `base`.
  const lkAff = state.affine.get(lk)
  const touchedRoots = new Set<string>([root])
  if (lkAff !== undefined && numVal !== undefined) {
    const bRoot = resolveRoot(state, lkAff.base)
    const bVal = numVal - lkAff.offset
    touchedRoots.add(bRoot)
    if (kind === "min") recordMinNum(state, bRoot, bVal)
    else if (kind === "max") recordMaxNum(state, bRoot, bVal)
    else if (kind === "eqNum") {
      recordMinNum(state, bRoot, bVal)
      recordMaxNum(state, bRoot, bVal)
    } else if (kind === "neqNum" && bVal === 0) {
      state.nonZero.add(bRoot)
      state.maybeZero.delete(bRoot)
    }
    if ((kind === "min" && bVal > 0) || (kind === "max" && bVal < 0)) {
      state.nonZero.add(bRoot)
      state.maybeZero.delete(bRoot)
    }
    syncLengthAliasFact(state, bRoot)
  }

  // Update every affine binding that depends on a touched root.
  for (const [target, aff] of state.affine) {
    const aRoot = resolveRoot(state, aff.base)
    if (!touchedRoots.has(aRoot)) continue
    if (kind === "neqNum" && numVal !== undefined && numVal + aff.offset === 0 && aRoot === root) {
      state.nonZero.add(target)
      state.maybeZero.delete(target)
      continue
    }
    syncAffineZeroFacts(state, target, aff)
  }
}

/** Bind literal object properties (`const o = { d: days, ... }`) as tracked symbolic keys. */
export const bindObjectLiteralProps = (ts: TsModule, objName: string, objExpr: TsExpression, bindField: (fieldKey: string, init: TsExpression | undefined) => void): void => {
  const u = unwrapExpr(ts, objExpr)
  if (!ts.isObjectLiteralExpression(u)) return
  for (const prop of u.properties) {
    if (ts.isPropertyAssignment(prop) && ts.isIdentifier(prop.name)) {
      bindField(`${objName}.${prop.name.text}`, prop.initializer)
    } else if (ts.isShorthandPropertyAssignment(prop)) {
      bindField(`${objName}.${prop.name.text}`, prop.name)
    }
  }
}

export interface AffineBoundsReport {
  readonly addFinding: (code: AutoProofRuleId, node: TsNode, message: string, remediation: string, ce?: string) => void
  readonly addProved: (code: AutoProofRuleId, node: TsNode, prop: string, detail: string) => void
}

/**
 * Check element access `arr[idx]` where `idx` reduces to `arr.length + offset`.
 * Returns true if the access was definitively handled (proved safe or reported out of bounds).
 */
export const checkAffineBounds = (
  ts: TsModule,
  sf: TsSourceFile,
  u: import("typescript").ElementAccessExpression,
  tK: string,
  state: PathState,
  summaries: ReadonlyMap<string, FunctionSummary>,
  report: AffineBoundsReport
): boolean => {
  if (u.argumentExpression === undefined) return false
  const aff = parseAffineExpr(ts, u.argumentExpression, state, summaries)
  if (aff === undefined) return false
  const resolvedTK = resolveRoot(state, tK)
  const expectedLen = `${resolvedTK}.length`
  const directLen = `${tK}.length`
  const affBase = resolveRoot(state, aff.base)
  if (affBase !== expectedLen && affBase !== directLen && aff.base !== directLen) return false

  const offset = aff.offset
  if (offset >= 0) {
    const knownLen = state.arrayLengths.get(tK) ?? state.arrayLengths.get(resolvedTK)
    const idxDesc = offset === 0 ? `${tK}.length` : `${tK}.length + ${offset}`
    const witness = knownLen !== undefined ? `${tK}.length = ${knownLen}, index = ${knownLen + offset}` : `${tK}.length = 0, index = ${offset}`
    report.addFinding(
      "ts/bounds-out-of-range",
      u,
      `Out-of-bounds access \`${u.getText(sf)}\`: index resolves to \`${idxDesc}\`.`,
      `Use an index strictly less than \`${tK}.length\` (e.g. \`${tK}[${tK}.length - 1]\` after checking \`${tK}.length > 0\`).`,
      witness
    )
    return true
  }

  const needed = -offset
  const minLen = Math.max(
    state.minLengths.get(tK) ?? 0,
    state.minLengths.get(resolvedTK) ?? 0,
    state.arrayLengths.get(tK) ?? 0,
    state.arrayLengths.get(resolvedTK) ?? 0,
    state.nonEmpty.has(tK) || state.nonEmpty.has(resolvedTK) ? 1 : 0
  )
  if (minLen >= needed) {
    report.addProved("ts/bounds-out-of-range", u, `0 <= ${tK}.length - ${needed} < ${tK}.length`, `Dominating guard guarantees ${tK}.length >= ${needed}.`)
    return true
  }
  if ((state.possiblyEmpty.has(tK) || state.possiblyEmpty.has(resolvedTK)) && minLen < needed) {
    report.addFinding(
      "ts/bounds-out-of-range",
      u,
      `Indexing \`${u.getText(sf)}\` on a possibly short/empty array yields a negative index (\`${tK}.length - ${needed}\`).`,
      `Guard \`if (${tK}.length >= ${needed})\` before indexing.`,
      `${tK}.length = ${minLen}, index = ${minLen - needed}`
    )
    return true
  }
  return false
}
