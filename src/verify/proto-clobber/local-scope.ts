// lemmascript-exempt(io-adapter): Local container tracking and scoped state-restore helpers for P23 prototype pollution analysis.

import { unwrapExpr } from "../ast-utils"
import { DANGEROUS_KEY_SET, isNumericTypeNode, isSafeArrayOrMapType } from "./guards"

export { unwrapExpr }

export const getInterfaceNumericProps = (
  ts: typeof import("typescript"),
  sf: import("typescript").SourceFile,
  members: import("typescript").NodeArray<import("typescript").TypeElement>
): Set<string> => {
  const nums = members.filter((m): m is import("typescript").PropertySignature => ts.isPropertySignature(m) && isNumericTypeNode(ts, m.type))
  return new Set(nums.map((m) => (ts.isIdentifier(m.name) ? m.name.text : m.name.getText(sf))))
}

export interface WalkEnv {
  readonly excludedByKey: Map<string, Set<string>>
  readonly hasOwnPairs: Set<string>
  readonly safeContainers: Set<string>
  readonly numericIds: Set<string>
  readonly varTypes: Map<string, string>
  readonly localPlain: Set<string>
  readonly localMaps: Set<string>
  readonly localLitRecords: Set<string>
  readonly constSets: Map<string, Set<string>>
  readonly numericFns: Set<string>
  readonly safeKeyTypes: Set<string>
  readonly safeKeyArrays: Set<string>
  readonly constSafeKeys: Set<string>
  readonly shadowedGlobals: Set<string>
}

export const createWalkEnv = (constSets: Map<string, Set<string>>, numericFns: Set<string>, safeKeyTypes: Set<string>): WalkEnv => ({
  excludedByKey: new Map(),
  hasOwnPairs: new Set(),
  safeContainers: new Set(),
  numericIds: new Set(),
  varTypes: new Map(),
  localPlain: new Set(),
  localMaps: new Set(),
  localLitRecords: new Set(),
  constSets,
  numericFns,
  safeKeyTypes,
  safeKeyArrays: new Set(),
  constSafeKeys: new Set(),
  shadowedGlobals: new Set(),
})

export const cloneFnWalkEnv = (env: WalkEnv): WalkEnv => ({
  excludedByKey: new Map(),
  hasOwnPairs: new Set(),
  safeContainers: new Set(env.safeContainers),
  numericIds: new Set(env.numericIds),
  varTypes: new Map(env.varTypes),
  localPlain: new Set(env.localPlain),
  localMaps: new Set(env.localMaps),
  localLitRecords: new Set(env.localLitRecords),
  constSets: new Map(env.constSets),
  numericFns: new Set(env.numericFns),
  safeKeyTypes: new Set(env.safeKeyTypes),
  safeKeyArrays: new Set(env.safeKeyArrays),
  constSafeKeys: new Set(env.constSafeKeys),
  shadowedGlobals: new Set(env.shadowedGlobals),
})

export interface BlockSave {
  excl?: Map<string, Set<string> | undefined>
  addedOwn?: string[]
  safe?: Map<string, boolean>
  num?: Map<string, boolean>
  local?: Map<string, boolean>
  maps?: Map<string, boolean>
  litRecords?: Map<string, boolean>
  types?: Map<string, string | undefined>
  constSets?: Map<string, Set<string> | undefined>
  numFns?: Map<string, boolean>
}

const saveBoolEntry = (map: Map<string, boolean>, id: string, val: boolean): void => {
  if (!map.has(id)) map.set(id, val)
}

const saveMapEntry = <V>(map: Map<string, V | undefined>, id: string, val: V | undefined): void => {
  if (!map.has(id)) map.set(id, val)
}

export const saveBlockId = (s: BlockSave, env: WalkEnv, id: string): void => {
  saveBoolEntry((s.safe ??= new Map()), id, env.safeContainers.has(id))
  saveBoolEntry((s.num ??= new Map()), id, env.numericIds.has(id))
  saveBoolEntry((s.local ??= new Map()), id, env.localPlain.has(id))
  saveBoolEntry((s.maps ??= new Map()), id, env.localMaps.has(id))
  saveBoolEntry((s.litRecords ??= new Map()), id, env.localLitRecords.has(id))
  saveMapEntry((s.types ??= new Map()), id, env.varTypes.get(id))
  saveMapEntry((s.constSets ??= new Map()), id, env.constSets.get(id))
  saveBoolEntry((s.numFns ??= new Map()), id, env.numericFns.has(id))
}

const restoreSetIf = (target: Set<string>, saved: ReadonlyMap<string, boolean> | undefined): void => {
  if (saved !== undefined) restoreBoolSet(target, saved)
}

const restoreMapIf = <V>(target: Map<string, V>, saved: ReadonlyMap<string, V | undefined> | undefined): void => {
  if (saved !== undefined) restoreMap(target, saved)
}

export const restoreBlockSave = (s: BlockSave, env: WalkEnv): void => {
  restoreMapIf(env.excludedByKey, s.excl)
  if (s.addedOwn !== undefined) for (const p of s.addedOwn) env.hasOwnPairs.delete(p)
  restoreSetIf(env.safeContainers, s.safe)
  restoreSetIf(env.numericIds, s.num)
  restoreSetIf(env.localPlain, s.local)
  restoreSetIf(env.localMaps, s.maps)
  restoreSetIf(env.localLitRecords, s.litRecords)
  restoreMapIf(env.varTypes, s.types)
  restoreMapIf(env.constSets, s.constSets)
  restoreSetIf(env.numericFns, s.numFns)
}

export const clearLocalIdState = (env: WalkEnv, id: string): void => {
  env.numericIds.delete(id)
  env.varTypes.delete(id)
  env.localPlain.delete(id)
  env.localMaps.delete(id)
  env.localLitRecords.delete(id)
  env.constSets.delete(id)
  env.numericFns.delete(id)
  env.constSafeKeys.delete(id)
}

export const isLiteralDangerousKey = (ts: typeof import("typescript"), e: import("typescript").Expression): boolean => {
  const inner = unwrapExpr(ts, e)
  return (
    (inner.kind === ts.SyntaxKind.StringLiteral || inner.kind === ts.SyntaxKind.NoSubstitutionTemplateLiteral) &&
    DANGEROUS_KEY_SET.has((inner as import("typescript").StringLiteral).text)
  )
}

export const getInterfaceSafeProps = (
  ts: typeof import("typescript"),
  sf: import("typescript").SourceFile,
  members: import("typescript").NodeArray<import("typescript").TypeElement>,
  safeAliases?: ReadonlySet<string>
): Set<string> => {
  const safe = members.filter((m): m is import("typescript").PropertySignature => ts.isPropertySignature(m) && isSafeArrayOrMapType(ts, m.type, safeAliases))
  return new Set(safe.map((m) => (ts.isIdentifier(m.name) ? m.name.text : m.name.getText(sf))))
}

export const getForLoopNumericVar = (ts: typeof import("typescript"), stmt: import("typescript").ForStatement): string | undefined => {
  if (stmt.initializer === undefined || !ts.isVariableDeclarationList(stmt.initializer) || stmt.incrementor === undefined) return undefined
  const decl = stmt.initializer.declarations[0]
  if (decl === undefined || !ts.isIdentifier(decl.name)) return undefined
  const inc = stmt.incrementor
  if ((ts.isPrefixUnaryExpression(inc) || ts.isPostfixUnaryExpression(inc)) && (inc.operator === ts.SyntaxKind.PlusPlusToken || inc.operator === ts.SyntaxKind.MinusMinusToken))
    return decl.name.text
  if (ts.isBinaryExpression(inc) && (inc.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken || inc.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken)) return decl.name.text
  return undefined
}

export const getLocalRecordLoopKeys = (ts: typeof import("typescript"), stmt: import("typescript").ForOfStatement, localLiteralRecords: ReadonlySet<string>): string[] => {
  if (!ts.isCallExpression(stmt.expression) || !ts.isPropertyAccessExpression(stmt.expression.expression) || !ts.isVariableDeclarationList(stmt.initializer)) return []
  const recv = stmt.expression.expression.expression
  const method = stmt.expression.expression.name.text
  const arg0 = stmt.expression.arguments[0]
  const decl = stmt.initializer.declarations[0]
  if (
    !ts.isIdentifier(recv) ||
    recv.text !== "Object" ||
    (method !== "keys" && method !== "entries") ||
    arg0 === undefined ||
    !ts.isIdentifier(arg0) ||
    !localLiteralRecords.has(arg0.text) ||
    decl === undefined
  )
    return []
  if (method === "keys" && ts.isIdentifier(decl.name)) return [decl.name.text]
  if (
    method === "entries" &&
    ts.isArrayBindingPattern(decl.name) &&
    decl.name.elements[0] &&
    ts.isBindingElement(decl.name.elements[0]) &&
    ts.isIdentifier(decl.name.elements[0].name)
  )
    return [decl.name.elements[0].name.text]
  return []
}

export const killVar = (name: string, excludedByKey: Map<string, Set<string>>, hasOwnPairs: Set<string>, safeContainers: Set<string>, isSafeInit: boolean): void => {
  excludedByKey.delete(name)
  if (hasOwnPairs.size > 0) {
    const prefix = `${name}::`
    const suffix = `::${name}`
    for (const pair of hasOwnPairs) {
      if (pair.startsWith(prefix) || pair.endsWith(suffix)) hasOwnPairs.delete(pair)
    }
  }
  if (isSafeInit) safeContainers.add(name)
  else safeContainers.delete(name)
}

export const addExcluded = (map: Map<string, Set<string>>, key: string, items: ReadonlySet<string>): void => {
  if (items.size === 0) return
  const cur = map.get(key) ?? new Set<string>()
  for (const k of items) cur.add(k)
  map.set(key, cur)
}

export const isAssignmentOp = (ts: typeof import("typescript"), kind: import("typescript").SyntaxKind): boolean =>
  kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment

export const isLocalPlainInit = (ts: typeof import("typescript"), e: import("typescript").Expression): boolean => ts.isObjectLiteralExpression(unwrapExpr(ts, e))

export const isLocalMapGet = (ts: typeof import("typescript"), e: import("typescript").Expression, localMaps: ReadonlySet<string>): boolean => {
  const i = unwrapExpr(ts, e)
  return (
    ts.isCallExpression(i) &&
    ts.isPropertyAccessExpression(i.expression) &&
    i.expression.name.text === "get" &&
    ts.isIdentifier(i.expression.expression) &&
    localMaps.has(i.expression.expression.text)
  )
}

const MAP_SAFE_METHODS = new Set(["get", "has", "delete", "clear", "keys", "values", "entries", "forEach", "size"])

const nonFreshMapIdsCache = new WeakMap<import("typescript").Node, Set<string>>()

export const isFreshObjectMapInScope = (ts: typeof import("typescript"), scope: import("typescript").Node, mapName: string): boolean => {
  let bad = nonFreshMapIdsCache.get(scope)
  if (bad === undefined) {
    bad = new Set<string>()
    const scan = (n: import("typescript").Node): void => {
      if (ts.isIdentifier(n) && !bad!.has(n.text) && n.parent !== undefined && !(ts.isVariableDeclaration(n.parent) && n.parent.name === n)) {
        const p = n.parent
        let safe = false
        if (ts.isPropertyAccessExpression(p) && p.expression === n) {
          const m = p.name.text
          if (m === "set" && p.parent && ts.isCallExpression(p.parent) && p.parent.expression === p) {
            const val = p.parent.arguments[1]
            if (p.parent.arguments.length === 2 && val !== undefined && isLocalPlainInit(ts, val)) safe = true
          } else if (MAP_SAFE_METHODS.has(m)) {
            safe = true
          }
        }
        if (!safe) bad!.add(n.text)
      }
      ts.forEachChild(n, scan)
    }
    scan(scope)
    nonFreshMapIdsCache.set(scope, bad)
  }
  return !bad.has(mapName)
}

export const isEmptyNewMap = (ts: typeof import("typescript"), e: import("typescript").Expression): boolean => {
  const i = unwrapExpr(ts, e)
  return ts.isNewExpression(i) && ts.isIdentifier(i.expression) && i.expression.text === "Map" && (i.arguments?.length ?? 0) === 0
}

export const restoreBoolSet = (target: Set<string>, saved: ReadonlyMap<string, boolean>): void => {
  for (const [k, was] of saved) {
    if (was) target.add(k)
    else target.delete(k)
  }
}

export const restoreMap = <V>(target: Map<string, V>, saved: ReadonlyMap<string, V | undefined>): void => {
  for (const [k, prev] of saved) {
    if (prev === undefined) target.delete(k)
    else target.set(k, prev)
  }
}

export const forEachAssignedIdInRange = (
  assignmentsByFn: ReadonlyMap<import("typescript").Node, readonly { readonly pos: number; readonly name: string }[]>,
  fnScope: import("typescript").Node,
  target: import("typescript").Node,
  cb: (id: string) => void
): void => {
  const list = assignmentsByFn.get(fnScope)
  if (list === undefined) return
  const start = target.pos
  const end = target.end
  let lo = 0
  let hi = list.length
  while (lo < hi) {
    const mid = (lo + hi) >>> 1
    if (list[mid]!.pos < start) lo = mid + 1
    else hi = mid
  }
  for (let i = lo; i < list.length && list[i]!.pos < end; i += 1) cb(list[i]!.name)
}

export const recordFnAssignment = (
  assignmentsByFn: Map<import("typescript").Node, { readonly pos: number; readonly name: string }[]>,
  fnScope: import("typescript").Node,
  pos: number,
  name: string
): void => {
  let list = assignmentsByFn.get(fnScope)
  if (list === undefined) {
    list = []
    assignmentsByFn.set(fnScope, list)
  }
  list.push({ pos, name })
}

export const getCallCalleeTail = (ts: typeof import("typescript"), expr: import("typescript").Expression): string =>
  ts.isIdentifier(expr) ? expr.text : ts.isPropertyAccessExpression(expr) ? expr.name.text : ""

export const isNodeInSensitiveSink = (ts: typeof import("typescript"), node: import("typescript").Node, sinks: ReadonlySet<string>): boolean => {
  const p = node.parent
  if (p === undefined) return false
  if (ts.isBinaryExpression(p) && p.operatorToken.kind === ts.SyntaxKind.EqualsToken && p.right === node) {
    if (ts.isPropertyAccessExpression(p.left) && sinks.has(p.left.name.text)) return true
    if (ts.isIdentifier(p.left) && sinks.has(p.left.text)) return true
  }
  if (ts.isCallExpression(p) && sinks.has(getCallCalleeTail(ts, p.expression))) return true
  if (ts.isJsxAttribute(p) && ts.isIdentifier(p.name) && sinks.has(p.name.text)) return true
  return Boolean(ts.isJsxExpression(p) && p.parent && ts.isJsxAttribute(p.parent) && ts.isIdentifier(p.parent.name) && sinks.has(p.parent.name.text))
}
