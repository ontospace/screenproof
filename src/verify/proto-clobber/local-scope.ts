// Local container tracking and scoped state-restore helpers for P23 prototype pollution analysis.

import { isTypeOnlyImport } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import { DANGEROUS_KEY_SET, isNumericTypeNode, isSafeArrayOrMapType } from "./guards"
import { groupsExcluding } from "./regex-smt"

export { unwrapExpr }

export const getInterfaceNumericProps = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  members: import("../../lang/ts").NodeArray<import("../../lang/ts").TypeElement>
): Set<string> => {
  const nums = members.filter((m): m is import("../../lang/ts").PropertySignature => ts.isPropertySignature(m) && isNumericTypeNode(ts, m.type))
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
  readonly safeTupleArrays: Map<string, ReadonlySet<number>>
  readonly numericArrays: Set<string>
  readonly objectArrayNumericProps: Map<string, Set<string>>
  readonly constSafeKeys: Set<string>
  readonly safeContainerFns: Set<string>
  readonly safePrefixFns: Set<string>
  readonly refArrayVars: Set<string>
  readonly guardHelpers: ReadonlyMap<string, GuardHelperInfo>
  readonly shadowedGlobals: Set<string>
  readonly gltfDocImported: boolean
  inPlaywrightEval: boolean
}

export interface GuardHelperInfo {
  readonly returnSafeKey: boolean
  readonly guardedParamIndices: readonly number[]
  readonly safeReturnFields: readonly string[]
}

export const extractRegexExecCaptureSafeProto = (ts: typeof import("../../lang/ts"), rawInit: import("../../lang/ts").Expression): number[] => {
  const init = unwrapExpr(ts, rawInit)
  if (!ts.isCallExpression(init) || !ts.isPropertyAccessExpression(init.expression) || init.expression.name.text !== "exec") return []
  const re = unwrapExpr(ts, init.expression.expression)
  return ts.isRegularExpressionLiteral(re) ? [...groupsExcluding(re.text, "__proto__")] : []
}

export const createWalkEnv = (
  constSets: Map<string, Set<string>>,
  numericFns: Set<string>,
  safeKeyTypes: Set<string>,
  gltfDocImported = false,
  numericArrays: Set<string> = new Set(),
  safeTupleArrays: Map<string, ReadonlySet<number>> = new Map(),
  constSafeKeys: Set<string> = new Set(),
  guardHelpers: ReadonlyMap<string, GuardHelperInfo> = new Map(),
  safeContainerFns: Set<string> = new Set(),
  safePrefixFns: Set<string> = new Set(),
  objectArrayNumericProps: Map<string, Set<string>> = new Map()
): WalkEnv => ({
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
  safeTupleArrays,
  numericArrays,
  objectArrayNumericProps,
  constSafeKeys,
  safeContainerFns,
  safePrefixFns,
  refArrayVars: new Set(),
  guardHelpers,
  shadowedGlobals: new Set(),
  gltfDocImported,
  inPlaywrightEval: false,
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
  safeTupleArrays: new Map(env.safeTupleArrays),
  numericArrays: new Set(env.numericArrays),
  objectArrayNumericProps: new Map(env.objectArrayNumericProps),
  constSafeKeys: new Set(env.constSafeKeys),
  safeContainerFns: new Set(env.safeContainerFns),
  safePrefixFns: new Set(env.safePrefixFns),
  refArrayVars: new Set(env.refArrayVars),
  guardHelpers: env.guardHelpers,
  shadowedGlobals: new Set(env.shadowedGlobals),
  gltfDocImported: env.gltfDocImported,
  inPlaywrightEval: env.inPlaywrightEval,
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

export const isLiteralDangerousKey = (ts: typeof import("../../lang/ts"), e: import("../../lang/ts").Expression): boolean => {
  const inner = unwrapExpr(ts, e)
  return (
    (inner.kind === ts.SyntaxKind.StringLiteral || inner.kind === ts.SyntaxKind.NoSubstitutionTemplateLiteral) &&
    DANGEROUS_KEY_SET.has((inner as import("../../lang/ts").StringLiteral).text)
  )
}

export const getInterfaceSafeProps = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  members: import("../../lang/ts").NodeArray<import("../../lang/ts").TypeElement>,
  safeAliases?: ReadonlySet<string>
): Set<string> => {
  const safe = members.filter((m): m is import("../../lang/ts").PropertySignature => ts.isPropertySignature(m) && isSafeArrayOrMapType(ts, m.type, safeAliases))
  return new Set(safe.map((m) => (ts.isIdentifier(m.name) ? m.name.text : m.name.getText(sf))))
}

export const getForLoopNumericVar = (ts: typeof import("../../lang/ts"), stmt: import("../../lang/ts").ForStatement): string | undefined => {
  if (stmt.initializer === undefined || !ts.isVariableDeclarationList(stmt.initializer) || stmt.incrementor === undefined) return undefined
  const decl = stmt.initializer.declarations[0]
  if (decl === undefined || !ts.isIdentifier(decl.name)) return undefined
  const inc = stmt.incrementor
  if ((ts.isPrefixUnaryExpression(inc) || ts.isPostfixUnaryExpression(inc)) && (inc.operator === ts.SyntaxKind.PlusPlusToken || inc.operator === ts.SyntaxKind.MinusMinusToken))
    return decl.name.text
  if (ts.isBinaryExpression(inc) && (inc.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken || inc.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken)) return decl.name.text
  return undefined
}

export const getLocalRecordLoopKeys = (ts: typeof import("../../lang/ts"), stmt: import("../../lang/ts").ForOfStatement, localLiteralRecords: ReadonlySet<string>): string[] => {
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
    ts.isIdentifier(decl.name.elements[0].name!)
  )
    return [decl.name.elements[0].name!.text]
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

export const isAssignmentOp = (ts: typeof import("../../lang/ts"), kind: import("../../lang/ts").SyntaxKind): boolean =>
  kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment

export const isLocalPlainInit = (ts: typeof import("../../lang/ts"), e: import("../../lang/ts").Expression): boolean => ts.isObjectLiteralExpression(unwrapExpr(ts, e))

export const isLocalMapGet = (ts: typeof import("../../lang/ts"), e: import("../../lang/ts").Expression, localMaps: ReadonlySet<string>): boolean => {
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

const nonFreshMapIdsCache = new WeakMap<import("../../lang/ts").Node, Set<string>>()

export const isFreshObjectMapInScope = (ts: typeof import("../../lang/ts"), scope: import("../../lang/ts").Node, mapName: string): boolean => {
  let bad = nonFreshMapIdsCache.get(scope)
  if (bad === undefined) {
    bad = new Set<string>()
    const scan = (n: import("../../lang/ts").Node): void => {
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

export const isEmptyNewMap = (ts: typeof import("../../lang/ts"), e: import("../../lang/ts").Expression): boolean => {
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
  assignmentsByFn: ReadonlyMap<import("../../lang/ts").Node, readonly { readonly pos: number; readonly name: string }[]>,
  fnScope: import("../../lang/ts").Node,
  target: import("../../lang/ts").Node,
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
  assignmentsByFn: Map<import("../../lang/ts").Node, { readonly pos: number; readonly name: string }[]>,
  fnScope: import("../../lang/ts").Node,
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

export const getCallCalleeTail = (ts: typeof import("../../lang/ts"), expr: import("../../lang/ts").Expression): string =>
  ts.isIdentifier(expr) ? expr.text : ts.isPropertyAccessExpression(expr) ? expr.name.text : ""

export const isNodeInSensitiveSink = (ts: typeof import("../../lang/ts"), node: import("../../lang/ts").Node, sinks: ReadonlySet<string>): boolean => {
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

export const shadowImportGlobals = (
  ts: typeof import("../../lang/ts"),
  node: import("../../lang/ts").ImportDeclaration,
  shadowed: Set<string>,
  isDomGlobal: (name: string) => boolean
): void => {
  const ic = node.importClause
  if (!ic || isTypeOnlyImport(ic)) return
  if (ic.name && isDomGlobal(ic.name.text)) shadowed.add(ic.name.text)
  const nb = ic.namedBindings
  if (nb && ts.isNamespaceImport(nb) && isDomGlobal(nb.name.text)) shadowed.add(nb.name.text)
  if (nb && ts.isNamedImports(nb)) for (const el of nb.elements) if (!el.isTypeOnly && isDomGlobal(el.name.text)) shadowed.add(el.name.text)
}

export const shadowBindingGlobals = (
  ts: typeof import("../../lang/ts"),
  name: import("../../lang/ts").BindingName,
  shadowed: Set<string>,
  isDomGlobal: (name: string) => boolean
): void => {
  if (ts.isIdentifier(name)) {
    if (isDomGlobal(name.text)) shadowed.add(name.text)
    return
  }
  for (const el of name.elements) if (ts.isBindingElement(el)) shadowBindingGlobals(ts, el.name, shadowed, isDomGlobal)
}

/** Propagate numeric, safe-container, and inline-object prop types for identifier or destructured object parameters. */
export const applyParamTypes = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  p: import("../../lang/ts").ParameterDeclaration,
  fnEnv: WalkEnv,
  safeContainerTypes: ReadonlySet<string>,
  registerInline: (t: import("../../lang/ts").TypeNode | undefined) => string | undefined,
  isNumericArr: (t: import("../../lang/ts").TypeNode | undefined) => boolean,
  isSafeKeyT: (t: import("../../lang/ts").TypeNode | undefined) => boolean,
  isSymT: (t: import("../../lang/ts").TypeNode | undefined) => boolean,
  isRefArr: (t: import("../../lang/ts").TypeNode | undefined) => boolean,
  isSafeKeyArr: (t: import("../../lang/ts").TypeNode | undefined) => boolean,
  isDomGlobal: (name: string) => boolean
): void => {
  if (!ts.isIdentifier(p.name)) {
    applyDestructuredParamTypes(ts, sf, p, fnEnv, safeContainerTypes, registerInline, isNumericArr, isSafeKeyT, isSymT, isDomGlobal)
    return
  }
  const pname = p.name.text
  if (isDomGlobal(pname)) fnEnv.shadowedGlobals.add(pname)
  if (isSafeArrayOrMapType(ts, p.type, safeContainerTypes)) fnEnv.safeContainers.add(pname)
  else fnEnv.safeContainers.delete(pname)
  if (isNumericTypeNode(ts, p.type)) fnEnv.numericIds.add(pname)
  else fnEnv.numericIds.delete(pname)
  if (isSafeKeyT(p.type) || isSymT(p.type)) {
    addExcluded(fnEnv.excludedByKey, pname, DANGEROUS_KEY_SET)
    fnEnv.constSafeKeys.add(pname)
  } else fnEnv.constSafeKeys.delete(pname)
  if (isRefArr(p.type)) fnEnv.refArrayVars.add(pname)
  else fnEnv.refArrayVars.delete(pname)
  if (isSafeKeyArr(p.type)) fnEnv.safeKeyArrays.add(pname)
  else fnEnv.safeKeyArrays.delete(pname)
  if (isNumericArr(p.type)) fnEnv.numericArrays.add(pname)
  else fnEnv.numericArrays.delete(pname)
  const ref = p.type !== undefined && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName) ? p.type.typeName.text : registerInline(p.type)
  if (ref !== undefined) fnEnv.varTypes.set(pname, ref)
  else fnEnv.varTypes.delete(pname)
  fnEnv.localPlain.delete(pname)
  fnEnv.localMaps.delete(pname)
  fnEnv.localLitRecords.delete(pname)
  fnEnv.constSets.delete(pname)
  fnEnv.numericFns.delete(pname)
}

/** Propagate numeric, safe-container, and inline-object prop types for destructured object parameters. */
export const applyDestructuredParamTypes = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  p: import("../../lang/ts").ParameterDeclaration,
  fnEnv: WalkEnv,
  safeContainerTypes: ReadonlySet<string>,
  registerInline: (t: import("../../lang/ts").TypeNode | undefined) => string | undefined,
  isNumericArr: (t: import("../../lang/ts").TypeNode | undefined) => boolean,
  isSafeKeyT: (t: import("../../lang/ts").TypeNode | undefined) => boolean,
  isSymT: (t: import("../../lang/ts").TypeNode | undefined) => boolean,
  isDomGlobal: (name: string) => boolean = () => false
): void => {
  const shadowBinding = (name: import("../../lang/ts").BindingName): void => {
    if (ts.isIdentifier(name)) {
      if (isDomGlobal(name.text)) fnEnv.shadowedGlobals.add(name.text)
    } else {
      for (const el of name.elements) {
        if (ts.isBindingElement(el)) shadowBinding(el.name)
      }
    }
  }
  shadowBinding(p.name)
  if (!ts.isObjectBindingPattern(p.name) || p.type === undefined || !ts.isTypeLiteralNode(p.type)) return
  const propTypes = new Map<string, import("../../lang/ts").TypeNode>()
  for (const m of p.type.members) {
    if (ts.isPropertySignature(m) && m.type !== undefined) propTypes.set(ts.isIdentifier(m.name) ? m.name.text : m.name.getText(sf), m.type)
  }
  for (const el of p.name.elements) {
    if (!ts.isIdentifier(el.name!)) continue
    const bname = el.name!.text
    const pname = el.propertyName !== undefined && ts.isIdentifier(el.propertyName) ? el.propertyName.text : bname
    const pt = propTypes.get(pname)
    if (pt === undefined) continue
    if (isSafeArrayOrMapType(ts, pt, safeContainerTypes)) fnEnv.safeContainers.add(bname)
    else fnEnv.safeContainers.delete(bname)
    if (isNumericTypeNode(ts, pt)) fnEnv.numericIds.add(bname)
    else fnEnv.numericIds.delete(bname)
    if (isNumericArr(pt)) fnEnv.numericArrays.add(bname)
    else fnEnv.numericArrays.delete(bname)
    if (isSafeKeyT(pt) || isSymT(pt)) {
      addExcluded(fnEnv.excludedByKey, bname, DANGEROUS_KEY_SET)
      fnEnv.constSafeKeys.add(bname)
    } else fnEnv.constSafeKeys.delete(bname)
    const ref = ts.isTypeReferenceNode(pt) && ts.isIdentifier(pt.typeName) ? pt.typeName.text : registerInline(pt)
    if (ref !== undefined) fnEnv.varTypes.set(bname, ref)
    else fnEnv.varTypes.delete(bname)
  }
}
