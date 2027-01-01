// Reset-call matching and control-flow clear-path analysis for tenant-purge verification.
import type tsModule from "typescript"
import { all, any, type TenantStateCell, type TenantStateKind } from "./tenant-purge-z3"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile
type TsStatement = tsModule.Statement

const CLEAR_METHODS = new Set(["clear", "reset", "resetstate", "resetqueries", "removequeries", "purge", "flush", "delete", "deletedatabase", "removeitem", "empty", "wipe"])
export const EMPTY_INITS = new Set(["null", "undefined", "0", '""', "''", "false", "[]", "{}", "new Map()", "new Set()"])
export const STORAGE_KINDS = new Set<TenantStateKind>(["localStorage", "sessionStorage"])
const STATIC_ASSET_EXT_RE = /\.(?:mp3|wav|ogg|flac|m4a|png|jpe?g|webp|gif|svg|woff2?|ttf|wasm)(?:["'`?]|$)/i
const PLAYWRIGHT_HOOK_METHODS = new Set(["route", "addInitScript"])
const NON_TENANT_TARGET_NAMES = new Set(["res", "response", "reply", "resolve", "reject", "settle"])
const NON_WS_RECV_RE = /^(?:ch|channel|bc|broadcast|broadcastchannel|worker|self|globalthis|port)$/i
const WS_RECV_RE = /^(?:ws|socket|websocket)$/i
const COLLECTION_MUTATE_METHODS = new Set(["add", "set", "delete", "clear"])

const isPrimitiveLit = (ts: TsModule, e: tsModule.Expression): boolean =>
  any(ts.isStringLiteralLike(e), ts.isNumericLiteral(e), e.kind === ts.SyntaxKind.TrueKeyword, e.kind === ts.SyntaxKind.FalseKeyword)

export const isReadonlyCollectionType = (ts: TsModule, typeNode: tsModule.TypeNode | undefined): boolean =>
  typeNode !== undefined && ts.isTypeReferenceNode(typeNode) && ts.isIdentifier(typeNode.typeName)
    ? any(typeNode.typeName.text === "ReadonlySet", typeNode.typeName.text === "ReadonlyMap")
    : false

export const isStaticLiteralCollectionInit = (ts: TsModule, init: tsModule.Expression): boolean => {
  if (!ts.isNewExpression(init)) return false
  const ctor = ts.isIdentifier(init.expression) ? init.expression.text : ""
  if (!any(ctor === "Set", ctor === "Map")) return false
  const arg0 = init.arguments?.[0]
  if (arg0 === undefined || !ts.isArrayLiteralExpression(arg0) || arg0.elements.length === 0) return false
  if (ctor === "Set") return arg0.elements.every((el) => isPrimitiveLit(ts, el))
  return arg0.elements.every((el) => ts.isArrayLiteralExpression(el) && el.elements.length === 2 && el.elements.every((x) => isPrimitiveLit(ts, x)))
}

export const collectMutatedCollections = (ts: TsModule, sf: TsSourceFile): ReadonlySet<string> => {
  const out = new Set<string>()
  const walk = (n: TsNode): void => {
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && COLLECTION_MUTATE_METHODS.has(n.expression.name.text)) {
      if (ts.isIdentifier(n.expression.expression)) out.add(n.expression.expression.text)
    }
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return out
}

export type MsgRecvKind = "websocket" | "broadcast" | "worker"

const classifyCtorOrType = (name: string): MsgRecvKind | undefined => {
  const lo = lower(name)
  if (lo === "websocket") return "websocket"
  if (lo === "broadcastchannel") return "broadcast"
  if (any(lo === "worker", lo === "sharedworker", lo === "dedicatedworkerglobalscope", lo === "serviceworkerglobalscope")) return "worker"
  return undefined
}

export const collectMsgRecvKinds = (ts: TsModule, sf: TsSourceFile): ReadonlyMap<string, MsgRecvKind> => {
  const kinds = new Map<string, MsgRecvKind>()
  const walk = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) {
      const fromType = n.type !== undefined && ts.isTypeReferenceNode(n.type) ? classifyCtorOrType(n.type.typeName.getText(sf)) : undefined
      const fromInit = n.initializer !== undefined && ts.isNewExpression(n.initializer) ? classifyCtorOrType(n.initializer.expression.getText(sf)) : undefined
      const k = fromType ?? fromInit
      if (k !== undefined) kinds.set(n.name.text, k)
    }
    if (ts.isParameter(n) && ts.isIdentifier(n.name) && n.type !== undefined && ts.isTypeReferenceNode(n.type)) {
      const k = classifyCtorOrType(n.type.typeName.getText(sf))
      if (k !== undefined) kinds.set(n.name.text, k)
    }
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return kinds
}

export const isWebSocketReceiver = (ts: TsModule, sf: TsSourceFile, recv: tsModule.Expression, kinds: ReadonlyMap<string, MsgRecvKind>): boolean => {
  if (ts.isNewExpression(recv)) return classifyCtorOrType(recv.expression.getText(sf)) === "websocket"
  const name = ts.isIdentifier(recv) ? recv.text : leafName(ts, recv)
  const known = kinds.get(name)
  if (known !== undefined) return known === "websocket"
  if (NON_WS_RECV_RE.test(name)) return false
  return WS_RECV_RE.test(name) || /socket|ws$/i.test(name)
}

export const isNonTenantAsyncTarget = (name: string): boolean => NON_TENANT_TARGET_NAMES.has(lower(name))

export const isStaticAssetFetchText = (text: string): boolean => STATIC_ASSET_EXT_RE.test(text)

export const isInsidePlaywrightHook = (ts: TsModule, node: TsNode): boolean => {
  let cur: TsNode | undefined = node
  while (cur !== undefined) {
    if (ts.isCallExpression(cur) && ts.isPropertyAccessExpression(cur.expression) && PLAYWRIGHT_HOOK_METHODS.has(cur.expression.name.text)) {
      if (lower(leafName(ts, cur.expression.expression)) === "page") return true
    }
    cur = cur.parent
  }
  return false
}

export const lower = (s: string): string => s.trim().toLowerCase()
export const leafName = (ts: TsModule, n: TsNode): string => (ts.isIdentifier(n) ? n.text : ts.isPropertyAccessExpression(n) ? n.name.text : "")
export const staticStrArg = (ts: TsModule, node: tsModule.Expression | undefined): string | undefined =>
  node !== undefined ? (any(ts.isStringLiteral(node), ts.isNoSubstitutionTemplateLiteral(node)) ? (node as tsModule.StringLiteralLike).text : undefined) : undefined

const storageKeyMatches = (ts: TsModule, cell: TenantStateCell, arg: tsModule.Expression | undefined): boolean => {
  if (cell.storageKey === undefined) return true
  const k = staticStrArg(ts, arg)
  return any(k === cell.storageKey, arg !== undefined ? arg.getText().includes(cell.storageKey) : false)
}
const storageCallResets = (ts: TsModule, sf: TsSourceFile, call: tsModule.CallExpression, cell: TenantStateCell): boolean => {
  if (!ts.isPropertyAccessExpression(call.expression)) return false
  if (call.expression.expression.getText(sf) !== cell.kind) return false
  return any(call.expression.name.text === "clear", all(call.expression.name.text === "removeItem", storageKeyMatches(ts, cell, call.arguments[0])))
}
const specialCallResets = (sf: TsSourceFile, call: tsModule.CallExpression, cell: TenantStateCell): boolean => {
  const text = call.getText(sf)
  const keyOk = cell.storageKey === undefined ? true : (call.arguments[0]?.getText(sf).includes(cell.storageKey) ?? false)
  return all(text.includes(cell.kind === "indexedDB" ? "deleteDatabase" : "caches.delete"), keyOk)
}
const storeRecvMatches = (recv: string, name: string): boolean => any(recv === name, recv.endsWith(`.${name}`), recv === `${name}.getState()`)
const storeCallResets = (ts: TsModule, sf: TsSourceFile, call: tsModule.CallExpression, cell: TenantStateCell): boolean => {
  if (!ts.isPropertyAccessExpression(call.expression)) return lower(leafName(ts, call.expression)) === `reset${lower(cell.name)}`
  const recv = call.expression.expression.getText(sf)
  const method = lower(call.expression.name.text)
  const arg0 = call.arguments[0]?.getText(sf) ?? ""
  const zustandReset = all(cell.kind === "zustand", recv === cell.name, method === "setstate", /null|undefined|\[\]|\{\}|initial|reset/.test(arg0))
  const reduxReset = all(cell.kind === "redux", lower(call.getText(sf)).includes(lower(cell.name)), /reset|clear/i.test(call.getText(sf)))
  return any(all(CLEAR_METHODS.has(method), storeRecvMatches(recv, cell.name)), zustandReset, reduxReset)
}
const callResetsCell = (ts: TsModule, sf: TsSourceFile, n: tsModule.CallExpression, cell: TenantStateCell): boolean => {
  if (STORAGE_KINDS.has(cell.kind)) return storageCallResets(ts, sf, n, cell)
  if (any(cell.kind === "indexedDB", cell.kind === "cache-api")) return specialCallResets(sf, n, cell)
  return cell.kind === "module-let" ? false : storeCallResets(ts, sf, n, cell)
}
const isModuleLetReset = (ts: TsModule, sf: TsSourceFile, n: TsNode, cell: TenantStateCell): boolean => {
  if (!ts.isBinaryExpression(n)) return false
  if (!ts.isIdentifier(n.left)) return false
  const rhs = n.right.getText(sf).trim()
  return all(
    cell.kind === "module-let",
    n.operatorToken.kind === ts.SyntaxKind.EqualsToken,
    leafName(ts, n.left) === cell.name,
    any(EMPTY_INITS.has(rhs), rhs.startsWith("initial"))
  )
}
const stmtHasResetForCell = (ts: TsModule, sf: TsSourceFile, node: TsNode, cell: TenantStateCell): boolean => {
  let matched = false
  const visit = (n: TsNode): void => {
    if (matched) return
    matched = ts.isCallExpression(n) ? callResetsCell(ts, sf, n, cell) : isModuleLetReset(ts, sf, n, cell)
    if (!matched) ts.forEachChild(n, visit)
  }
  visit(node)
  return matched
}

export interface PathRes {
  readonly allPaths: boolean
  readonly somePath: boolean
}
const stmtsTerminate = (ts: TsModule, stmts: readonly TsStatement[]): boolean => stmts.some((s) => any(ts.isReturnStatement(s), ts.isThrowStatement(s)))
const toBlockStmts = (ts: TsModule, s: TsStatement): readonly TsStatement[] => (ts.isBlock(s) ? s.statements : [s])
const elseCheck = (ts: TsModule, sf: TsSourceFile, elseStmts: readonly TsStatement[], cell: TenantStateCell): PathRes =>
  elseStmts.length > 0 ? checkClearOnPaths(ts, sf, elseStmts, cell) : { allPaths: false, somePath: false }
const analyzeIfStmt = (
  ts: TsModule,
  sf: TsSourceFile,
  stmt: tsModule.IfStatement,
  rest: readonly TsStatement[],
  cell: TenantStateCell,
  state: { all: boolean; any: boolean }
): boolean => {
  const thenStmts = toBlockStmts(ts, stmt.thenStatement)
  const elseStmts = stmt.elseStatement !== undefined ? toBlockStmts(ts, stmt.elseStatement) : []
  const thenRes = checkClearOnPaths(ts, sf, thenStmts, cell)
  const elseRes = elseCheck(ts, sf, elseStmts, cell)
  state.any = any(state.any, thenRes.somePath, elseRes.somePath)
  if (state.all) return false
  const termLeak = any(all(stmtsTerminate(ts, thenStmts), !thenRes.allPaths), all(elseStmts.length > 0, stmtsTerminate(ts, elseStmts), !elseRes.allPaths))
  state.all = all(thenRes.allPaths, elseRes.allPaths)
  if (!termLeak) return false
  state.any = any(
    state.any,
    rest.some((s) => stmtHasResetForCell(ts, sf, s, cell))
  )
  return true
}
const analyzeTryStmt = (ts: TsModule, sf: TsSourceFile, stmt: tsModule.TryStatement, cell: TenantStateCell, state: { all: boolean; any: boolean }): void => {
  const tryRes = checkClearOnPaths(ts, sf, stmt.tryBlock.statements, cell)
  const catchRes = stmt.catchClause !== undefined ? checkClearOnPaths(ts, sf, stmt.catchClause.block.statements, cell) : { allPaths: false, somePath: false }
  const finRes = stmt.finallyBlock !== undefined ? checkClearOnPaths(ts, sf, stmt.finallyBlock.statements, cell) : { allPaths: false, somePath: false }
  state.any = any(state.any, tryRes.somePath, catchRes.somePath, finRes.somePath)
  if (any(finRes.allPaths, all(stmt.catchClause !== undefined, tryRes.allPaths, catchRes.allPaths))) state.all = true
}
const stepBlock = (ts: TsModule, sf: TsSourceFile, stmt: tsModule.Block, cell: TenantStateCell, state: { all: boolean; any: boolean }): boolean => {
  const r = checkClearOnPaths(ts, sf, stmt.statements, cell)
  state.any = any(state.any, r.somePath)
  state.all = any(state.all, r.allPaths)
  return false
}
const tryBlockReset = (ts: TsModule, sf: TsSourceFile, stmt: tsModule.TryStatement, cell: TenantStateCell, state: { all: boolean; any: boolean }): boolean => {
  analyzeTryStmt(ts, sf, stmt, cell, state)
  return false
}
const stepStmt = (ts: TsModule, sf: TsSourceFile, stmt: TsStatement, rest: readonly TsStatement[], cell: TenantStateCell, state: { all: boolean; any: boolean }): boolean => {
  if (ts.isBlock(stmt)) return stepBlock(ts, sf, stmt, cell, state)
  if (ts.isIfStatement(stmt)) return analyzeIfStmt(ts, sf, stmt, rest, cell, state)
  if (ts.isTryStatement(stmt)) return tryBlockReset(ts, sf, stmt, cell, state)
  if (stmtHasResetForCell(ts, sf, stmt, cell)) Object.assign(state, { all: true, any: true })
  return any(ts.isReturnStatement(stmt), ts.isThrowStatement(stmt))
}

/** Check whether `cell` is reset along all paths or at least one path through `stmts`. */
export const checkClearOnPaths = (ts: TsModule, sf: TsSourceFile, stmts: readonly TsStatement[], cell: TenantStateCell): PathRes => {
  const state = { all: false, any: false }
  const stopped = stmts.some((stmt, i) => stepStmt(ts, sf, stmt, stmts.slice(i + 1), cell, state))
  return stopped ? { allPaths: state.all && stmts.every((s) => !ts.isIfStatement(s) || state.all), somePath: state.any } : { allPaths: state.all, somePath: state.any }
}
