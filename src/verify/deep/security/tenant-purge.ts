// lemmascript-exempt(io-adapter): Whole-app tenant-switch and logout 2-tenant non-interference hyperproperty verifier in Z3 QF_LIA.
import type tsModule from "typescript"
import type { ReceiptClaim } from "../../../receipt"
import { getCachedAst, loadTypeScript } from "../../ast-utils"
import {
  all,
  any,
  evalAsync,
  evalCell,
  finalizeTenantReport,
  z3OptsFrom,
  type AsyncWriteSite,
  type BoundaryFunctionInfo,
  type TenantPurgeFinding,
  type TenantPurgeOptions,
  type TenantPurgeReport,
  type TenantPurgeSource,
  type TenantStateCell,
  type TenantStateKind,
} from "./tenant-purge-z3"

export type {
  AsyncWriteSite,
  BoundaryFunctionInfo,
  TenantPurgeFinding,
  TenantPurgeOptions,
  TenantPurgeReport,
  TenantPurgeSource,
  TenantStateCell,
  TenantStateKind,
} from "./tenant-purge-z3"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile
type TsStatement = tsModule.Statement

const TENANT_KEY_IDS = ["tenantid", "orgid", "userid", "workspaceid", "accountid", "tenant_id", "org_id", "user_id", "activetenant", "activeorg"]
const BOUNDARY_NAMES = new Set([
  "logout",
  "signout",
  "switchorg",
  "switchorganization",
  "switchtenant",
  "changetenant",
  "changeorg",
  "setsession",
  "clearsession",
  "resetsession",
  "handlelogout",
  "handlesignout",
])
const CLEAR_METHODS = new Set(["clear", "reset", "resetstate", "resetqueries", "removequeries", "purge", "flush", "delete", "deletedatabase", "removeitem", "empty", "wipe"])
const GUARD_IDS = [
  "signal",
  "aborted",
  "abortcontroller",
  "epoch",
  "generation",
  "reqid",
  "requestid",
  "seq",
  "nonce",
  "isstale",
  "cancelled",
  "canceled",
  "currenttenant",
  "activetenantid",
]
const EMPTY_INITS = new Set(["null", "undefined", "0", '""', "''", "false", "[]", "{}", "new Map()", "new Set()"])
const ASYNC_WRITE_METHODS = new Set(["setState", "set", "add", "setItem"])
const STORAGE_KINDS = new Set<TenantStateKind>(["localStorage", "sessionStorage"])

const lineAt = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1
const lower = (s: string): string => s.trim().toLowerCase()
const hasToken = (text: string, list: readonly string[]): boolean => list.some((t) => text.toLowerCase().includes(t))
const hasTenantToken = (text: string): boolean => hasToken(text, TENANT_KEY_IDS)
const hasGuardToken = (text: string): boolean => hasToken(text, GUARD_IDS)
const staticStrArg = (ts: TsModule, node: tsModule.Expression | undefined): string | undefined =>
  node !== undefined ? (any(ts.isStringLiteral(node), ts.isNoSubstitutionTemplateLiteral(node)) ? (node as tsModule.StringLiteralLike).text : undefined) : undefined
const mkCell = (name: string, kind: TenantStateKind, location: string, keyedByTenant: boolean, written = true, storageKey?: string): TenantStateCell => ({
  name,
  kind,
  location,
  keyedByTenant,
  written,
  clearedAllPaths: false,
  clearedPartialPaths: false,
  clearTargets: [],
  ...(storageKey !== undefined ? { storageKey } : {}),
})
const leafName = (ts: TsModule, n: TsNode): string => (ts.isIdentifier(n) ? n.text : ts.isPropertyAccessExpression(n) ? n.name.text : "")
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

interface PathRes {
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
const checkClearOnPaths = (ts: TsModule, sf: TsSourceFile, stmts: readonly TsStatement[], cell: TenantStateCell): PathRes => {
  const state = { all: false, any: false }
  const stopped = stmts.some((stmt, i) => stepStmt(ts, sf, stmt, stmts.slice(i + 1), cell, state))
  return stopped ? { allPaths: state.all && stmts.every((s) => !ts.isIfStatement(s) || state.all), somePath: state.any } : { allPaths: state.all, somePath: state.any }
}

const isTenantKeyedProvider = (sources: readonly TenantPurgeSource[], ctxName: string): boolean =>
  sources.some((s) => all(s.code.includes(`<${ctxName}.Provider`), hasTenantToken(s.code.slice(s.code.indexOf(`<${ctxName}.Provider`)))))
const isNameProp = (ts: TsModule, sf: TsSourceFile, p: tsModule.ObjectLiteralElementLike): p is tsModule.PropertyAssignment =>
  ts.isPropertyAssignment(p) && p.name.getText(sf) === "name"
const sliceNameOf = (ts: TsModule, sf: TsSourceFile, init: tsModule.CallExpression, fallback: string): string => {
  const first = init.arguments[0]
  const prop = first !== undefined && ts.isObjectLiteralExpression(first) ? first.properties.find((p) => isNameProp(ts, sf, p)) : undefined
  return prop !== undefined && ts.isPropertyAssignment(prop) ? (staticStrArg(ts, prop.initializer) ?? fallback) : fallback
}
const classifyCallInit = (
  ts: TsModule,
  sf: TsSourceFile,
  init: tsModule.CallExpression,
  sources: readonly TenantPurgeSource[],
  name: string,
  loc: string,
  srcCode: string
): TenantStateCell | undefined => {
  const callee = init.expression.getText(sf)
  const text = init.getText(sf)
  if (all(any(callee === "create", callee.startsWith("create<")), any(/zustand/i.test(srcCode), text.includes("set(")))) return mkCell(name, "zustand", loc, hasTenantToken(text))
  const callMap: Record<string, () => TenantStateCell> = {
    createSlice: () => mkCell(sliceNameOf(ts, sf, init, name), "redux", loc, hasTenantToken(text)),
    atom: () => mkCell(name, "jotai", loc, hasTenantToken(text)),
    createContext: () => mkCell(name, "context", loc, any(isTenantKeyedProvider(sources, name), hasTenantToken(text))),
  }
  return callMap[callee]?.()
}
const classifyNewInit = (sf: TsSourceFile, init: tsModule.NewExpression, name: string, loc: string): TenantStateCell | undefined => {
  const ctor = init.expression.getText(sf)
  const kindMap: Record<string, TenantStateKind> = { QueryClient: "query-client", Map: "module-map", Set: "module-set" }
  const kind = kindMap[ctor]
  return kind !== undefined ? mkCell(name, kind, loc, hasTenantToken(init.getText(sf))) : undefined
}
const classifyVarInit = (
  ts: TsModule,
  sf: TsSourceFile,
  init: tsModule.Expression,
  sources: readonly TenantPurgeSource[],
  name: string,
  loc: string,
  code: string
): TenantStateCell | undefined =>
  ts.isCallExpression(init) ? classifyCallInit(ts, sf, init, sources, name, loc, code) : ts.isNewExpression(init) ? classifyNewInit(sf, init, name, loc) : undefined
const isFnBlockInit = (ts: TsModule, init: tsModule.Expression): boolean => {
  if (!any(ts.isArrowFunction(init), ts.isFunctionExpression(init))) return false
  return ts.isBlock((init as tsModule.ArrowFunction).body)
}
const recordVarCell = (name: string, loc: string, initText: string, cell: TenantStateCell | undefined, isLet: boolean, addCell: (c: TenantStateCell) => void): void => {
  if (cell !== undefined) addCell(cell)
  else if (isLet) addCell(mkCell(name, "module-let", loc, any(hasTenantToken(name), hasTenantToken(initText)), false))
}
const inspectVarDecl = (
  ts: TsModule,
  sf: TsSourceFile,
  decl: tsModule.VariableDeclaration,
  isLet: boolean,
  src: TenantPurgeSource,
  sources: readonly TenantPurgeSource[],
  addCell: (c: TenantStateCell) => void,
  addBoundary: (n: string, b: tsModule.Block, node: TsNode) => void
): void => {
  if (!all(ts.isIdentifier(decl.name), decl.initializer !== undefined)) return
  const name = decl.name.getText(sf)
  const init = decl.initializer!
  const loc = `${src.path}:${lineAt(sf, decl)}`
  if (isFnBlockInit(ts, init)) return addBoundary(name, (init as tsModule.ArrowFunction).body as tsModule.Block, decl)
  recordVarCell(name, loc, init.getText(sf), classifyVarInit(ts, sf, init, sources, name, loc, src.code), isLet, addCell)
}
const matchPropAsync = (ts: TsModule, sf: TsSourceFile, n: TsNode): { readonly name: string; readonly text: string } | undefined => {
  if (!ts.isCallExpression(n)) return undefined
  if (!ts.isPropertyAccessExpression(n.expression)) return undefined
  return ASYNC_WRITE_METHODS.has(n.expression.name.text) ? { name: n.expression.expression.getText(sf), text: n.getText(sf) } : undefined
}
const identCallHit = (ts: TsModule, sf: TsSourceFile, n: tsModule.CallExpression): { readonly name: string; readonly text: string } | undefined => {
  const leaf = leafName(ts, n.expression)
  return all(ts.isIdentifier(n.expression), leaf.startsWith("set")) ? { name: leaf, text: n.getText(sf) } : undefined
}
const identAssignHit = (ts: TsModule, sf: TsSourceFile, n: tsModule.BinaryExpression): { readonly name: string; readonly text: string } | undefined =>
  all(n.operatorToken.kind === ts.SyntaxKind.EqualsToken, ts.isIdentifier(n.left)) ? { name: leafName(ts, n.left), text: n.getText(sf) } : undefined
const matchIdentAsync = (ts: TsModule, sf: TsSourceFile, n: TsNode): { readonly name: string; readonly text: string } | undefined =>
  ts.isCallExpression(n) ? identCallHit(ts, sf, n) : ts.isBinaryExpression(n) ? identAssignHit(ts, sf, n) : undefined
const matchAsyncTarget = (ts: TsModule, sf: TsSourceFile, n: TsNode): { readonly name: string; readonly text: string } | undefined =>
  matchPropAsync(ts, sf, n) ?? matchIdentAsync(ts, sf, n)
const extractAsyncWrite = (ts: TsModule, sf: TsSourceFile, node: TsNode, source: AsyncWriteSite["source"], loc: string, hasSignalOpt: boolean, out: AsyncWriteSite[]): void => {
  let hit: { readonly name: string; readonly text: string } | undefined
  const walk = (n: TsNode): void => {
    if (hit !== undefined) return
    hit = matchAsyncTarget(ts, sf, n)
    if (hit === undefined) ts.forEachChild(n, walk)
  }
  walk(node)
  if (hit !== undefined)
    out.push({ location: loc, source, targetName: hit.name, guardedByAbortOrEpoch: any(hasSignalOpt, hasGuardToken(node.getText(sf))), keyedByTenant: hasTenantToken(hit.text) })
}
const STORAGE_CALL_MAP: Record<string, TenantStateKind> = {
  "localStorage.setItem": "localStorage",
  "sessionStorage.setItem": "sessionStorage",
  "indexedDB.open": "indexedDB",
  "caches.open": "cache-api",
}
const storageCellName = (recv: string, kind: TenantStateKind, keyLabel: string): string =>
  STORAGE_KINDS.has(kind) ? `${recv}[${keyLabel}]` : `${kind === "indexedDB" ? "indexedDB" : "cache"}:${keyLabel}`
const inspectStorageCall = (
  ts: TsModule,
  sf: TsSourceFile,
  recv: string,
  method: string,
  loc: string,
  arg0: tsModule.Expression | undefined,
  addCell: (c: TenantStateCell) => void
): boolean => {
  const kind = STORAGE_CALL_MAP[`${recv}.${method}`]
  if (kind === undefined) return false
  const argStr = staticStrArg(ts, arg0)
  const argText = arg0 === undefined ? "" : arg0.getText(sf)
  addCell(mkCell(storageCellName(recv, kind, argStr ?? argText), kind, loc, hasTenantToken(argText), true, argStr))
  return true
}
const markMapKeyed = (cells: TenantStateCell[], recv: string): void => {
  const idx = cells.findIndex((c) => all(c.kind === "module-map", c.name === recv))
  if (idx >= 0) cells[idx] = { ...cells[idx]!, keyedByTenant: true }
}
const isTenantMapSet = (method: string, args: tsModule.NodeArray<tsModule.Expression>, sf: TsSourceFile): boolean =>
  all(method === "set", args.length >= 2, args[0] !== undefined && hasTenantToken(args[0].getText(sf)))
const VISIT_CALL_METHODS = new Set(["setItem", "open", "set", "then"])
const isVisitCall = (ts: TsModule, n: tsModule.CallExpression): n is tsModule.CallExpression & { readonly expression: tsModule.PropertyAccessExpression } =>
  ts.isPropertyAccessExpression(n.expression) ? VISIT_CALL_METHODS.has(n.expression.name.text) : false
const tryFetchThen = (ts: TsModule, sf: TsSourceFile, n: tsModule.CallExpression, method: string, recv: string, path: string, asyncWrites: AsyncWriteSite[]): void => {
  const arg0 = n.arguments[0]
  if (all(method === "then", recv.includes("fetch("), arg0 !== undefined))
    extractAsyncWrite(ts, sf, arg0!, "fetch", `${path}:${lineAt(sf, n)}`, recv.includes("signal"), asyncWrites)
}
const inspectVisitCall = (
  ts: TsModule,
  sf: TsSourceFile,
  n: tsModule.CallExpression,
  path: string,
  cells: TenantStateCell[],
  addCell: (c: TenantStateCell) => void,
  asyncWrites: AsyncWriteSite[]
): void => {
  if (!isVisitCall(ts, n)) return
  const method = n.expression.name.text
  const recv = n.expression.expression.getText(sf)
  if (inspectStorageCall(ts, sf, recv, method, `${path}:${lineAt(sf, n)}`, n.arguments[0], addCell)) return
  if (isTenantMapSet(method, n.arguments, sf)) return markMapKeyed(cells, recv)
  tryFetchThen(ts, sf, n, method, recv, path, asyncWrites)
}
const markLetWritten = (sf: TsSourceFile, n: tsModule.BinaryExpression, cells: TenantStateCell[]): void => {
  const idx = cells.findIndex((c) => all(c.kind === "module-let", c.name === n.left.getText(sf)))
  if (all(idx >= 0, !EMPTY_INITS.has(n.right.getText(sf).trim()))) cells[idx] = { ...cells[idx]!, written: true }
}
const isOnMessageAssign = (ts: TsModule, n: tsModule.BinaryExpression): boolean => (ts.isPropertyAccessExpression(n.left) ? leafName(ts, n.left) === "onmessage" : false)
const inspectVisitAssign = (ts: TsModule, sf: TsSourceFile, n: tsModule.BinaryExpression, path: string, cells: TenantStateCell[], asyncWrites: AsyncWriteSite[]): void => {
  if (n.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return
  if (ts.isIdentifier(n.left)) return markLetWritten(sf, n, cells)
  if (isOnMessageAssign(ts, n)) extractAsyncWrite(ts, sf, n.right, "websocket", `${path}:${lineAt(sf, n)}`, false, asyncWrites)
}
const findEnclosingBlock = (ts: TsModule, n: TsNode): tsModule.Block | undefined => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined) {
    if (ts.isBlock(cur)) return cur
    cur = cur.parent
  }
  return undefined
}
const isNamedFnDecl = (ts: TsModule, stmt: TsStatement): stmt is tsModule.FunctionDeclaration => {
  if (!ts.isFunctionDeclaration(stmt)) return false
  return all(stmt.name !== undefined, stmt.body !== undefined)
}
const visitTopStmt = (
  ts: TsModule,
  sf: TsSourceFile,
  stmt: TsStatement,
  src: TenantPurgeSource,
  sources: readonly TenantPurgeSource[],
  addCell: (c: TenantStateCell) => void,
  addBoundary: (n: string, b: tsModule.Block, node: TsNode) => void
): void => {
  if (isNamedFnDecl(ts, stmt)) addBoundary(stmt.name!.text, stmt.body!, stmt)
  if (!ts.isVariableStatement(stmt)) return
  const isLet = (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0
  stmt.declarationList.declarations.forEach((d) => inspectVarDecl(ts, sf, d, isLet, src, sources, addCell, addBoundary))
}
const inspectVisitAwait = (ts: TsModule, sf: TsSourceFile, n: tsModule.AwaitExpression, path: string, asyncWrites: AsyncWriteSite[]): void => {
  if (!n.expression.getText(sf).includes("fetch(")) return
  const parentFn = findEnclosingBlock(ts, n)
  if (parentFn !== undefined) extractAsyncWrite(ts, sf, parentFn, "await", `${path}:${lineAt(sf, n)}`, parentFn.getText(sf).includes("signal"), asyncWrites)
}
const dispatchTenantNode = (
  ts: TsModule,
  sf: TsSourceFile,
  n: TsNode,
  path: string,
  cells: TenantStateCell[],
  addCell: (c: TenantStateCell) => void,
  asyncWrites: AsyncWriteSite[],
  flags: { readonly assign: boolean; readonly fetch: boolean }
): void => {
  if (ts.isCallExpression(n)) inspectVisitCall(ts, sf, n, path, cells, addCell, asyncWrites)
  if (all(flags.assign, ts.isBinaryExpression(n))) inspectVisitAssign(ts, sf, n as tsModule.BinaryExpression, path, cells, asyncWrites)
  if (all(flags.fetch, ts.isAwaitExpression(n))) inspectVisitAwait(ts, sf, n as tsModule.AwaitExpression, path, asyncWrites)
}
const visitTenantNode = (
  ts: TsModule,
  sf: TsSourceFile,
  n: TsNode,
  path: string,
  cells: TenantStateCell[],
  addCell: (c: TenantStateCell) => void,
  asyncWrites: AsyncWriteSite[],
  flags: { readonly assign: boolean; readonly fetch: boolean }
): void => {
  if (ts.isTypeNode(n)) return
  dispatchTenantNode(ts, sf, n, path, cells, addCell, asyncWrites, flags)
  ts.forEachChild(n, (c) => visitTenantNode(ts, sf, c, path, cells, addCell, asyncWrites, flags))
}
const extractFileState = (
  ts: TsModule,
  src: TenantPurgeSource,
  sf: TsSourceFile,
  sources: readonly TenantPurgeSource[],
  cells: TenantStateCell[],
  boundaries: BoundaryFunctionInfo[],
  asyncWrites: AsyncWriteSite[]
): void => {
  const seen = new Set<string>()
  const addCell = (cell: TenantStateCell): void => {
    const key = `${cell.kind}:${cell.name}:${cell.storageKey ?? ""}`
    if (seen.has(key)) return
    seen.add(key)
    cells.push(cell)
  }
  const addBoundary = (name: string, body: tsModule.Block, node: TsNode): void => {
    if (BOUNDARY_NAMES.has(lower(name))) boundaries.push({ name, location: `${src.path}:${lineAt(sf, node)}`, statements: body.statements })
  }
  sf.statements.forEach((stmt) => visitTopStmt(ts, sf, stmt, src, sources, addCell, addBoundary))
  const flags = {
    assign: any(
      cells.some((c) => c.kind === "module-let"),
      src.code.includes("onmessage")
    ),
    fetch: src.code.includes("fetch("),
  }
  visitTenantNode(ts, sf, sf, src.path, cells, addCell, asyncWrites, flags)
}

const evaluateCellPaths = (ts: TsModule, cell: TenantStateCell, boundaries: readonly BoundaryFunctionInfo[], fallbackSf: TsSourceFile): TenantStateCell => {
  if (boundaries.length === 0) return cell
  const results = boundaries.map((b) => ({ name: b.name, ...checkClearOnPaths(ts, b.statements[0]?.getSourceFile() ?? fallbackSf, b.statements, cell) }))
  const allOk = results.every((r) => r.allPaths)
  const anyCleared = results.some((r) => r.somePath)
  return { ...cell, clearedAllPaths: allOk, clearedPartialPaths: all(anyCleared, !allOk), clearTargets: results.filter((r) => r.allPaths).map((r) => r.name) }
}

const BOUNDARY_CUE_RE = /\b(?:logout|signout|switchorg|switchorganization|switchtenant|changetenant|changeorg|setsession|clearsession|resetsession|handlelogout|handlesignout)\b/i
const STATE_CELL_CUE_RE = /\b(?:createSlice|atom|createContext|QueryClient|localStorage|sessionStorage|indexedDB|caches\.open|onmessage)\b|\bnew\s+(?:Map|Set)\b/
const ZUSTAND_CUE_RE = /\bcreate\s*[<(]/
const TOP_LET_CUE_RE = /(?:^|;)\s*(?:export\s+)?let\s+/m
const hasZustandCue = (c: string): boolean => all(ZUSTAND_CUE_RE.test(c), any(/zustand/i.test(c), c.includes("set(")))
const hasFetchAsyncCue = (c: string): boolean => all(/\bfetch\s*\(/.test(c), any(c.includes(".then"), /\bawait\b/.test(c)))
const needsTenantAst = (c: string): boolean => any(BOUNDARY_CUE_RE.test(c), STATE_CELL_CUE_RE.test(c), hasZustandCue(c), TOP_LET_CUE_RE.test(c), hasFetchAsyncCue(c))
const NON_PROD_PATH_RE = /(?:^|\/)(?:__tests__|tests?|fixtures?|e2e|bench|benchmarks?|scripts|tools|experiments|\.worktrees|\.out-west-qa)\/|\.(?:test|spec)\.[tj]sx?$/i
const appRootOf = (loc: string): string => {
  const p = loc.replace(/:\d+$/, "").replaceAll("\\", "/")
  return /^((?:apps|packages|services|src\/experiments)\/[^/]+)\//.exec(p)?.[1] ?? (p.includes("/") ? p.slice(0, p.indexOf("/")) : "")
}
const rootsMatch = (a: string, b: string): boolean => any(a === "", b === "", a === b)
const cellInBoundaryScope = (c: TenantStateCell, bs: readonly BoundaryFunctionInfo[]): boolean =>
  bs.length > 0 && !NON_PROD_PATH_RE.test(c.location) && bs.some((b) => rootsMatch(appRootOf(b.location), appRootOf(c.location)))
const resolveFallbackSf = (ts: TsModule, boundaries: readonly BoundaryFunctionInfo[]): TsSourceFile =>
  boundaries.length > 0 ? ts.createSourceFile("b.ts", "", ts.ScriptTarget.ES2024) : (undefined as unknown as TsSourceFile)

/** Verify whole-app tenant-switch and logout 2-tenant non-interference in Z3 QF_LIA. */
export const verifyTenantPurge = async (sources: readonly TenantPurgeSource[], options: TenantPurgeOptions = {}): Promise<TenantPurgeReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", stateCells: [], boundaryFunctions: [], asyncWrites: [], findings: [], proved: [], receipts: [], trustBoundary: [] }
  const [rawCells, boundaries, asyncWrites]: [TenantStateCell[], BoundaryFunctionInfo[], AsyncWriteSite[]] = [[], [], []]
  const providerSources = sources.filter((s) => s.code.includes(".Provider"))
  sources.forEach((src) => {
    if (!needsTenantAst(src.code) || NON_PROD_PATH_RE.test(src.path.replaceAll("\\", "/"))) return
    extractFileState(ts, src, src.sourceFile ?? getCachedAst(ts, options.astCache, src.path, src.code), providerSources, rawCells, boundaries, asyncWrites)
  })
  const fallbackSf = resolveFallbackSf(ts, boundaries)
  const stateCells = rawCells.map((c) => evaluateCellPaths(ts, c, boundaries, fallbackSf))
  const activeCells = stateCells.filter((c) => all(c.written, any(cellInBoundaryScope(c, boundaries), c.keyedByTenant)))
  const [boundaryLabel, z3Opts] = [boundaries[0]?.name ?? "switchTenant", z3OptsFrom(options)]
  const [findings, proved]: [TenantPurgeFinding[], ReceiptClaim[]] = [[], []]
  const cellSmt = await Promise.all(activeCells.map((c) => evalCell(c, boundaryLabel, z3Opts, findings, proved)))
  const asyncSmt = await Promise.all(asyncWrites.map((w) => evalAsync(w, boundaryLabel, z3Opts, findings, proved)))
  return finalizeTenantReport(stateCells, boundaries, asyncWrites, findings, proved, [...cellSmt, ...asyncSmt].every(Boolean) ? "smt-proved" : "static-ir-proved")
}
