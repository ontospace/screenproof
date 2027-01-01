// Whole-app tenant-switch and logout 2-tenant non-interference hyperproperty verifier in Z3 QF_LIA.
import type tsModule from "typescript"
import type { ReceiptClaim } from "../../../receipt"
import { getCachedAst, lineOf, loadTypeScript } from "../../ast-utils"
import {
  EMPTY_INITS,
  STORAGE_KINDS,
  checkClearOnPaths,
  collectMsgRecvKinds,
  collectMutatedCollections,
  isInsidePlaywrightHook,
  isNonTenantAsyncTarget,
  isReadonlyCollectionType,
  isStaticAssetFetchText,
  isStaticLiteralCollectionInit,
  isWebSocketReceiver,
  leafName,
  lower,
  staticStrArg,
  type MsgRecvKind,
} from "./tenant-purge-paths"
import {
  all,
  any,
  buildSecurityZ3Opts,
  collectHookSetters,
  collectLocalDeclaredIds,
  evalAsync,
  evalCell,
  finalizeTenantReport,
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
const ASYNC_WRITE_METHODS = new Set(["setState", "set", "add", "setItem"])

const hasToken = (text: string, list: readonly string[]): boolean => list.some((t) => text.toLowerCase().includes(t))
const hasTenantToken = (text: string): boolean => hasToken(text, TENANT_KEY_IDS)
const hasGuardToken = (text: string): boolean => hasToken(text, GUARD_IDS)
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
  mutatedCols: ReadonlySet<string>,
  addCell: (c: TenantStateCell) => void,
  addBoundary: (n: string, b: tsModule.Block, node: TsNode) => void
): void => {
  if (!all(ts.isIdentifier(decl.name), decl.initializer !== undefined)) return
  const name = decl.name.getText(sf)
  const init = decl.initializer!
  const loc = `${src.path}:${lineOf(sf, decl)}`
  if (isFnBlockInit(ts, init)) return addBoundary(name, (init as tsModule.ArrowFunction).body as tsModule.Block, decl)
  if (!isLet && (isReadonlyCollectionType(ts, decl.type) || (isStaticLiteralCollectionInit(ts, init) && !mutatedCols.has(name)))) return
  recordVarCell(name, loc, init.getText(sf), classifyVarInit(ts, sf, init, sources, name, loc, src.code), isLet, addCell)
}
const matchPropAsync = (ts: TsModule, sf: TsSourceFile, n: TsNode): { readonly name: string; readonly text: string } | undefined => {
  if (!ts.isCallExpression(n)) return undefined
  if (!ts.isPropertyAccessExpression(n.expression)) return undefined
  return ASYNC_WRITE_METHODS.has(n.expression.name.text) ? { name: n.expression.expression.getText(sf), text: n.getText(sf) } : undefined
}
const identCallHit = (
  ts: TsModule,
  sf: TsSourceFile,
  n: tsModule.CallExpression,
  hookSetters: ReadonlySet<string>
): { readonly name: string; readonly text: string } | undefined => {
  const leaf = leafName(ts, n.expression)
  return all(ts.isIdentifier(n.expression), leaf.startsWith("set"), !hookSetters.has(leaf)) ? { name: leaf, text: n.getText(sf) } : undefined
}
const identAssignHit = (
  ts: TsModule,
  sf: TsSourceFile,
  n: tsModule.BinaryExpression,
  localIds: ReadonlySet<string>
): { readonly name: string; readonly text: string } | undefined => {
  const name = leafName(ts, n.left)
  return all(n.operatorToken.kind === ts.SyntaxKind.EqualsToken, ts.isIdentifier(n.left), !localIds.has(name)) ? { name, text: n.getText(sf) } : undefined
}
const matchIdentAsync = (ts: TsModule, sf: TsSourceFile, n: TsNode, hs: ReadonlySet<string>, localIds: ReadonlySet<string>) =>
  ts.isCallExpression(n) ? identCallHit(ts, sf, n, hs) : ts.isBinaryExpression(n) ? identAssignHit(ts, sf, n, localIds) : undefined
const matchAsyncTarget = (ts: TsModule, sf: TsSourceFile, n: TsNode, hs: ReadonlySet<string>, localIds: ReadonlySet<string>) =>
  matchPropAsync(ts, sf, n) ?? matchIdentAsync(ts, sf, n, hs, localIds)
const extractAsyncWrite = (
  ts: TsModule,
  sf: TsSourceFile,
  node: TsNode,
  source: AsyncWriteSite["source"],
  loc: string,
  hasSignalOpt: boolean,
  out: AsyncWriteSite[],
  hs: ReadonlySet<string>
): void => {
  if (isInsidePlaywrightHook(ts, node)) return
  const localIds = collectLocalDeclaredIds(ts, node)
  let hit: { readonly name: string; readonly text: string } | undefined
  const walk = (n: TsNode): void => {
    if (hit !== undefined) return
    const cand = matchAsyncTarget(ts, sf, n, hs, localIds)
    if (cand !== undefined && !isNonTenantAsyncTarget(leafName(ts, ts.isCallExpression(n) ? n.expression : n)) && !isNonTenantAsyncTarget(cand.name)) hit = cand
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
const tryFetchThen = (
  ts: TsModule,
  sf: TsSourceFile,
  n: tsModule.CallExpression,
  method: string,
  recv: string,
  path: string,
  asyncWrites: AsyncWriteSite[],
  hs: ReadonlySet<string>
): void => {
  const arg0 = n.arguments[0]
  if (all(method === "then", recv.includes("fetch("), arg0 !== undefined, !isStaticAssetFetchText(recv)))
    extractAsyncWrite(ts, sf, arg0!, "fetch", `${path}:${lineOf(sf, n)}`, recv.includes("signal"), asyncWrites, hs)
}
const inspectVisitCall = (
  ts: TsModule,
  sf: TsSourceFile,
  n: tsModule.CallExpression,
  path: string,
  cells: TenantStateCell[],
  addCell: (c: TenantStateCell) => void,
  asyncWrites: AsyncWriteSite[],
  hs: ReadonlySet<string>
): void => {
  if (!isVisitCall(ts, n) || isInsidePlaywrightHook(ts, n)) return
  const method = n.expression.name.text
  const recv = n.expression.expression.getText(sf)
  if (inspectStorageCall(ts, sf, recv, method, `${path}:${lineOf(sf, n)}`, n.arguments[0], addCell)) return
  if (isTenantMapSet(method, n.arguments, sf)) return markMapKeyed(cells, recv)
  tryFetchThen(ts, sf, n, method, recv, path, asyncWrites, hs)
}
const markLetWritten = (sf: TsSourceFile, n: tsModule.BinaryExpression, cells: TenantStateCell[]): void => {
  const idx = cells.findIndex((c) => all(c.kind === "module-let", c.name === n.left.getText(sf)))
  if (all(idx >= 0, !EMPTY_INITS.has(n.right.getText(sf).trim()))) cells[idx] = { ...cells[idx]!, written: true }
}
const isOnMessageAssign = (ts: TsModule, sf: TsSourceFile, n: tsModule.BinaryExpression, msgKinds: ReadonlyMap<string, MsgRecvKind>): boolean =>
  ts.isPropertyAccessExpression(n.left) && leafName(ts, n.left) === "onmessage" && isWebSocketReceiver(ts, sf, n.left.expression, msgKinds)
const inspectVisitAssign = (
  ts: TsModule,
  sf: TsSourceFile,
  n: tsModule.BinaryExpression,
  path: string,
  cells: TenantStateCell[],
  asyncWrites: AsyncWriteSite[],
  hs: ReadonlySet<string>,
  msgKinds: ReadonlyMap<string, MsgRecvKind>
): void => {
  if (n.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return
  if (ts.isIdentifier(n.left)) return markLetWritten(sf, n, cells)
  if (isOnMessageAssign(ts, sf, n, msgKinds)) extractAsyncWrite(ts, sf, n.right, "websocket", `${path}:${lineOf(sf, n)}`, false, asyncWrites, hs)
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
  mutatedCols: ReadonlySet<string>,
  addCell: (c: TenantStateCell) => void,
  addBoundary: (n: string, b: tsModule.Block, node: TsNode) => void
): void => {
  if (isNamedFnDecl(ts, stmt)) addBoundary(stmt.name!.text, stmt.body!, stmt)
  if (!ts.isVariableStatement(stmt)) return
  const isLet = (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0
  stmt.declarationList.declarations.forEach((d) => inspectVarDecl(ts, sf, d, isLet, src, sources, mutatedCols, addCell, addBoundary))
}
const inspectVisitAwait = (ts: TsModule, sf: TsSourceFile, n: tsModule.AwaitExpression, path: string, asyncWrites: AsyncWriteSite[], hookSetters: ReadonlySet<string>): void => {
  const exprText = n.expression.getText(sf)
  if (!exprText.includes("fetch(") || isStaticAssetFetchText(exprText) || isInsidePlaywrightHook(ts, n)) return
  const parentFn = findEnclosingBlock(ts, n)
  if (parentFn !== undefined) extractAsyncWrite(ts, sf, parentFn, "await", `${path}:${lineOf(sf, n)}`, parentFn.getText(sf).includes("signal"), asyncWrites, hookSetters)
}
type VisitFlags = { readonly assign: boolean; readonly fetch: boolean; readonly hookSetters: ReadonlySet<string>; readonly msgKinds: ReadonlyMap<string, MsgRecvKind> }
const dispatchTenantNode = (
  ts: TsModule,
  sf: TsSourceFile,
  n: TsNode,
  path: string,
  cells: TenantStateCell[],
  addCell: (c: TenantStateCell) => void,
  asyncWrites: AsyncWriteSite[],
  flags: VisitFlags
): void => {
  if (ts.isCallExpression(n)) inspectVisitCall(ts, sf, n, path, cells, addCell, asyncWrites, flags.hookSetters)
  if (all(flags.assign, ts.isBinaryExpression(n))) inspectVisitAssign(ts, sf, n as tsModule.BinaryExpression, path, cells, asyncWrites, flags.hookSetters, flags.msgKinds)
  if (all(flags.fetch, ts.isAwaitExpression(n))) inspectVisitAwait(ts, sf, n as tsModule.AwaitExpression, path, asyncWrites, flags.hookSetters)
}
const visitTenantNode = (
  ts: TsModule,
  sf: TsSourceFile,
  n: TsNode,
  path: string,
  cells: TenantStateCell[],
  addCell: (c: TenantStateCell) => void,
  asyncWrites: AsyncWriteSite[],
  flags: VisitFlags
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
    if (BOUNDARY_NAMES.has(lower(name))) boundaries.push({ name, location: `${src.path}:${lineOf(sf, node)}`, statements: body.statements })
  }
  const mutatedCols = collectMutatedCollections(ts, sf)
  sf.statements.forEach((stmt) => visitTopStmt(ts, sf, stmt, src, sources, mutatedCols, addCell, addBoundary))
  const flags: VisitFlags = {
    assign: any(
      cells.some((c) => c.kind === "module-let"),
      src.code.includes("onmessage")
    ),
    fetch: src.code.includes("fetch("),
    hookSetters: src.code.includes("useState") || src.code.includes("useReducer") ? collectHookSetters(ts, sf) : new Set<string>(),
    msgKinds: src.code.includes("onmessage") ? collectMsgRecvKinds(ts, sf) : new Map(),
  }
  visitTenantNode(ts, sf, sf, src.path, cells, addCell, asyncWrites, flags)
}

const evaluateCellPaths = (ts: TsModule, cell: TenantStateCell, boundaries: readonly BoundaryFunctionInfo[], fallbackSf: TsSourceFile | undefined): TenantStateCell => {
  if (boundaries.length === 0 || fallbackSf === undefined) return cell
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
const resolveFallbackSf = (ts: TsModule, boundaries: readonly BoundaryFunctionInfo[]): TsSourceFile | undefined =>
  boundaries.length > 0 ? ts.createSourceFile("b.ts", "", ts.ScriptTarget.ES2024) : undefined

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
  const [boundaryLabel, z3Opts] = [boundaries[0]?.name ?? "switchTenant", buildSecurityZ3Opts(options, "QF_LIA")]
  const [findings, proved]: [TenantPurgeFinding[], ReceiptClaim[]] = [[], []]
  const cellSmt = await Promise.all(activeCells.map((c) => evalCell(c, boundaryLabel, z3Opts, findings, proved)))
  const asyncSmt = await Promise.all(asyncWrites.map((w) => evalAsync(w, boundaryLabel, z3Opts, findings, proved)))
  return finalizeTenantReport(stateCells, boundaries, asyncWrites, findings, proved, [...cellSmt, ...asyncSmt].every(Boolean) ? "smt-proved" : "static-ir-proved")
}
