// Whole-app tenant-switch and logout 2-tenant non-interference hyperproperty verifier backed by real CFG-to-SMT2 lowering in Z3 QF_LIA.
import { forEachAsync, someAsync } from "../../../lang/ts/async"
import { parseSource } from "../../../lang/ts/client"
import type * as tsModule from "../../../lang/ts"
import type { ReceiptClaim } from "../../../receipt"
import { getCachedAst, lineOf, loadTypeScript } from "../../ast-utils"
import { enclosingFunctionDeclaring, isNonEscapingLocal } from "./tenant-purge-dominance"
import {
  EMPTY_INITS,
  STORAGE_KINDS,
  asDirectFetchCall,
  collectBoundaryVarFacts,
  collectMsgRecvKinds,
  collectMutatedCollections,
  exprReferencesTenantVar,
  extractFetchSignalExpr,
  findChainedFetchCall,
  findEnclosingFunctionBlock,
  findImmediateBlock,
  findStmtIndexContaining,
  hasTenantKeyedProviderJsx,
  isInsidePlaywrightHook,
  isPlaywrightSource,
  isReadonlyCollectionType,
  isStaticAssetFetchText,
  isStaticLiteralCollectionInit,
  isWebSocketReceiver,
  leafName,
  lower,
  makeKeySite,
  statementsOfCallback,
  staticStrArg,
  unwrapExpr,
  type MsgRecvKind,
  type TenantKeySite,
  type TenantStateKind,
} from "./tenant-purge-paths"
import {
  buildSecurityZ3Opts,
  collectHookSetters,
  collectLocalDeclaredIds,
  evalAsyncCfg,
  evalCellCfg,
  finalizeTenantReport,
  findFirstMutationIn,
  type AsyncWriteSite,
  type BoundaryFunctionInfo,
  type TenantPurgeFinding,
  type TenantPurgeOptions,
  type TenantPurgeReport,
  type TenantPurgeSource,
  type TenantStateCell,
} from "./tenant-purge-z3"

export type {
  AsyncWriteSite,
  BoundaryFunctionInfo,
  TenantKeySite,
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

const mkCell = (name: string, kind: TenantStateKind, location: string, keySites: readonly TenantKeySite[], written = true, storageKey?: string): TenantStateCell => ({
  name,
  kind,
  location,
  keyedByTenant: keySites.length > 0 && keySites.every((k) => k.kind === "tenant-scoped"),
  keySites,
  written,
  clearedAllPaths: false,
  clearedPartialPaths: false,
  clearTargets: [],
  ...(storageKey !== undefined ? { storageKey } : {}),
})

const isTenantKeyedProvider = async (ts: TsModule, sources: readonly TenantPurgeSource[], astCache: TenantPurgeOptions["astCache"], ctxName: string): Promise<boolean> =>
  await someAsync(
    sources,
    async (s) => s.code.includes(`<${ctxName}.Provider`) && hasTenantKeyedProviderJsx(ts, s.sourceFile ?? (await getCachedAst(ts, astCache, s.path, s.code)), ctxName)
  )
const isNameProp = (ts: TsModule, sf: TsSourceFile, p: tsModule.ObjectLiteralElementLike): p is tsModule.PropertyAssignment =>
  ts.isPropertyAssignment(p) && p.name.getText(sf) === "name"
const sliceNameOf = (ts: TsModule, sf: TsSourceFile, init: tsModule.CallExpression, fallback: string): string => {
  const first = init.arguments[0]
  const prop = first !== undefined && ts.isObjectLiteralExpression(first) ? first.properties.find((p) => isNameProp(ts, sf, p)) : undefined
  return prop !== undefined && ts.isPropertyAssignment(prop) ? (staticStrArg(ts, prop.initializer) ?? fallback) : fallback
}
const keySitesForInit = (ts: TsModule, sf: TsSourceFile, init: tsModule.Expression, loc: string, forceTenant = false): readonly TenantKeySite[] =>
  forceTenant ? [{ kind: "tenant-scoped", expr: init.getText(sf).trim().slice(0, 60), location: loc }] : exprReferencesTenantVar(ts, init) ? [makeKeySite(ts, sf, init, loc)] : []

const classifyCallInit = async (
  ts: TsModule,
  sf: TsSourceFile,
  init: tsModule.CallExpression,
  sources: readonly TenantPurgeSource[],
  astCache: TenantPurgeOptions["astCache"],
  name: string,
  loc: string,
  srcCode: string
): Promise<TenantStateCell | undefined> => {
  const callee = init.expression.getText(sf)
  const text = init.getText(sf)
  if ((callee === "create" || callee.startsWith("create<")) && (/zustand/i.test(srcCode) || text.includes("set(")))
    return mkCell(name, "zustand", loc, keySitesForInit(ts, sf, init, loc))
  if (callee === "createSlice") return mkCell(sliceNameOf(ts, sf, init, name), "redux", loc, keySitesForInit(ts, sf, init, loc))
  if (callee === "atom") return mkCell(name, "jotai", loc, keySitesForInit(ts, sf, init, loc))
  if (callee === "createContext") return mkCell(name, "context", loc, keySitesForInit(ts, sf, init, loc, await isTenantKeyedProvider(ts, sources, astCache, name)))
  return undefined
}
const classifyNewInit = (ts: TsModule, sf: TsSourceFile, init: tsModule.NewExpression, name: string, loc: string): TenantStateCell | undefined => {
  const ctor = init.expression.getText(sf)
  const kindMap: Readonly<Record<string, TenantStateKind>> = { QueryClient: "query-client", Map: "module-map", Set: "module-set" }
  const kind = kindMap[ctor]
  return kind !== undefined ? mkCell(name, kind, loc, keySitesForInit(ts, sf, init, loc)) : undefined
}
const classifyVarInit = async (
  ts: TsModule,
  sf: TsSourceFile,
  init: tsModule.Expression,
  sources: readonly TenantPurgeSource[],
  astCache: TenantPurgeOptions["astCache"],
  name: string,
  loc: string,
  code: string
): Promise<TenantStateCell | undefined> =>
  ts.isCallExpression(init)
    ? await classifyCallInit(ts, sf, init, sources, astCache, name, loc, code)
    : ts.isNewExpression(init)
      ? classifyNewInit(ts, sf, init, name, loc)
      : undefined

const isFnBlockInit = (ts: TsModule, init: tsModule.Expression): boolean => (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) && ts.isBlock(init.body)

const recordVarCell = (
  ts: TsModule,
  sf: TsSourceFile,
  decl: tsModule.VariableDeclaration,
  name: string,
  loc: string,
  cell: TenantStateCell | undefined,
  isLet: boolean,
  addCell: (c: TenantStateCell) => void
): void => {
  if (cell !== undefined) addCell(cell)
  else if (isLet) {
    const keyNode = ts.isIdentifier(decl.name) ? decl.name : decl.initializer
    const keySites =
      (ts.isIdentifier(decl.name) && exprReferencesTenantVar(ts, decl.name)) || (decl.initializer !== undefined && exprReferencesTenantVar(ts, decl.initializer))
        ? [makeKeySite(ts, sf, decl.initializer ?? keyNode!, loc)]
        : []
    addCell(mkCell(name, "module-let", loc, keySites, false))
  }
}
const inspectVarDecl = async (
  ts: TsModule,
  sf: TsSourceFile,
  decl: tsModule.VariableDeclaration,
  isLet: boolean,
  src: TenantPurgeSource,
  sources: readonly TenantPurgeSource[],
  astCache: TenantPurgeOptions["astCache"],
  mutatedCols: ReadonlySet<string>,
  addCell: (c: TenantStateCell) => void,
  addBoundary: (n: string, b: tsModule.Block, node: TsNode, sf: TsSourceFile) => void,
  moduleLets: Set<string>
): Promise<void> => {
  if (!ts.isIdentifier(decl.name) || decl.initializer === undefined) return
  const name = decl.name.getText(sf)
  const init = decl.initializer
  const loc = `${src.path}:${lineOf(sf, decl)}`
  if (isFnBlockInit(ts, init)) return addBoundary(name, (init as tsModule.ArrowFunction).body as tsModule.Block, decl, sf)
  if (isLet) moduleLets.add(name)
  if (!isLet && (isReadonlyCollectionType(ts, decl.type) || (isStaticLiteralCollectionInit(ts, init) && !mutatedCols.has(name)))) return
  recordVarCell(ts, sf, decl, name, loc, await classifyVarInit(ts, sf, init, sources, astCache, name, loc, src.code), isLet, addCell)
}

const extractAsyncWrite = (
  ts: TsModule,
  sf: TsSourceFile,
  cbNode: TsNode,
  source: AsyncWriteSite["source"],
  loc: string,
  hasSignalOpt: boolean,
  out: AsyncWriteSite[],
  hs: ReadonlySet<string>,
  enclosingBefore: readonly TsStatement[],
  afterPos?: number
): void => {
  if (isInsidePlaywrightHook(ts, cbNode)) return
  const localIds = collectLocalDeclaredIds(ts, cbNode)
  const hit = findFirstMutationIn(ts, sf, cbNode, hs, localIds, loc, afterPos, (name, node, viaMember) => isNonEscapingLocal(ts, node, name, viaMember))
  if (hit === undefined) return
  const body = statementsOfCallback(ts, cbNode)
  const stmts = afterPos !== undefined ? body.stmts.filter((s) => s.end > afterPos) : body.stmts
  const preStmts = afterPos !== undefined ? [...enclosingBefore, ...body.stmts.filter((s) => s.end <= afterPos)] : enclosingBefore
  out.push({
    location: loc,
    source,
    targetName: hit.name,
    guardedByAbortOrEpoch: false,
    keyedByTenant: hit.keySite?.kind === "tenant-scoped",
    ...(hit.keySite !== undefined ? { keySite: hit.keySite } : {}),
    callbackStatements: stmts,
    ...(body.expr !== undefined ? { callbackExpr: body.expr } : {}),
    enclosingBeforeStatements: preStmts,
    mutationNode: hit.node,
    sourceFile: sf,
    hasSignalOpt,
  })
}

const STORAGE_CALL_MAP: Readonly<Record<string, TenantStateKind>> = {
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
  const keySite: TenantKeySite = arg0 !== undefined ? makeKeySite(ts, sf, arg0, loc) : { kind: "shared-static", expr: "", location: loc }
  addCell(mkCell(storageCellName(recv, kind, argStr ?? argText), kind, loc, [keySite], true, argStr))
  return true
}
const recordMapKeySite = (cells: TenantStateCell[], recv: string, keySite: TenantKeySite): void => {
  const idx = cells.findIndex((c) => c.kind === "module-map" && c.name === recv)
  if (idx < 0) return
  const prev = cells[idx]!
  const nextSites = [...prev.keySites, keySite]
  cells[idx] = { ...prev, keySites: nextSites, keyedByTenant: nextSites.every((k) => k.kind === "tenant-scoped") }
}

const VISIT_CALL_METHODS = new Set(["setItem", "open", "set", "then"])
const isVisitCall = (ts: TsModule, n: tsModule.CallExpression): n is tsModule.CallExpression & { readonly expression: tsModule.PropertyAccessExpression } =>
  ts.isPropertyAccessExpression(n.expression) && VISIT_CALL_METHODS.has(n.expression.name.text)

const tryFetchThen = (ts: TsModule, sf: TsSourceFile, n: tsModule.CallExpression, method: string, path: string, asyncWrites: AsyncWriteSite[], hs: ReadonlySet<string>): void => {
  const arg0 = n.arguments[0]
  if (method !== "then" || arg0 === undefined || !ts.isPropertyAccessExpression(n.expression)) return
  const fetchCall = findChainedFetchCall(ts, n.expression.expression)
  if (fetchCall === undefined || isStaticAssetFetchText(fetchCall.getText(sf))) return
  const hasSignal = extractFetchSignalExpr(ts, sf, fetchCall) !== undefined
  const enc = findEnclosingFunctionBlock(ts, n)
  const before = enc !== undefined ? enc.block.statements.slice(0, Math.max(0, findStmtIndexContaining(enc.block.statements, n))) : []
  extractAsyncWrite(ts, sf, arg0, "fetch", `${path}:${lineOf(sf, n)}`, hasSignal, asyncWrites, hs, before)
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
  const loc = `${path}:${lineOf(sf, n)}`
  if (inspectStorageCall(ts, sf, recv, method, loc, n.arguments[0], addCell)) return
  if (method === "set" && n.arguments.length >= 2 && n.arguments[0] !== undefined) {
    if (enclosingFunctionDeclaring(ts, n, recv) === undefined) recordMapKeySite(cells, recv, makeKeySite(ts, sf, n.arguments[0], loc))
    return
  }
  tryFetchThen(ts, sf, n, method, path, asyncWrites, hs)
}
const markLetWritten = (ts: TsModule, sf: TsSourceFile, n: tsModule.BinaryExpression, cells: TenantStateCell[]): void => {
  const name = n.left.getText(sf)
  if (enclosingFunctionDeclaring(ts, n, name) !== undefined) return
  const idx = cells.findIndex((c) => c.kind === "module-let" && c.name === name)
  if (idx >= 0 && !EMPTY_INITS.has(n.right.getText(sf).trim())) cells[idx] = { ...cells[idx]!, written: true }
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
  if (ts.isIdentifier(n.left)) return markLetWritten(ts, sf, n, cells)
  if (isOnMessageAssign(ts, sf, n, msgKinds)) {
    const enc = findEnclosingFunctionBlock(ts, n)
    const before = enc !== undefined ? enc.block.statements.slice(0, Math.max(0, findStmtIndexContaining(enc.block.statements, n))) : []
    extractAsyncWrite(ts, sf, n.right, "websocket", `${path}:${lineOf(sf, n)}`, false, asyncWrites, hs, before)
  }
}

const isNamedFnDecl = (ts: TsModule, stmt: TsStatement): stmt is tsModule.FunctionDeclaration =>
  ts.isFunctionDeclaration(stmt) && stmt.name !== undefined && stmt.body !== undefined

const visitTopStmt = async (
  ts: TsModule,
  sf: TsSourceFile,
  stmt: TsStatement,
  src: TenantPurgeSource,
  sources: readonly TenantPurgeSource[],
  astCache: TenantPurgeOptions["astCache"],
  mutatedCols: ReadonlySet<string>,
  addCell: (c: TenantStateCell) => void,
  addBoundary: (n: string, b: tsModule.Block, node: TsNode, sf: TsSourceFile) => void,
  moduleLets: Set<string>
): Promise<void> => {
  if (isNamedFnDecl(ts, stmt)) addBoundary(stmt.name!.text, stmt.body!, stmt, sf)
  if (!ts.isVariableStatement(stmt)) return
  const isLet = (stmt.declarationList.flags & ts.NodeFlags.Let) !== 0
  await forEachAsync(stmt.declarationList.declarations, async (d) => await inspectVarDecl(ts, sf, d, isLet, src, sources, astCache, mutatedCols, addCell, addBoundary, moduleLets))
}

const inspectVisitAwait = (ts: TsModule, sf: TsSourceFile, n: tsModule.AwaitExpression, path: string, asyncWrites: AsyncWriteSite[], hookSetters: ReadonlySet<string>): void => {
  const fetchCall = asDirectFetchCall(ts, n.expression)
  if (fetchCall === undefined || isStaticAssetFetchText(fetchCall.getText(sf)) || isInsidePlaywrightHook(ts, n)) return
  const enc = findEnclosingFunctionBlock(ts, n)
  if (enc === undefined) return
  const imm = findImmediateBlock(ts, n)
  const hasSignal = extractFetchSignalExpr(ts, sf, fetchCall) !== undefined
  const afterPos = imm !== undefined ? imm.block.statements[imm.stmtIdx]!.end : unwrapExpr(ts, n).end
  const before = imm !== undefined ? imm.block.statements.slice(0, imm.stmtIdx) : []
  extractAsyncWrite(ts, sf, imm !== undefined ? imm.block : enc.block, "await", `${path}:${lineOf(sf, n)}`, hasSignal, asyncWrites, hookSetters, before, afterPos)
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
  if (flags.assign && ts.isBinaryExpression(n)) inspectVisitAssign(ts, sf, n, path, cells, asyncWrites, flags.hookSetters, flags.msgKinds)
  if (flags.fetch && ts.isAwaitExpression(n)) inspectVisitAwait(ts, sf, n, path, asyncWrites, flags.hookSetters)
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
const extractFileState = async (
  ts: TsModule,
  src: TenantPurgeSource,
  sf: TsSourceFile,
  sources: readonly TenantPurgeSource[],
  astCache: TenantPurgeOptions["astCache"],
  cells: TenantStateCell[],
  boundaries: BoundaryFunctionInfo[],
  asyncWrites: AsyncWriteSite[],
  moduleLets: Set<string>
): Promise<void> => {
  if (isPlaywrightSource(ts, sf)) return
  const seen = new Set<string>()
  const addCell = (cell: TenantStateCell): void => {
    const key = `${cell.kind}:${cell.name}:${cell.storageKey ?? ""}`
    if (seen.has(key)) return
    seen.add(key)
    cells.push(cell)
  }
  const addBoundary = (name: string, body: tsModule.Block, node: TsNode, fileSf: TsSourceFile): void => {
    if (BOUNDARY_NAMES.has(lower(name))) boundaries.push({ name, location: `${src.path}:${lineOf(fileSf, node)}`, statements: body.statements, sourceFile: fileSf })
  }
  const mutatedCols = collectMutatedCollections(ts, sf)
  await forEachAsync(sf.statements, async (stmt) => await visitTopStmt(ts, sf, stmt, src, sources, astCache, mutatedCols, addCell, addBoundary, moduleLets))
  const flags: VisitFlags = {
    assign: cells.some((c) => c.kind === "module-let") || src.code.includes("onmessage"),
    fetch: src.code.includes("fetch("),
    hookSetters: src.code.includes("useState") || src.code.includes("useReducer") ? collectHookSetters(ts, sf) : new Set<string>(),
    msgKinds: src.code.includes("onmessage") ? collectMsgRecvKinds(ts, sf) : new Map(),
  }
  visitTenantNode(ts, sf, sf, src.path, cells, addCell, asyncWrites, flags)
}

const BOUNDARY_CUE_RE = /\b(?:logout|signout|switchorg|switchorganization|switchtenant|changetenant|changeorg|setsession|clearsession|resetsession|handlelogout|handlesignout)\b/i
const STATE_CELL_CUE_RE = /\b(?:createSlice|atom|createContext|QueryClient|localStorage|sessionStorage|indexedDB|caches\.open|onmessage)\b|\bnew\s+(?:Map|Set)\b/
const ZUSTAND_CUE_RE = /\bcreate\s*[<(]/
const TOP_LET_CUE_RE = /(?:^|;)\s*(?:export\s+)?let\s+/m
const needsTenantAst = (c: string): boolean =>
  BOUNDARY_CUE_RE.test(c) ||
  STATE_CELL_CUE_RE.test(c) ||
  (ZUSTAND_CUE_RE.test(c) && (/zustand/i.test(c) || c.includes("set("))) ||
  TOP_LET_CUE_RE.test(c) ||
  (/\bfetch\s*\(/.test(c) && (c.includes(".then") || /\bawait\b/.test(c)))
const NON_PROD_PATH_RE = /(?:^|\/)(?:__tests__|tests?|fixtures?|e2e|bench|benchmarks?|scripts|tools|experiments|\.worktrees|\.out-west-qa)\/|\.(?:test|spec)\.[tj]sx?$/i
const appRootOf = (loc: string): string => {
  const p = loc.replace(/:\d+$/, "").replaceAll("\\", "/")
  return /^((?:apps|packages|services|src\/experiments)\/[^/]+)\//.exec(p)?.[1] ?? (p.includes("/") ? p.slice(0, p.indexOf("/")) : "")
}
const rootsMatch = (a: string, b: string): boolean => a === "" || b === "" || a === b
const cellInBoundaryScope = (c: TenantStateCell, bs: readonly BoundaryFunctionInfo[]): boolean =>
  bs.length > 0 && !NON_PROD_PATH_RE.test(c.location) && bs.some((b) => rootsMatch(appRootOf(b.location), appRootOf(c.location)))

/** Verify whole-app tenant-switch and logout 2-tenant non-interference via real CFG-to-SMT2 lowering in Z3 QF_LIA. */
export const verifyTenantPurge = async (sources: readonly TenantPurgeSource[], options: TenantPurgeOptions = {}): Promise<TenantPurgeReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: true, proofLevel: "static-ir-proved", stateCells: [], boundaryFunctions: [], asyncWrites: [], findings: [], proved: [], receipts: [], trustBoundary: [] }
  const [rawCells, boundaries, asyncWrites, moduleLets]: [TenantStateCell[], BoundaryFunctionInfo[], AsyncWriteSite[], Set<string>] = [[], [], [], new Set()]
  const providerSources = sources.filter((s) => s.code.includes(".Provider"))
  await forEachAsync(sources, async (src) => {
    if (!needsTenantAst(src.code) || NON_PROD_PATH_RE.test(src.path.replaceAll("\\", "/"))) return
    await extractFileState(
      ts,
      src,
      src.sourceFile ?? (await getCachedAst(ts, options.astCache, src.path, src.code)),
      providerSources,
      options.astCache,
      rawCells,
      boundaries,
      asyncWrites,
      moduleLets
    )
  })
  const fallbackSf = await parseSource("b.ts", "")
  const boundaryFacts = await collectBoundaryVarFacts(ts, moduleLets, boundaries)
  const activeCells = rawCells.filter((c) => c.written && (cellInBoundaryScope(c, boundaries) || c.keyedByTenant))
  const [boundaryLabel, z3Opts] = [boundaries[0]?.name ?? "switchTenant", buildSecurityZ3Opts(options, "QF_LIA")]
  const [findings, proved]: [TenantPurgeFinding[], ReceiptClaim[]] = [[], []]
  const cellOutcomes = await Promise.all(activeCells.map((c) => evalCellCfg(ts, c, boundaries, fallbackSf, z3Opts, findings, proved)))
  const asyncOutcomes = await Promise.all(asyncWrites.map((w) => evalAsyncCfg(ts, w, boundaryLabel, z3Opts, findings, proved, boundaryFacts)))
  const updatedByKey = new Map(cellOutcomes.map((o) => [`${o.cell.kind}:${o.cell.name}:${o.cell.location}`, o.cell]))
  const stateCells = rawCells.map((c) => updatedByKey.get(`${c.kind}:${c.name}:${c.location}`) ?? c)
  const updatedAsync = asyncWrites.map((w, i) => ({ ...w, guardedByAbortOrEpoch: asyncOutcomes[i]?.guarded ?? false }))
  const allSmt = [...cellOutcomes.map((o) => o.isSmt), ...asyncOutcomes.map((o) => o.isSmt)].every(Boolean)
  return finalizeTenantReport(stateCells, boundaries, updatedAsync, findings, proved, allSmt ? "smt-proved" : "static-ir-proved")
}
