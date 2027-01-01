// Reset-call matching, key-site classification, Playwright/fetch detection, and AST helpers for tenant-purge verification.
import { everyAsync } from "../../../lang/ts/async"
import type * as tsModule from "../../../lang/ts"
import { boundaryUpdateDominatesExits, type DominanceProgramCache } from "./tenant-purge-dominance"

type TsModule = typeof tsModule
type TsNode = tsModule.Node
type TsSourceFile = tsModule.SourceFile

export type TenantStateKind =
  | "zustand"
  | "redux"
  | "jotai"
  | "context"
  | "query-client"
  | "module-map"
  | "module-set"
  | "module-let"
  | "localStorage"
  | "sessionStorage"
  | "indexedDB"
  | "cache-api"

export interface TenantKeySite {
  readonly kind: "tenant-scoped" | "shared-static"
  readonly expr: string
  readonly location: string
}

export interface TenantCellTarget {
  readonly name: string
  readonly kind: TenantStateKind
  readonly storageKey?: string
}

export const TENANT_KEY_IDS = ["tenantid", "orgid", "userid", "workspaceid", "accountid", "tenant_id", "org_id", "user_id", "activetenant", "activeorg"] as const
const CLEAR_METHODS = new Set(["clear", "reset", "resetstate", "resetqueries", "removequeries", "purge", "flush", "delete", "deletedatabase", "removeitem", "empty", "wipe"])
export const EMPTY_INITS = new Set(["null", "undefined", "0", '""', "''", "false", "[]", "{}", "new Map()", "new Set()"])
export const STORAGE_KINDS = new Set<TenantStateKind>(["localStorage", "sessionStorage"])
const STATIC_ASSET_EXT_RE = /\.(?:mp3|wav|ogg|flac|m4a|png|jpe?g|webp|gif|svg|woff2?|ttf|wasm)(?:["'`?]|$)/i
const PLAYWRIGHT_HOOK_METHODS = new Set(["route", "addInitScript"])
const PLAYWRIGHT_MODULES = new Set(["playwright", "playwright-core", "@playwright/test"])
const NON_TENANT_TARGET_NAMES = new Set(["res", "response", "reply", "resolve", "reject", "settle"])
const NON_WS_RECV_RE = /^(?:ch|channel|bc|broadcast|broadcastchannel|worker|self|globalthis|port)$/i
const WS_RECV_RE = /^(?:ws|socket|websocket)$/i
const COLLECTION_MUTATE_METHODS = new Set(["add", "set", "delete", "clear"])
const FETCH_GLOBAL_RECVS = new Set(["window", "globalThis", "self"])

const isPrimitiveLit = (ts: TsModule, e: tsModule.Expression): boolean =>
  ts.isStringLiteralLike(e) || ts.isNumericLiteral(e) || e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword

export const lower = (s: string): string => s.trim().toLowerCase()
export const hasTenantToken = (text: string): boolean => TENANT_KEY_IDS.some((t) => lower(text).includes(t))
export const leafName = (ts: TsModule, n: TsNode): string => (ts.isIdentifier(n) ? n.text : ts.isPropertyAccessExpression(n) ? n.name.text : "")
export const staticStrArg = (ts: TsModule, node: tsModule.Expression | undefined): string | undefined =>
  node !== undefined && (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) ? node.text : undefined

export const isReadonlyCollectionType = (ts: TsModule, typeNode: tsModule.TypeNode | undefined): boolean =>
  typeNode !== undefined && ts.isTypeReferenceNode(typeNode) && ts.isIdentifier(typeNode.typeName)
    ? typeNode.typeName.text === "ReadonlySet" || typeNode.typeName.text === "ReadonlyMap"
    : false

export const isStaticLiteralCollectionInit = (ts: TsModule, init: tsModule.Expression): boolean => {
  if (!ts.isNewExpression(init)) return false
  const ctor = ts.isIdentifier(init.expression) ? init.expression.text : ""
  if (ctor !== "Set" && ctor !== "Map") return false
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
  if (lo === "worker" || lo === "sharedworker" || lo === "dedicatedworkerglobalscope" || lo === "serviceworkerglobalscope") return "worker"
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

/** Return true when a source file imports Playwright test/automation APIs. */
export const isPlaywrightSource = (ts: TsModule, sf: TsSourceFile): boolean => {
  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier) && PLAYWRIGHT_MODULES.has(stmt.moduleSpecifier.text)) return true
    if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier !== undefined && ts.isStringLiteral(stmt.moduleSpecifier) && PLAYWRIGHT_MODULES.has(stmt.moduleSpecifier.text))
      return true
  }
  return false
}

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

export const unwrapExpr = (ts: TsModule, node: tsModule.Expression): tsModule.Expression => {
  let cur = node
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isTypeAssertionExpression(cur) || ts.isNonNullExpression(cur) || ts.isSatisfiesExpression(cur)) {
    cur = cur.expression
  }
  return cur
}

/** Return the `fetch(...)` call when `expr` directly invokes browser `fetch`, `window.fetch`, `globalThis.fetch`, or `self.fetch`. */
export const asDirectFetchCall = (ts: TsModule, expr: tsModule.Expression): tsModule.CallExpression | undefined => {
  const e = unwrapExpr(ts, expr)
  if (!ts.isCallExpression(e)) return undefined
  if (ts.isIdentifier(e.expression) && e.expression.text === "fetch") return e
  if (
    ts.isPropertyAccessExpression(e.expression) &&
    e.expression.name.text === "fetch" &&
    ts.isIdentifier(e.expression.expression) &&
    FETCH_GLOBAL_RECVS.has(e.expression.expression.text)
  ) {
    return e
  }
  return undefined
}

/** Extract the `signal` property expression from a `fetch(url, { signal })` call, if present. */
export const extractFetchSignalExpr = (ts: TsModule, sf: TsSourceFile, fetchCall: tsModule.CallExpression): string | undefined => {
  const initArg = fetchCall.arguments[1]
  if (initArg === undefined) return undefined
  const obj = unwrapExpr(ts, initArg)
  if (!ts.isObjectLiteralExpression(obj)) return undefined
  for (const prop of obj.properties) {
    if (ts.isShorthandPropertyAssignment(prop) && prop.name.text === "signal") return "signal"
    if (ts.isPropertyAssignment(prop) && leafName(ts, prop.name) === "signal") return prop.initializer.getText(sf).trim()
  }
  return undefined
}

/** Find the enclosing function/method/arrow block body (never jumping out to an outer loop/if block). */
export const findEnclosingFunctionBlock = (ts: TsModule, n: TsNode): { readonly block: tsModule.Block; readonly fnNode: TsNode } | undefined => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined) {
    if (
      (ts.isFunctionDeclaration(cur) || ts.isFunctionExpression(cur) || ts.isArrowFunction(cur) || ts.isMethodDeclaration(cur)) &&
      cur.body !== undefined &&
      ts.isBlock(cur.body)
    ) {
      return { block: cur.body, fnNode: cur }
    }
    cur = cur.parent
  }
  return undefined
}

/** Find the enclosing `fetch(...)` call inside a chained `.then(...)` receiver expression. */
export const findChainedFetchCall = (ts: TsModule, expr: tsModule.Expression): tsModule.CallExpression | undefined => {
  let cur: tsModule.Expression = unwrapExpr(ts, expr)
  while (true) {
    const direct = asDirectFetchCall(ts, cur)
    if (direct !== undefined) return direct
    if (ts.isCallExpression(cur) && ts.isPropertyAccessExpression(cur.expression)) {
      cur = unwrapExpr(ts, cur.expression.expression)
      continue
    }
    return undefined
  }
}

const isNestedFunctionBoundary = (ts: TsModule, n: TsNode): boolean =>
  ts.isFunctionDeclaration(n) ||
  ts.isFunctionExpression(n) ||
  ts.isArrowFunction(n) ||
  ts.isMethodDeclaration(n) ||
  ts.isGetAccessorDeclaration(n) ||
  ts.isSetAccessorDeclaration(n)

const storageKeyMatches = (ts: TsModule, sf: TsSourceFile, cell: TenantCellTarget, arg: tsModule.Expression | undefined): boolean => {
  if (cell.storageKey === undefined) return true
  const k = staticStrArg(ts, arg)
  return k === cell.storageKey || (arg !== undefined && arg.getText(sf).includes(cell.storageKey))
}

const storageCallResets = (ts: TsModule, sf: TsSourceFile, call: tsModule.CallExpression, cell: TenantCellTarget): boolean => {
  if (!ts.isPropertyAccessExpression(call.expression)) return false
  if (call.expression.expression.getText(sf) !== cell.kind) return false
  return call.expression.name.text === "clear" || (call.expression.name.text === "removeItem" && storageKeyMatches(ts, sf, cell, call.arguments[0]))
}

const specialCallResets = (sf: TsSourceFile, call: tsModule.CallExpression, cell: TenantCellTarget): boolean => {
  const text = call.getText(sf)
  const keyOk = cell.storageKey === undefined ? true : (call.arguments[0]?.getText(sf).includes(cell.storageKey) ?? false)
  return text.includes(cell.kind === "indexedDB" ? "deleteDatabase" : "caches.delete") && keyOk
}

const storeRecvMatches = (recv: string, name: string): boolean => recv === name || recv.endsWith(`.${name}`) || recv === `${name}.getState()`

const storeCallResets = (ts: TsModule, sf: TsSourceFile, call: tsModule.CallExpression, cell: TenantCellTarget): boolean => {
  if (!ts.isPropertyAccessExpression(call.expression)) return lower(leafName(ts, call.expression)) === `reset${lower(cell.name)}`
  const recv = call.expression.expression.getText(sf)
  const method = lower(call.expression.name.text)
  const arg0 = call.arguments[0]?.getText(sf) ?? ""
  const zustandReset = cell.kind === "zustand" && recv === cell.name && method === "setstate" && /null|undefined|\[\]|\{\}|initial|reset/.test(arg0)
  const reduxReset = cell.kind === "redux" && lower(call.getText(sf)).includes(lower(cell.name)) && /reset|clear/i.test(call.getText(sf))
  return (CLEAR_METHODS.has(method) && storeRecvMatches(recv, cell.name)) || zustandReset || reduxReset
}

export const callResetsCell = (ts: TsModule, sf: TsSourceFile, n: tsModule.CallExpression, cell: TenantCellTarget): boolean => {
  if (STORAGE_KINDS.has(cell.kind)) return storageCallResets(ts, sf, n, cell)
  if (cell.kind === "indexedDB" || cell.kind === "cache-api") return specialCallResets(sf, n, cell)
  return cell.kind === "module-let" ? false : storeCallResets(ts, sf, n, cell)
}

export const isModuleLetReset = (ts: TsModule, sf: TsSourceFile, n: TsNode, cell: TenantCellTarget): boolean => {
  if (!ts.isBinaryExpression(n) || !ts.isIdentifier(n.left)) return false
  const rhs = n.right.getText(sf).trim()
  return (
    cell.kind === "module-let" && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && leafName(ts, n.left) === cell.name && (EMPTY_INITS.has(rhs) || rhs.startsWith("initial"))
  )
}

/** Return the matching reset AST expression inside `node`, without descending into nested function definitions. */
export const findResetInNode = (ts: TsModule, sf: TsSourceFile, node: TsNode, cell: TenantCellTarget): string | undefined => {
  let matched: string | undefined
  const visit = (n: TsNode): void => {
    if (matched !== undefined) return
    if (n !== node && isNestedFunctionBoundary(ts, n)) return
    if (ts.isCallExpression(n) && callResetsCell(ts, sf, n, cell)) {
      matched = n.getText(sf).trim().slice(0, 80)
      return
    }
    if (isModuleLetReset(ts, sf, n, cell)) {
      matched = n.getText(sf).trim().slice(0, 80)
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return matched
}

/** Return true when `node` contains a dynamic-key storage removal that may target `cell`. */
export const hasDynamicStorageResetInNode = (ts: TsModule, sf: TsSourceFile, node: TsNode, cell: TenantCellTarget): boolean => {
  if (!STORAGE_KINDS.has(cell.kind)) return false
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (n !== node && isNestedFunctionBoundary(ts, n)) return
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      n.expression.expression.getText(sf) === cell.kind &&
      n.expression.name.text === "removeItem" &&
      n.arguments[0] !== undefined &&
      staticStrArg(ts, n.arguments[0]) === undefined
    ) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

export const isLoopStatement = (ts: TsModule, stmt: tsModule.Statement): boolean =>
  ts.isForStatement(stmt) || ts.isForInStatement(stmt) || ts.isForOfStatement(stmt) || ts.isWhileStatement(stmt) || ts.isDoStatement(stmt)

export const isLoopNode = (ts: TsModule, n: TsNode): boolean =>
  ts.isForStatement(n) || ts.isForInStatement(n) || ts.isForOfStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n)

export interface BoundaryVarFacts {
  readonly moduleLets: ReadonlySet<string>
  readonly incremented: ReadonlySet<string>
  readonly assigned: ReadonlySet<string>
  readonly boundaryCount: number
  readonly boundaries?: readonly { readonly statements: readonly tsModule.Statement[]; readonly sourceFile?: tsModule.SourceFile }[]
}

/** Return true when `expr` contains a non-literal identifier or property referencing a tenant identity variable. */
export const exprReferencesTenantVar = (ts: TsModule, expr: tsModule.Expression): boolean => {
  let found = false
  const walk = (n: TsNode): void => {
    if (found) return
    if (ts.isStringLiteralLike(n) || ts.isNumericLiteral(n)) return
    if (ts.isTemplateExpression(n)) {
      for (const span of n.templateSpans) walk(span.expression)
      return
    }
    if (ts.isIdentifier(n)) {
      if (hasTenantToken(n.text)) found = true
      return
    }
    if (ts.isPropertyAccessExpression(n)) {
      if (hasTenantToken(n.name.text)) found = true
      else walk(n.expression)
      return
    }
    ts.forEachChild(n, walk)
  }
  walk(expr)
  return found
}

const posIntLit = (ts: TsModule, expr: tsModule.Expression): number | undefined => {
  const e = unwrapExpr(ts, expr)
  return ts.isNumericLiteral(e) && Number.isInteger(Number(e.text)) && Number(e.text) > 0 ? Number(e.text) : undefined
}

/** Return the positive integer increment delta for `target++`, `++target`, `target += k`, or `target = target + k`, else undefined. */
export const incrementDeltaOf = (ts: TsModule, n: TsNode, target: string): number | undefined => {
  if ((ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) && n.operator === ts.SyntaxKind.PlusPlusToken) {
    return ts.isIdentifier(n.operand) && n.operand.text === target ? 1 : undefined
  }
  if (!ts.isBinaryExpression(n) || !ts.isIdentifier(n.left) || n.left.text !== target) return undefined
  if (n.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken) return posIntLit(ts, n.right)
  if (n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isBinaryExpression(n.right) && n.right.operatorToken.kind === ts.SyntaxKind.PlusToken) {
    const lId = ts.isIdentifier(n.right.left) && n.right.left.text === target
    const rId = ts.isIdentifier(n.right.right) && n.right.right.text === target
    return lId ? posIntLit(ts, n.right.right) : rId ? posIntLit(ts, n.right.left) : undefined
  }
  return undefined
}

const isReassignExpr = (ts: TsModule, n: TsNode, target: string): boolean =>
  ts.isBinaryExpression(n) &&
  ts.isIdentifier(n.left) &&
  n.left.text === target &&
  (n.operatorToken.kind === ts.SyntaxKind.EqualsToken || n.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken || n.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken)

const stmtDefinitelyUpdates = (ts: TsModule, stmt: tsModule.Statement, name: string, kind: "inc" | "assign"): boolean => {
  if (ts.isBlock(stmt)) return stmtsDefinitelyUpdate(ts, stmt.statements, name, kind)
  if (ts.isIfStatement(stmt)) {
    const c = unwrapExpr(ts, stmt.expression)
    if (c.kind === ts.SyntaxKind.TrueKeyword) return stmtDefinitelyUpdates(ts, stmt.thenStatement, name, kind)
    if (c.kind === ts.SyntaxKind.FalseKeyword) return stmt.elseStatement !== undefined && stmtDefinitelyUpdates(ts, stmt.elseStatement, name, kind)
    return stmt.elseStatement !== undefined && stmtDefinitelyUpdates(ts, stmt.thenStatement, name, kind) && stmtDefinitelyUpdates(ts, stmt.elseStatement, name, kind)
  }
  if (ts.isTryStatement(stmt)) {
    if (stmt.finallyBlock !== undefined && stmtsDefinitelyUpdate(ts, stmt.finallyBlock.statements, name, kind)) return true
    return (
      stmt.catchClause !== undefined && stmtsDefinitelyUpdate(ts, stmt.tryBlock.statements, name, kind) && stmtsDefinitelyUpdate(ts, stmt.catchClause.block.statements, name, kind)
    )
  }
  if (isLoopStatement(ts, stmt)) return false
  let found = false
  const walk = (n: TsNode): void => {
    if (found || isNestedFunctionBoundary(ts, n)) return
    if (kind === "inc" ? incrementDeltaOf(ts, n, name) !== undefined : isReassignExpr(ts, n, name)) found = true
    else ts.forEachChild(n, walk)
  }
  walk(stmt)
  return found
}

const stmtsDefinitelyUpdate = (ts: TsModule, stmts: readonly tsModule.Statement[], name: string, kind: "inc" | "assign"): boolean => {
  for (const s of stmts) {
    if (stmtDefinitelyUpdates(ts, s, name, kind)) return true
    if (ts.isReturnStatement(s) || ts.isThrowStatement(s)) return false
  }
  return false
}

const updatesOnEveryExit = async (ts: TsModule, b: BoundaryStmts, name: string, kind: "inc" | "assign", cache: DominanceProgramCache): Promise<boolean> => {
  const matcher = kind === "inc" ? (t: TsModule, n: TsNode, v: string): boolean => incrementDeltaOf(t, n, v) !== undefined : isReassignExpr
  // The update counts only when it dominates every normal exit of the boundary CFG; dead or partial branches do not.
  return (await boundaryUpdateDominatesExits(ts, b, name, matcher, cache)) ?? stmtsDefinitelyUpdate(ts, b.statements, name, kind)
}

type BoundaryStmts = { readonly statements: readonly tsModule.Statement[]; readonly sourceFile?: tsModule.SourceFile }

/** Collect module-level `let` variables whose update dominates every normal exit of every boundary function, plus raw boundaries for CFG lowering. */
export const collectBoundaryVarFacts = async (ts: TsModule, moduleLets: ReadonlySet<string>, boundaries: readonly BoundaryStmts[]): Promise<BoundaryVarFacts> => {
  const incremented = new Set<string>()
  const assigned = new Set<string>()
  const cache: DominanceProgramCache = new Map()
  if (boundaries.length > 0) {
    for (const name of moduleLets) {
      if (await everyAsync(boundaries, async (b) => await updatesOnEveryExit(ts, b, name, "inc", cache))) incremented.add(name)
      if (await everyAsync(boundaries, async (b) => await updatesOnEveryExit(ts, b, name, "assign", cache))) assigned.add(name)
    }
  }
  return { moduleLets, incremented, assigned, boundaryCount: boundaries.length, boundaries }
}

export const makeKeySite = (ts: TsModule, sf: TsSourceFile, expr: tsModule.Expression, location: string): TenantKeySite => ({
  kind: exprReferencesTenantVar(ts, expr) ? "tenant-scoped" : "shared-static",
  expr: expr.getText(sf).trim().slice(0, 80),
  location,
})

export const findStmtIndexContaining = (stmts: readonly tsModule.Statement[], target: TsNode): number => {
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i]!
    if (target.pos >= s.pos && target.end <= s.end) return i
  }
  return -1
}

export const findImmediateBlock = (ts: TsModule, n: TsNode): { readonly block: tsModule.Block; readonly stmtIdx: number } | undefined => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined) {
    if (ts.isBlock(cur)) {
      const stmtIdx = findStmtIndexContaining(cur.statements, n)
      if (stmtIdx >= 0) return { block: cur, stmtIdx }
    }
    cur = cur.parent
  }
  return undefined
}

export const statementsOfCallback = (ts: TsModule, cb: TsNode): { readonly stmts: readonly tsModule.Statement[]; readonly expr?: tsModule.Expression } => {
  if (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) return ts.isBlock(cb.body) ? { stmts: cb.body.statements } : { stmts: [], expr: cb.body }
  if (ts.isBlock(cb)) return { stmts: cb.statements }
  return ts.isExpression(cb) ? { stmts: [], expr: cb } : { stmts: [] }
}

/** Return true when a JSX `<Ctx.Provider value={...}>` binds a tenant identifier in its value expression. */
export const hasTenantKeyedProviderJsx = (ts: TsModule, sf: TsSourceFile, ctxName: string): boolean => {
  const tag = `${ctxName}.Provider`
  let matched = false
  const walk = (n: TsNode): void => {
    if (matched) return
    if (ts.isJsxOpeningElement(n) && n.tagName.getText(sf) === tag) {
      const valAttr = n.attributes.properties.find((p) => ts.isJsxAttribute(p) && p.name.getText(sf) === "value")
      if (
        valAttr !== undefined &&
        ts.isJsxAttribute(valAttr) &&
        valAttr.initializer !== undefined &&
        ts.isJsxExpression(valAttr.initializer) &&
        valAttr.initializer.expression !== undefined
      ) {
        if (exprReferencesTenantVar(ts, valAttr.initializer.expression)) matched = true
      }
    }
    ts.forEachChild(n, walk)
  }
  walk(sf)
  return matched
}
