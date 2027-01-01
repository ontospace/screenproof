// Shared AST, mutation, snapshot, and notification helpers for React 19 useSyncExternalStore verification.
import { getCachedAst, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeSourceFile } from "./index"

export type FnNode = import("typescript").FunctionLikeDeclarationBase
export type CallExpr = import("typescript").CallExpression
export type ParseUnit = { readonly path: string; readonly sf: TsSourceFile }
export type CommitWriteHit = { readonly node: TsNode; readonly label: string }

export const LISTENER_NAME_RE = /listener|subscriber|callback|observer|handler/i
const NOTIFY_NAME_RE = /emit|notify|publish|broadcast|dispatch|listener|subscriber|callback|onchange|trigger/i
const ALLOC_METHOD_RE = /^(?:map|filter|slice|concat|flat|flatMap|toSorted|toReversed|toSpliced)$/
export const SUB_NAME_RE = /^(?:subscribe|unsubscribe|addListener|removeListener)$/i
export const WRITE_METHOD_RE = /(?:^dispatch$|\.(?:setState|dispatch|emit|notify|publish)$)/
const DOM_REF_METHODS = new Set(["setSelectionRange", "setAttribute", "setPointerCapture", "setCustomValidity", "setRangeText"])
const isDomRefMethod = (callee: string): boolean => {
  const dot = callee.lastIndexOf(".")
  return dot >= 0 && DOM_REF_METHODS.has(callee.slice(dot + 1))
}
const isWriteMethodCall = (callee: string): boolean => !isDomRefMethod(callee) && WRITE_METHOD_RE.test(callee)
const ALLOC_CALL_SET = new Set(["Object.keys", "Object.values", "Object.entries", "Object.assign", "Array.from", "structuredClone"])
export const MUTATE_METHOD_SET = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "set", "delete", "clear", "add"])
const VOID_SUB_METHOD_SET = new Set(["addEventListener", "addListener", "add", "push"])
export const SYNC_STORE_CALLEES = new Set(["useSyncExternalStore", "React.useSyncExternalStore"])
export const LAYOUT_EFFECT_CALLEES = new Set(["useLayoutEffect", "React.useLayoutEffect"])

export const emptyCheckResult = (): ReactTreeCheckResult => ({ ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] })
export const isFnExpr = (ts: TsModule, node: TsNode): node is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  ts.isArrowFunction(node) || ts.isFunctionExpression(node)
export const isFnLike = (ts: TsModule, node: TsNode): node is FnNode => isFnExpr(ts, node) || ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node)
export const isAssignOp = (ts: TsModule, kind: import("typescript").SyntaxKind): boolean => kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment
export const isFnInit = (ts: TsModule, init: TsExpression | undefined): boolean => init !== undefined && isFnExpr(ts, unwrapExpr(ts, init))
export const getReactSourceFile = (ts: TsModule, file: ReactTreeSourceFile, astCache?: SharedAstCache): TsSourceFile =>
  file.sourceFile ?? getCachedAst(ts, astCache, file.path, file.code)

export const isUndefOrVoid = (ts: TsModule, expr: TsExpression): boolean => {
  const e = unwrapExpr(ts, expr)
  return ts.isVoidExpression(e) || (ts.isIdentifier(e) && e.text === "undefined")
}

const isUnaryKind = (ts: TsModule, node: TsNode): node is import("typescript").PostfixUnaryExpression | import("typescript").PrefixUnaryExpression =>
  ts.isPostfixUnaryExpression(node) || ts.isPrefixUnaryExpression(node)

export const rootIdentName = (ts: TsModule, node: TsNode): string | undefined => {
  let cur: TsNode = node
  while (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur)) cur = cur.expression
  return ts.isIdentifier(cur) ? cur.text : undefined
}

const trackedName = (ts: TsModule, expr: TsNode, targets: ReadonlySet<string>): string | undefined => {
  const name = rootIdentName(ts, expr)
  if (name === undefined) return undefined
  return targets.has(name) ? name : undefined
}

const assignTarget = (ts: TsModule, node: TsNode, targets: ReadonlySet<string>): string | undefined => {
  if (!ts.isBinaryExpression(node)) return undefined
  if (!isAssignOp(ts, node.operatorToken.kind)) return undefined
  return trackedName(ts, node.left, targets)
}

const isMutatingUnary = (ts: TsModule, node: TsNode): node is import("typescript").PostfixUnaryExpression | import("typescript").PrefixUnaryExpression =>
  isUnaryKind(ts, node) && (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)

const unaryOrDeleteTarget = (ts: TsModule, node: TsNode, targets: ReadonlySet<string>): string | undefined => {
  if (isMutatingUnary(ts, node)) return trackedName(ts, node.operand, targets)
  if (ts.isDeleteExpression(node)) return trackedName(ts, node.expression, targets)
  return undefined
}

const callMutateTarget = (ts: TsModule, node: TsNode, targets: ReadonlySet<string>): string | undefined => {
  if (!ts.isCallExpression(node)) return undefined
  const expr = node.expression
  if (!ts.isPropertyAccessExpression(expr)) return undefined
  if (!MUTATE_METHOD_SET.has(expr.name.text)) return undefined
  return trackedName(ts, expr.expression, targets)
}

export const mutationTarget = (ts: TsModule, node: TsNode, targets: ReadonlySet<string>): string | undefined =>
  assignTarget(ts, node, targets) ?? unaryOrDeleteTarget(ts, node, targets) ?? callMutateTarget(ts, node, targets)

const registerVarFn = (ts: TsModule, node: import("typescript").VariableDeclaration, map: Map<string, FnNode>): void => {
  if (!ts.isIdentifier(node.name)) return
  if (node.initializer === undefined) return
  const init = unwrapExpr(ts, node.initializer)
  if (isFnExpr(ts, init)) map.set(node.name.text, init)
}

const registerLocalFn = (ts: TsModule, node: TsNode, map: Map<string, FnNode>): void => {
  if (ts.isFunctionDeclaration(node) && node.name !== undefined) {
    map.set(node.name.text, node)
    return
  }
  if (ts.isVariableDeclaration(node)) registerVarFn(ts, node, map)
}

export const collectLocalFns = (ts: TsModule, sf: TsSourceFile): Map<string, FnNode> => {
  const map = new Map<string, FnNode>()
  const visit = (node: TsNode): void => {
    registerLocalFn(ts, node, map)
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return map
}

export const resolveFnArg = (ts: TsModule, arg: TsExpression | undefined, localFns: ReadonlyMap<string, FnNode>): FnNode | undefined => {
  if (arg === undefined) return undefined
  const e = unwrapExpr(ts, arg)
  if (isFnExpr(ts, e)) return e
  return ts.isIdentifier(e) ? localFns.get(e.text) : undefined
}

const isMutableObj = (ts: TsModule, e: TsExpression): boolean => ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e)
const isMutableMapOrSet = (ts: TsModule, e: TsExpression): boolean =>
  ts.isNewExpression(e) && (fastCalleeName(ts, e.expression) === "Map" || fastCalleeName(ts, e.expression) === "Set")
export const isMutableInit = (ts: TsModule, init: TsExpression | undefined): boolean =>
  init !== undefined && (isMutableObj(ts, unwrapExpr(ts, init)) || isMutableMapOrSet(ts, unwrapExpr(ts, init)))
const recordDeclIfMutable = (ts: TsModule, name: string, init: TsExpression | undefined, isLet: boolean, out: Set<string>): void => {
  if (isLet) {
    if (!isFnInit(ts, init)) out.add(name)
    return
  }
  if (isMutableInit(ts, init)) out.add(name)
}
const registerModuleDecl = (ts: TsModule, decl: import("typescript").VariableDeclaration, isLet: boolean, out: Set<string>, skipListeners: boolean): void => {
  if (!ts.isIdentifier(decl.name) || (skipListeners && LISTENER_NAME_RE.test(decl.name.text))) return
  recordDeclIfMutable(ts, decl.name.text, decl.initializer, isLet, out)
}
export const collectModuleMutables = (ts: TsModule, sf: TsSourceFile, skipListeners: boolean): Set<string> => {
  const out = new Set<string>()
  sf.statements.forEach((stmt) => {
    if (!ts.isVariableStatement(stmt)) return
    const isLet = (stmt.declarationList.flags & ts.NodeFlags.Const) === 0
    stmt.declarationList.declarations.forEach((decl) => registerModuleDecl(ts, decl, isLet, out, skipListeners))
  })
  return out
}

const isVoidSubCall = (ts: TsModule, e: TsExpression): boolean => {
  if (!ts.isCallExpression(e)) return false
  return ts.isPropertyAccessExpression(e.expression) && VOID_SUB_METHOD_SET.has(e.expression.name.text)
}

const isVoidSubExpr = (ts: TsModule, expr: TsExpression): boolean => {
  const e = unwrapExpr(ts, expr)
  return ts.isVoidExpression(e) || isVoidSubCall(ts, e)
}

const isFreshSnapshotCall = (ts: TsModule, expr: CallExpr): boolean => {
  if (ALLOC_CALL_SET.has(fastCalleeName(ts, expr.expression))) return true
  return ts.isPropertyAccessExpression(expr.expression) && ALLOC_METHOD_RE.test(expr.expression.name.text)
}

const describeFreshCallOrNew = (ts: TsModule, e: TsExpression): string | undefined => {
  if (ts.isNewExpression(e)) return "a new class instance"
  if (ts.isCallExpression(e) && isFreshSnapshotCall(ts, e)) return "a newly allocated array or object"
  return undefined
}

const describeFreshSnapshot = (ts: TsModule, expr: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, expr)
  if (ts.isObjectLiteralExpression(e)) return "a new object literal"
  if (ts.isArrayLiteralExpression(e)) return "a new array literal"
  return isFnExpr(ts, e) ? "a new function closure" : describeFreshCallOrNew(ts, e)
}

const freshReturnOf = (ts: TsModule, node: TsNode): string | undefined => {
  if (!ts.isReturnStatement(node)) return undefined
  if (node.expression === undefined) return undefined
  return describeFreshSnapshot(ts, node.expression)
}

export const findFreshReturn = (ts: TsModule, body: TsNode): string | undefined => {
  if (!ts.isBlock(body)) return describeFreshSnapshot(ts, body as TsExpression)
  let found: string | undefined
  const visit = (node: TsNode): void => {
    if (found !== undefined || isFnLike(ts, node)) return
    found = freshReturnOf(ts, node)
    ts.forEachChild(node, visit)
  }
  visit(body)
  return found
}

const isValueReturn = (ts: TsModule, node: TsNode): boolean => {
  if (!ts.isReturnStatement(node)) return false
  if (node.expression === undefined) return false
  return !isUndefOrVoid(ts, node.expression)
}

export const hasValueReturn = (ts: TsModule, body: TsNode): boolean => {
  if (!ts.isBlock(body)) return !isVoidSubExpr(ts, body as TsExpression)
  let hasReturn = false
  const visit = (node: TsNode): void => {
    if (hasReturn || isFnLike(ts, node)) return
    if (isValueReturn(ts, node)) {
      hasReturn = true
      return
    }
    ts.forEachChild(node, visit)
  }
  visit(body)
  return hasReturn
}

const isListenerLoop = (ts: TsModule, node: TsNode): boolean => ts.isForOfStatement(node) && LISTENER_NAME_RE.test(rootIdentName(ts, node.expression) ?? "")

const isNotifyCall = (ts: TsModule, node: TsNode): boolean => ts.isCallExpression(node) && NOTIFY_NAME_RE.test(fastCalleeName(ts, node.expression))
export const isNotifySignal = (ts: TsModule, node: TsNode): boolean => isNotifyCall(ts, node) || isListenerLoop(ts, node)
export const callsHelper = (ts: TsModule, node: TsNode, helpers: ReadonlySet<string>): boolean =>
  ts.isCallExpression(node) && ts.isIdentifier(node.expression) && helpers.has(node.expression.text)

export const bodyNotifiesDirectly = (ts: TsModule, body: TsNode): boolean => {
  let hit = false
  const visit = (node: TsNode): void => {
    if (hit) return
    if (isNotifySignal(ts, node)) {
      hit = true
      return
    }
    ts.forEachChild(node, visit)
  }
  visit(body)
  return hit
}

export const collectNotifyHelpers = (ts: TsModule, fns: ReadonlyMap<string, FnNode>): Set<string> => {
  const helpers = new Set<string>()
  const add = (fn: FnNode, name: string): void => {
    if (fn.body !== undefined && bodyNotifiesDirectly(ts, fn.body)) helpers.add(name)
  }
  fns.forEach(add)
  return helpers
}

export const scanMutationAndNotify = (
  ts: TsModule,
  body: TsNode,
  stateVars: ReadonlySet<string>,
  helpers: ReadonlySet<string>
): { readonly target?: string; readonly notifies: boolean } => {
  let target: string | undefined
  let notifies = false
  const noteMut = (node: TsNode): void => {
    if (target === undefined) target = mutationTarget(ts, node, stateVars)
  }
  const visit = (node: TsNode): void => {
    if (isFnLike(ts, node)) return
    noteMut(node)
    if (isNotifySignal(ts, node) || callsHelper(ts, node, helpers)) notifies = true
    ts.forEachChild(node, visit)
  }
  ts.forEachChild(body, visit)
  return { target, notifies }
}

const callWriteLabel = (ts: TsModule, node: TsNode, mutators: ReadonlySet<string>): string | undefined => {
  if (!ts.isCallExpression(node)) return undefined
  const callee = fastCalleeName(ts, node.expression)
  return mutators.has(callee) || isWriteMethodCall(callee) ? callee : undefined
}

const storeWriteLabel = (ts: TsModule, node: TsNode, stateVars: ReadonlySet<string>, mutators: ReadonlySet<string>): string | undefined =>
  mutationTarget(ts, node, stateVars) ?? callWriteLabel(ts, node, mutators)

const findCommitWrite = (ts: TsModule, body: TsNode, stateVars: ReadonlySet<string>, mutators: ReadonlySet<string>): CommitWriteHit | undefined => {
  let found: CommitWriteHit | undefined
  const visit = (node: TsNode): void => {
    if (found !== undefined || isFnLike(ts, node)) return
    const label = storeWriteLabel(ts, node, stateVars, mutators)
    if (label !== undefined) {
      found = { node, label }
      return
    }
    ts.forEachChild(node, visit)
  }
  ts.forEachChild(body, visit)
  return found
}

export const layoutEffectHit = (ts: TsModule, cb: TsExpression | undefined, stateVars: ReadonlySet<string>, mutators: ReadonlySet<string>): CommitWriteHit | undefined => {
  if (cb === undefined) return undefined
  const e = unwrapExpr(ts, cb)
  return isFnExpr(ts, e) ? findCommitWrite(ts, e.body, stateVars, mutators) : undefined
}

export const collectMutatorFns = (ts: TsModule, fns: ReadonlyMap<string, FnNode>, stateVars: ReadonlySet<string>): Set<string> => {
  const mutators = new Set<string>()
  const empty = new Set<string>()
  fns.forEach((fn, name) => {
    if (fn.body !== undefined && !SUB_NAME_RE.test(name) && scanMutationAndNotify(ts, fn.body, stateVars, empty).target !== undefined) mutators.add(name)
  })
  return mutators
}
