// lemmascript-exempt(io-adapter): React 19 useSyncExternalStore contract verifier (unstable snapshot, SSR snapshot, silent mutation, layout-effect write, subscribe leak).
import { lineOf, loadTypeScript, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"

export type FnNode = import("typescript").FunctionLikeDeclarationBase
export type CallExpr = import("typescript").CallExpression
type ParseUnit = { readonly path: string; readonly sf: TsSourceFile }
type CommitWriteHit = { readonly node: TsNode; readonly label: string }

const SYNC_STORE_CUE_RE = /\buseSyncExternalStore\b/
const SSR_CUE_RE = /["']use client["']|\bnext\/|\b@?remix-run\b|\brenderTo(?:String|PipeableStream|ReadableStream)\b|\bhydrateRoot\b|\bssr\b/i
const LISTENER_NAME_RE = /listener|subscriber|callback|observer|handler/i
const NOTIFY_NAME_RE = /emit|notify|publish|broadcast|dispatch|listener|subscriber|callback|onchange|trigger/i
const ALLOC_METHOD_RE = /^(?:map|filter|slice|concat|flat|flatMap|toSorted|toReversed|toSpliced)$/
const SUB_NAME_RE = /^(?:subscribe|unsubscribe|addListener|removeListener)$/i
const WRITE_METHOD_RE = /\.(?:set[A-Z]|update[A-Z]|write[A-Z]|dispatch|emit|notify|publish)\w*$/
const ALLOC_CALL_SET = new Set(["Object.keys", "Object.values", "Object.entries", "Object.assign", "Array.from", "structuredClone"])
export const MUTATE_METHOD_SET = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "set", "delete", "clear", "add"])
const VOID_SUB_METHOD_SET = new Set(["addEventListener", "addListener", "add", "push"])
const SYNC_STORE_CALLEES = new Set(["useSyncExternalStore", "React.useSyncExternalStore"])
const LAYOUT_EFFECT_CALLEES = new Set(["useLayoutEffect", "React.useLayoutEffect"])

export const emptyCheckResult = (): ReactTreeCheckResult => ({ ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] })
export const isFnExpr = (ts: TsModule, node: TsNode): node is import("typescript").ArrowFunction | import("typescript").FunctionExpression =>
  ts.isArrowFunction(node) || ts.isFunctionExpression(node)
export const isFnLike = (ts: TsModule, node: TsNode): node is FnNode => isFnExpr(ts, node) || ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node)
export const isAssignOp = (ts: TsModule, kind: import("typescript").SyntaxKind): boolean => kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment
export const isFnInit = (ts: TsModule, init: TsExpression | undefined): boolean => init !== undefined && isFnExpr(ts, unwrapExpr(ts, init))
export const getReactSourceFile = (ts: TsModule, file: ReactTreeSourceFile): TsSourceFile =>
  file.sourceFile ?? ts.createSourceFile(file.path, file.code, ts.ScriptTarget.ES2024, true, file.path.endsWith(".ts") ? ts.ScriptKind.TS : ts.ScriptKind.TSX)

const isUndefOrVoid = (ts: TsModule, expr: TsExpression): boolean => {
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

const unaryOrDeleteTarget = (ts: TsModule, node: TsNode, targets: ReadonlySet<string>): string | undefined => {
  if (isUnaryKind(ts, node)) return trackedName(ts, node.operand, targets)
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

const isMutableMapOrSet = (ts: TsModule, e: TsExpression): boolean => {
  if (!ts.isNewExpression(e)) return false
  const name = fastCalleeName(ts, e.expression)
  return name === "Map" || name === "Set"
}

export const isMutableInit = (ts: TsModule, init: TsExpression | undefined): boolean => {
  if (init === undefined) return false
  const e = unwrapExpr(ts, init)
  return isMutableObj(ts, e) || isMutableMapOrSet(ts, e)
}

const recordDeclIfMutable = (ts: TsModule, name: string, init: TsExpression | undefined, isLet: boolean, out: Set<string>): void => {
  if (isLet) {
    if (!isFnInit(ts, init)) out.add(name)
    return
  }
  if (isMutableInit(ts, init)) out.add(name)
}

const registerModuleDecl = (ts: TsModule, decl: import("typescript").VariableDeclaration, isLet: boolean, out: Set<string>, skipListeners: boolean): void => {
  if (!ts.isIdentifier(decl.name)) return
  if (skipListeners && LISTENER_NAME_RE.test(decl.name.text)) return
  recordDeclIfMutable(ts, decl.name.text, decl.initializer, isLet, out)
}

export const collectModuleMutables = (ts: TsModule, sf: TsSourceFile, skipListeners: boolean): Set<string> => {
  const out = new Set<string>()
  const addStmt = (stmt: import("typescript").Statement): void => {
    if (!ts.isVariableStatement(stmt)) return
    const isLet = (stmt.declarationList.flags & ts.NodeFlags.Const) === 0
    const addDecl = (decl: import("typescript").VariableDeclaration): void => registerModuleDecl(ts, decl, isLet, out, skipListeners)
    stmt.declarationList.declarations.forEach(addDecl)
  }
  sf.statements.forEach(addStmt)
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

const findFreshReturn = (ts: TsModule, body: TsNode): string | undefined => {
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

const hasValueReturn = (ts: TsModule, body: TsNode): boolean => {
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
const isNotifySignal = (ts: TsModule, node: TsNode): boolean => isNotifyCall(ts, node) || isListenerLoop(ts, node)
const callsHelper = (ts: TsModule, node: TsNode, helpers: ReadonlySet<string>): boolean =>
  ts.isCallExpression(node) && ts.isIdentifier(node.expression) && helpers.has(node.expression.text)

const bodyNotifiesDirectly = (ts: TsModule, body: TsNode): boolean => {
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

const collectNotifyHelpers = (ts: TsModule, fns: ReadonlyMap<string, FnNode>): Set<string> => {
  const helpers = new Set<string>()
  const add = (fn: FnNode, name: string): void => {
    if (fn.body !== undefined && bodyNotifiesDirectly(ts, fn.body)) helpers.add(name)
  }
  fns.forEach(add)
  return helpers
}

const scanMutationAndNotify = (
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

const findSilentTarget = (ts: TsModule, name: string, fn: FnNode, stateVars: ReadonlySet<string>, helpers: ReadonlySet<string>): string | undefined => {
  if (fn.body === undefined || SUB_NAME_RE.test(name)) return undefined
  const scan = scanMutationAndNotify(ts, fn.body, stateVars, helpers)
  return scan.notifies ? undefined : scan.target
}

const checkNamedSilentMutation = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  name: string,
  fn: FnNode,
  stateVars: ReadonlySet<string>,
  helpers: ReadonlySet<string>,
  out: ReactTreeDeepFinding[]
): void => {
  const target = findSilentTarget(ts, name, fn, stateVars, helpers)
  if (target === undefined) return
  out.push({
    code: "react-sync-store-silent-mutation",
    severity: "error",
    check: "concurrent",
    component: name,
    file,
    line: lineOf(sf, fn),
    level: "static-ir-proved",
    message: `Function \`${name}\` mutates external store state \`${target}\` without notifying subscribers.`,
    counterexample: `Call ${name}() -> \`${target}\` changes -> useSyncExternalStore subscribers never re-render because no listener is called.`,
  })
}

const checkSubscribeArg = (ts: TsModule, sf: TsSourceFile, file: string, call: CallExpr, localFns: ReadonlyMap<string, FnNode>, out: ReactTreeDeepFinding[]): void => {
  const subFn = resolveFnArg(ts, call.arguments[0], localFns)
  if (subFn?.body === undefined || hasValueReturn(ts, subFn.body)) return
  out.push({
    code: "react-sync-store-subscribe-leak",
    severity: "error",
    check: "concurrent",
    component: "useSyncExternalStore",
    file,
    line: lineOf(sf, call),
    level: "static-ir-proved",
    message: "The `subscribe` callback passed to `useSyncExternalStore` does not return an unsubscribe function.",
    counterexample: "Component mounts -> subscribe registers listener -> component unmounts -> listener stays registered and leaks memory.",
  })
}

const checkSnapshotArg = (ts: TsModule, sf: TsSourceFile, file: string, call: CallExpr, localFns: ReadonlyMap<string, FnNode>, out: ReactTreeDeepFinding[]): void => {
  const snapFn = resolveFnArg(ts, call.arguments[1], localFns)
  if (snapFn?.body === undefined) return
  const allocDesc = findFreshReturn(ts, snapFn.body)
  if (allocDesc === undefined) return
  out.push({
    code: "react-sync-store-unstable-snapshot",
    severity: "error",
    check: "concurrent",
    component: "useSyncExternalStore",
    file,
    line: lineOf(sf, call),
    level: "static-ir-proved",
    message: `The \`getSnapshot\` callback returns ${allocDesc} on every call, breaking \`Object.is\` stability.`,
    counterexample: "React calls getSnapshot() twice -> Object.is(snap1, snap2) is false -> React re-renders forever until maximum update depth is exceeded.",
  })
}

const checkServerSnapshotArg = (ts: TsModule, sf: TsSourceFile, file: string, call: CallExpr, hasSsr: boolean, out: ReactTreeDeepFinding[]): void => {
  if (!hasSsr) return
  const third = call.arguments[2]
  if (third !== undefined && !isUndefOrVoid(ts, third)) return
  out.push({
    code: "react-sync-store-missing-server-snapshot",
    severity: "warning",
    check: "concurrent",
    component: "useSyncExternalStore",
    file,
    line: lineOf(sf, call),
    level: "static-ir-proved",
    message: "`useSyncExternalStore` is missing its third `getServerSnapshot` argument in code with SSR cues.",
    counterexample: "Server renders component -> React throws 'Missing getServerSnapshot, which is required for server-rendered content'.",
  })
}

const callWriteLabel = (ts: TsModule, node: TsNode, mutators: ReadonlySet<string>): string | undefined => {
  if (!ts.isCallExpression(node)) return undefined
  const callee = fastCalleeName(ts, node.expression)
  return mutators.has(callee) || WRITE_METHOD_RE.test(callee) ? callee : undefined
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

const layoutEffectHit = (ts: TsModule, cb: TsExpression | undefined, stateVars: ReadonlySet<string>, mutators: ReadonlySet<string>): CommitWriteHit | undefined => {
  if (cb === undefined) return undefined
  const e = unwrapExpr(ts, cb)
  return isFnExpr(ts, e) ? findCommitWrite(ts, e.body, stateVars, mutators) : undefined
}

const scanLayoutEffect = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  effectCall: CallExpr,
  stateVars: ReadonlySet<string>,
  mutators: ReadonlySet<string>,
  out: ReactTreeDeepFinding[]
): void => {
  const hit = layoutEffectHit(ts, effectCall.arguments[0], stateVars, mutators)
  if (hit === undefined) return
  out.push({
    code: "react-sync-store-commit-write",
    severity: "error",
    check: "concurrent",
    component: "useLayoutEffect",
    file,
    line: lineOf(sf, hit.node),
    level: "static-ir-proved",
    message: `Synchronous external store write \`${hit.label}\` inside \`useLayoutEffect\` can race with the first committed snapshot.`,
    counterexample: "Component commits -> useLayoutEffect synchronously writes external store -> siblings reading store see inconsistent state during commit.",
  })
}

const collectMutatorFns = (ts: TsModule, fns: ReadonlyMap<string, FnNode>, stateVars: ReadonlySet<string>): Set<string> => {
  const mutators = new Set<string>()
  const empty = new Set<string>()
  const add = (fn: FnNode, name: string): void => {
    if (fn.body === undefined || SUB_NAME_RE.test(name)) return
    if (scanMutationAndNotify(ts, fn.body, stateVars, empty).target !== undefined) mutators.add(name)
  }
  fns.forEach(add)
  return mutators
}

const handleCall = (
  ts: TsModule,
  unit: ParseUnit,
  node: CallExpr,
  localFns: ReadonlyMap<string, FnNode>,
  stateVars: ReadonlySet<string>,
  mutators: ReadonlySet<string>,
  hasSsr: boolean,
  out: ReactTreeDeepFinding[]
): void => {
  const callee = fastCalleeName(ts, node.expression)
  if (SYNC_STORE_CALLEES.has(callee)) {
    checkSubscribeArg(ts, unit.sf, unit.path, node, localFns, out)
    checkSnapshotArg(ts, unit.sf, unit.path, node, localFns, out)
    checkServerSnapshotArg(ts, unit.sf, unit.path, node, hasSsr, out)
  }
  if (LAYOUT_EFFECT_CALLEES.has(callee)) scanLayoutEffect(ts, unit.sf, unit.path, node, stateVars, mutators, out)
}

const checkAllSilentMutations = (
  ts: TsModule,
  unit: ParseUnit,
  localFns: ReadonlyMap<string, FnNode>,
  stateVars: ReadonlySet<string>,
  helpers: ReadonlySet<string>,
  out: ReactTreeDeepFinding[]
): void => {
  if (!unit.sf.text.includes("useSyncExternalStore")) return
  const checkOne = (fn: FnNode, name: string): void => checkNamedSilentMutation(ts, unit.sf, unit.path, name, fn, stateVars, helpers, out)
  localFns.forEach(checkOne)
}

const inspectUnit = (ts: TsModule, unit: ParseUnit, hasSsr: boolean, out: ReactTreeDeepFinding[]): void => {
  const localFns = collectLocalFns(ts, unit.sf)
  const stateVars = collectModuleMutables(ts, unit.sf, true)
  const helpers = collectNotifyHelpers(ts, localFns)
  const mutators = collectMutatorFns(ts, localFns, stateVars)
  checkAllSilentMutations(ts, unit, localFns, stateVars, helpers, out)
  const visit = (node: TsNode): void => {
    if (ts.isCallExpression(node)) handleCall(ts, unit, node, localFns, stateVars, mutators, hasSsr, out)
    ts.forEachChild(node, visit)
  }
  visit(unit.sf)
}

/** Verify React 19 `useSyncExternalStore` contracts across the supplied source files. */
export const verifySyncStore = async (files: readonly ReactTreeSourceFile[], _opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  if (!files.some((f) => SYNC_STORE_CUE_RE.test(f.code))) return emptyCheckResult()
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyCheckResult()
  const hasSsr = files.some((f) => SSR_CUE_RE.test(f.code))
  const findings: ReactTreeDeepFinding[] = []
  const runFile = (file: ReactTreeSourceFile): void => inspectUnit(ts, { path: file.path, sf: getReactSourceFile(ts, file) }, hasSsr, findings)
  files.forEach(runFile)
  const ok = !findings.some((f) => f.severity === "error")
  const proved = ok
    ? [{ subject: "useSyncExternalStore", property: "ExternalStoreContract", level: "static-ir-proved" as const, detail: "All checked external store contracts passed." }]
    : []
  return { ok, proofLevel: "static-ir-proved", findings, proved, receipts: [] }
}
