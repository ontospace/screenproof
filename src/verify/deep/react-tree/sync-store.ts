// lemmascript-exempt(io-adapter): React 19 useSyncExternalStore contract verifier (unstable snapshot, SSR snapshot, silent mutation, layout-effect write, subscribe leak).
import { lineOf, loadTypeScript, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { EngineReceipt } from "../../../receipt"
import {
  buildExternalStoreModule,
  failedMemberSet,
  isKernelActive,
  markFileSmt,
  maybePushReceipt,
  runKernelObligations,
  safeDafnyId,
  uniqueModuleName,
  upgradeResultWithReceipts,
  type CommitFenceSpec,
  type SnapSpec,
  type StoreBranchSpec,
  type StoreFnSpec,
  type SubSpec,
} from "./bayleaf-lower"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"
import {
  LAYOUT_EFFECT_CALLEES,
  MUTATE_METHOD_SET,
  SUB_NAME_RE,
  SYNC_STORE_CALLEES,
  bodyNotifiesDirectly,
  callsHelper,
  collectLocalFns,
  collectModuleMutables,
  collectMutatorFns,
  collectNotifyHelpers,
  emptyCheckResult,
  findFreshReturn,
  getReactSourceFile,
  hasValueReturn,
  isAssignOp,
  isFnExpr,
  isFnInit,
  isFnLike,
  isMutableInit,
  isNotifySignal,
  isUndefOrVoid,
  layoutEffectHit,
  mutationTarget,
  resolveFnArg,
  rootIdentName,
  scanMutationAndNotify,
  type CallExpr,
  type FnNode,
  type ParseUnit,
} from "./sync-store-lower"

export {
  MUTATE_METHOD_SET,
  collectLocalFns,
  collectModuleMutables,
  emptyCheckResult,
  getReactSourceFile,
  isAssignOp,
  isFnExpr,
  isFnInit,
  isFnLike,
  isMutableInit,
  mutationTarget,
  resolveFnArg,
  rootIdentName,
  type CallExpr,
  type FnNode,
}

const SYNC_STORE_CUE_RE = /\buseSyncExternalStore\b/
const SSR_CUE_RE = /["']use client["']|\bnext\/|\b@?remix-run\b|\brenderTo(?:String|PipeableStream|ReadableStream)\b|\bhydrateRoot\b|\bssr\b/i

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
  localFns.forEach((fn, name) => checkNamedSilentMutation(ts, unit.sf, unit.path, name, fn, stateVars, helpers, out))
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

type StoreObs = {
  readonly fns: StoreFnSpec[]
  readonly snaps: SnapSpec[]
  readonly subs: SubSpec[]
  readonly fences: CommitFenceSpec[]
  readonly meta: Map<string, { readonly name: string; readonly line: number; readonly branch: string }>
}
type BranchAcc = { mut: boolean; notify: boolean; readonly branches: StoreBranchSpec[] }

const branchHasReturn = (ts: TsModule, n: TsNode): boolean => {
  let hit = false
  const visit = (c: TsNode): void => {
    if (hit || isFnLike(ts, c)) return
    if (ts.isReturnStatement(c)) hit = true
    ts.forEachChild(c, visit)
  }
  visit(n)
  return hit
}

const extractIfBranches = (
  ts: TsModule,
  stmt: import("typescript").IfStatement,
  stateVars: ReadonlySet<string>,
  helpers: ReadonlySet<string>,
  sf: TsSourceFile
): StoreBranchSpec[] => {
  const th = scanMutationAndNotify(ts, stmt.thenStatement, stateVars, helpers)
  const out: StoreBranchSpec[] = [{ cond: stmt.expression.getText(sf).trim(), mutates: th.target !== undefined, notifies: th.notifies }]
  if (stmt.elseStatement !== undefined) {
    const el = scanMutationAndNotify(ts, stmt.elseStatement, stateVars, helpers)
    out.push({ cond: `else (${stmt.expression.getText(sf).trim()})`, mutates: el.target !== undefined, notifies: el.notifies })
  }
  return out
}

const stepStoreIf = (ts: TsModule, st: import("typescript").IfStatement, stateVars: ReadonlySet<string>, helpers: ReadonlySet<string>, sf: TsSourceFile, acc: BranchAcc): void => {
  if (branchHasReturn(ts, st.thenStatement) || st.elseStatement !== undefined) acc.branches.push(...extractIfBranches(ts, st, stateVars, helpers, sf))
}

const stmtNotifies = (ts: TsModule, st: TsNode, helpers: ReadonlySet<string>, scNotifies: boolean): boolean => scNotifies || isNotifySignal(ts, st) || callsHelper(ts, st, helpers)

const stepStoreStmt = (ts: TsModule, st: TsNode, stateVars: ReadonlySet<string>, helpers: ReadonlySet<string>, sf: TsSourceFile, acc: BranchAcc): void => {
  if (ts.isIfStatement(st)) return stepStoreIf(ts, st, stateVars, helpers, sf, acc)
  const sc = scanMutationAndNotify(ts, st, stateVars, helpers)
  acc.mut = acc.mut || sc.target !== undefined
  acc.notify = acc.notify || stmtNotifies(ts, st, helpers, sc.notifies)
}

const hasFallbackBranch = (acc: BranchAcc): boolean => acc.mut || acc.notify || acc.branches.length === 0

const extractFnStoreBranches = (ts: TsModule, body: TsNode, stateVars: ReadonlySet<string>, helpers: ReadonlySet<string>, sf: TsSourceFile): StoreBranchSpec[] => {
  if (!ts.isBlock(body)) return [{ cond: "body", mutates: scanMutationAndNotify(ts, body, stateVars, helpers).target !== undefined, notifies: bodyNotifiesDirectly(ts, body) }]
  const acc: BranchAcc = { mut: false, notify: false, branches: [] }
  body.statements.forEach((st) => stepStoreStmt(ts, st, stateVars, helpers, sf, acc))
  if (hasFallbackBranch(acc)) acc.branches.push({ cond: "default", mutates: acc.mut, notifies: acc.notify })
  return acc.branches
}

const isSilentBranch = (b: StoreBranchSpec): boolean => b.mutates && !b.notifies
const shouldSkipStoreFn = (ts: TsModule, name: string, fn: FnNode, stateVars: ReadonlySet<string>, helpers: ReadonlySet<string>): boolean =>
  fn.body === undefined || SUB_NAME_RE.test(name) || scanMutationAndNotify(ts, fn.body, stateVars, helpers).target === undefined

const collectStoreFnOb = (ts: TsModule, unit: ParseUnit, name: string, fn: FnNode, stateVars: ReadonlySet<string>, helpers: ReadonlySet<string>, obs: StoreObs): void => {
  if (shouldSkipStoreFn(ts, name, fn, stateVars, helpers) || fn.body === undefined) return
  const branches = extractFnStoreBranches(ts, fn.body, stateVars, helpers, unit.sf)
  const id = `StoreNotify_${safeDafnyId(name, "fn")}_${obs.fns.length}`
  obs.fns.push({ id, name, branches })
  obs.meta.set(id, { name, line: lineOf(unit.sf, fn), branch: branches.find(isSilentBranch)?.cond ?? "default" })
}

const recordSyncStoreCallOb = (ts: TsModule, call: CallExpr, localFns: ReadonlyMap<string, FnNode>, obs: StoreObs): void => {
  const subFn = resolveFnArg(ts, call.arguments[0], localFns)
  if (subFn?.body !== undefined) obs.subs.push({ id: `StrictModeSub_${obs.subs.length}`, hasCleanup: hasValueReturn(ts, subFn.body) })
  const snapFn = resolveFnArg(ts, call.arguments[1], localFns)
  if (snapFn?.body !== undefined) obs.snaps.push({ id: `SnapIdem_${obs.snaps.length}`, freshAlloc: findFreshReturn(ts, snapFn.body) !== undefined })
}

const recordCallOb = (ts: TsModule, call: CallExpr, localFns: ReadonlyMap<string, FnNode>, stateVars: ReadonlySet<string>, mutators: ReadonlySet<string>, obs: StoreObs): void => {
  const callee = fastCalleeName(ts, call.expression)
  if (SYNC_STORE_CALLEES.has(callee)) recordSyncStoreCallOb(ts, call, localFns, obs)
  if (LAYOUT_EFFECT_CALLEES.has(callee))
    obs.fences.push({ id: `CommitFence_${obs.fences.length}`, writesInCommit: layoutEffectHit(ts, call.arguments[0], stateVars, mutators) !== undefined })
}

const maybeEmitSilent = (
  file: string,
  id: string,
  m: { readonly name: string; readonly line: number; readonly branch: string },
  failed: ReadonlySet<string>,
  out: ReactTreeDeepFinding[],
  level: "smt-proved" | "static-ir-proved"
): void => {
  if (!failed.has(id) || out.some((f) => f.file === file && f.code === "react-sync-store-silent-mutation" && f.component === m.name)) return
  out.push({
    code: "react-sync-store-silent-mutation",
    severity: "error",
    check: "concurrent",
    component: m.name,
    file,
    line: m.line,
    level,
    message: `Function \`${m.name}\` mutates external store state without notifying subscribers on branch \`${m.branch}\`.`,
    counterexample: `Take branch \`${m.branch}\` in ${m.name}() -> store mutates via SilentWrite -> NotifyInvariant violated; subscribers never re-render.`,
  })
}

const collectFileStoreObs = (ts: TsModule, unit: ParseUnit): StoreObs => {
  const localFns = collectLocalFns(ts, unit.sf)
  const stateVars = collectModuleMutables(ts, unit.sf, true)
  const helpers = collectNotifyHelpers(ts, localFns)
  const mutators = collectMutatorFns(ts, localFns, stateVars)
  const obs: StoreObs = { fns: [], snaps: [], subs: [], fences: [], meta: new Map() }
  if (unit.sf.text.includes("useSyncExternalStore")) localFns.forEach((fn, name) => collectStoreFnOb(ts, unit, name, fn, stateVars, helpers, obs))
  const visitCalls = (node: TsNode): void => {
    if (ts.isCallExpression(node)) recordCallOb(ts, node, localFns, stateVars, mutators, obs)
    ts.forEachChild(node, visitCalls)
  }
  visitCalls(unit.sf)
  return obs
}

const fallbackSilentSet = (obs: StoreObs): ReadonlySet<string> => {
  const out = new Set<string>()
  for (const fn of obs.fns) {
    if (fn.branches.some(isSilentBranch)) out.add(fn.id)
  }
  return out
}

const runStoreKernelForFile = async (
  ts: TsModule,
  unit: ParseUnit,
  opts: ReactTreeDeepOptions,
  out: ReactTreeDeepFinding[]
): Promise<{ readonly receipt?: EngineReceipt; readonly proved: boolean }> => {
  const obs = collectFileStoreObs(ts, unit)
  const modName = uniqueModuleName("UserExtStore", unit.path)
  const src = buildExternalStoreModule(modName, obs)
  if (src === undefined) return { proved: false }
  const res = await runKernelObligations("react/ExternalStore", modName, src, unit.path, opts)
  const active = isKernelActive(res)
  const level = active ? "smt-proved" : "static-ir-proved"
  const hitIds = res.status === "refuted" ? failedMemberSet(res) : res.status === "proved" ? new Set<string>() : fallbackSilentSet(obs)
  obs.meta.forEach((m, id) => maybeEmitSilent(unit.path, id, m, hitIds, out, level))
  return { ...(res.receipt !== undefined ? { receipt: res.receipt } : {}), proved: active }
}

const runOneStoreFile = async (
  ts: TsModule,
  file: ReactTreeSourceFile,
  hasSsr: boolean,
  opts: ReactTreeDeepOptions,
  findings: ReactTreeDeepFinding[],
  receipts: EngineReceipt[]
): Promise<boolean> => {
  const unit = { path: file.path, sf: getReactSourceFile(ts, file) }
  inspectUnit(ts, unit, hasSsr, findings)
  const kr = await runStoreKernelForFile(ts, unit, opts, findings)
  maybePushReceipt(receipts, kr.receipt)
  return kr.proved
}

const finishStoreResult = (findings: ReactTreeDeepFinding[], receipts: EngineReceipt[], hasFormal: boolean): ReactTreeCheckResult => {
  const level = hasFormal ? ("smt-proved" as const) : ("static-ir-proved" as const)
  const ok = !findings.some((f) => f.severity === "error")
  const proved = ok
    ? [{ subject: "useSyncExternalStore", property: "ExternalStoreContract", level, detail: "All checked external store contracts passed ReactExternalStore verification." }]
    : []
  return upgradeResultWithReceipts(findings, proved, receipts, hasFormal)
}

const runStoreFiles = async (ts: TsModule, files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions): Promise<ReactTreeCheckResult> => {
  const hasSsr = files.some((f) => SSR_CUE_RE.test(f.code))
  let findings: ReactTreeDeepFinding[] = []
  const receipts: EngineReceipt[] = []
  let hasFormal = false
  for (const file of files) {
    const proved = await runOneStoreFile(ts, file, hasSsr, opts, findings, receipts)
    hasFormal = hasFormal || proved
    findings = proved ? markFileSmt(findings, file.path) : findings
  }
  return finishStoreResult(findings, receipts, hasFormal)
}

/** Verify React 19 `useSyncExternalStore` contracts across the supplied source files. */
export const verifySyncStore = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  if (!files.some((f) => SYNC_STORE_CUE_RE.test(f.code))) return emptyCheckResult()
  const ts = await loadTypeScript()
  return ts === undefined ? emptyCheckResult() : runStoreFiles(ts, files, opts)
}
