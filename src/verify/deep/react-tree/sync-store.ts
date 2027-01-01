// React 19 useSyncExternalStore contract verifier (unstable snapshot, SSR snapshot, silent mutation, layout-effect write, subscribe leak).
import { lineOf, loadTypeScript, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { EngineReceipt } from "../../../receipt"
import {
  emitFenceLemma,
  emitSnapLemma,
  emitStoreFn,
  emitSubLemma,
  failedMemberSet,
  safeDafnyId,
  upgradeResultWithReceipts,
  type CommitFenceSpec,
  type SnapSpec,
  type StoreBranchSpec,
  type StoreFnSpec,
  type SubSpec,
} from "./bayleaf-lower"
import { createSharedKernelBatch, isKernelResActive, pushMeta, receiptOf, type SharedKernelBatch } from "./kernel-batch"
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
const SYNC_STORE_FILE_CUE_RE = /\b(?:useSyncExternalStore|useLayoutEffect)\b/
const RN_IMPORT_RE = /\b(?:from\s+|require\s*\(\s*)["'](?:react-native(?:[-/][^"']*)?|expo(?:[-/][^"']*)?)["']/
const SSR_CUE_RE = /["']use client["']|\bfrom\s+["'](?:next\/|@?remix-run|react-dom\/server)|\brenderTo(?:String|PipeableStream|ReadableStream)\s*\(|\bhydrateRoot\s*\(/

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
  readonly meta: Map<string, { readonly name: string; readonly line: number; readonly branch: string; readonly multiBranch: boolean }>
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
  obs.meta.set(id, { name, line: lineOf(unit.sf, fn), branch: branches.find(isSilentBranch)?.cond ?? "default", multiBranch: branches.length >= 2 })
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

type StoreFnMeta = { readonly file: string; readonly name: string; readonly line: number; readonly branch: string; readonly multiBranch: boolean }
type StoreBatchAcc = {
  readonly fnMeta: Map<string, StoreFnMeta[]>
  readonly fallbackIds: Set<string>
  readonly matched: Set<string>
  hasMultiBranch: boolean
}

const storeFnSig = (fn: StoreFnSpec): string => {
  const b = fn.branches.length > 0 ? fn.branches : [{ cond: "entry", mutates: false, notifies: true }]
  return `storeFn:${b.map((x) => `${x.mutates ? 1 : 0}${x.notifies ? 1 : 0}`).join("")}`
}

const enqueueOneStoreFn = (file: string, fn: StoreFnSpec, obs: StoreObs, kb: ReturnType<SharedKernelBatch["forKernel"]>, acc: StoreBatchAcc): void => {
  const id = kb.add(storeFnSig(fn), "StoreNotify", (lid) => emitStoreFn({ ...fn, id: lid }))
  const m = obs.meta.get(fn.id)
  if (m !== undefined) {
    pushMeta(acc.fnMeta, id, { file, ...m })
    if (m.multiBranch) acc.hasMultiBranch = true
  }
  if (fn.branches.some(isSilentBranch)) acc.fallbackIds.add(id)
}

const enqueueStoreLeaves = (obs: StoreObs, kb: ReturnType<SharedKernelBatch["forKernel"]>): void => {
  obs.snaps.forEach((s) => kb.add(`snap:${Number(s.freshAlloc)}`, "SnapIdem", (lid) => emitSnapLemma({ ...s, id: lid })))
  obs.subs.forEach((s) => kb.add(`sub:${Number(s.hasCleanup)}`, "StrictModeSub", (lid) => emitSubLemma({ ...s, id: lid })))
  obs.fences.forEach((f) => kb.add(`fence:${Number(f.writesInCommit)}`, "CommitFence", (lid) => emitFenceLemma({ ...f, id: lid })))
}

const enqueueStoreObs = (file: string, obs: StoreObs, batch: SharedKernelBatch, acc: StoreBatchAcc): void => {
  const kb = batch.forKernel("react/ExternalStore")
  obs.fns.forEach((fn) => enqueueOneStoreFn(file, fn, obs, kb, acc))
  enqueueStoreLeaves(obs, kb)
}

const collectOneStoreFile = (
  ts: TsModule,
  file: ReactTreeSourceFile,
  hasSsr: boolean,
  opts: ReactTreeDeepOptions,
  batch: SharedKernelBatch,
  findings: ReactTreeDeepFinding[],
  acc: StoreBatchAcc
): void => {
  if (!SYNC_STORE_FILE_CUE_RE.test(file.code)) return
  const unit = { path: file.path, sf: getReactSourceFile(ts, file, opts.astCache) }
  const fileHasSsr = hasSsr && !RN_IMPORT_RE.test(file.code)
  inspectUnit(ts, unit, fileHasSsr, findings)
  const obs = collectFileStoreObs(ts, unit)
  enqueueStoreObs(unit.path, obs, batch, acc)
  acc.matched.add(unit.path)
}

const finishStoreResult = (findings: ReactTreeDeepFinding[], receipts: EngineReceipt[], hasSymbolicStore: boolean): ReactTreeCheckResult => {
  const level = hasSymbolicStore ? ("smt-proved" as const) : ("static-ir-proved" as const)
  const ok = !findings.some((f) => f.severity === "error")
  const proved = ok
    ? [
        {
          subject: "useSyncExternalStore",
          property: "ExternalStoreContract",
          level,
          detail: hasSymbolicStore
            ? "Multi-branch store update notification invariant (Apply_<fn>) proved against ReactExternalStore."
            : "All checked external store contracts passed ReactExternalStore verification.",
        },
      ]
    : []
  return upgradeResultWithReceipts(findings, proved, receipts, hasSymbolicStore)
}

const applyStoreSilentFindings = (acc: StoreBatchAcc, hitIds: ReadonlySet<string>, findings: ReactTreeDeepFinding[], active: boolean): void => {
  acc.fnMeta.forEach((metas, id) => {
    for (const m of metas) {
      const level = active && m.multiBranch ? "smt-proved" : "static-ir-proved"
      maybeEmitSilent(m.file, id, m, hitIds, findings, level)
    }
  })
}

const markMatchedStoreSmt = (findings: readonly ReactTreeDeepFinding[], acc: StoreBatchAcc): ReactTreeDeepFinding[] => {
  const multiNames = new Set<string>()
  acc.fnMeta.forEach((metas) => metas.forEach((m) => (m.multiBranch ? multiNames.add(`${m.file}::${m.name}`) : undefined)))
  return findings.map((f) => (f.code === "react-sync-store-silent-mutation" && multiNames.has(`${f.file}::${f.component}`) ? { ...f, level: "smt-proved" as const } : f))
}

const resolveStoreHitIds = (res: ReturnType<SharedKernelBatch["resultOf"]>, fallbackIds: ReadonlySet<string>): ReadonlySet<string> => {
  if (res?.status === "refuted") return failedMemberSet(res)
  return res?.status === "proved" ? new Set<string>() : fallbackIds
}

const finalizeStoreBatch = (acc: StoreBatchAcc, findings: ReactTreeDeepFinding[], batch: SharedKernelBatch): ReactTreeCheckResult => {
  const res = batch.resultOf("react/ExternalStore")
  const active = isKernelResActive(res)
  const hasSymbolicStore = active && acc.hasMultiBranch
  applyStoreSilentFindings(acc, resolveStoreHitIds(res, acc.fallbackIds), findings, active)
  return finishStoreResult(hasSymbolicStore ? markMatchedStoreSmt(findings, acc) : findings, receiptOf(res), hasSymbolicStore)
}

/** Collect `useSyncExternalStore` obligations across matched files into a shared `ExternalStore` kernel batch. */
export const prepareSyncStore = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions, batch: SharedKernelBatch): Promise<() => ReactTreeCheckResult> => {
  if (!files.some((f) => SYNC_STORE_CUE_RE.test(f.code))) return emptyCheckResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyCheckResult
  const hasSsr = files.some((f) => SSR_CUE_RE.test(f.code))
  const findings: ReactTreeDeepFinding[] = []
  const acc: StoreBatchAcc = { fnMeta: new Map(), fallbackIds: new Set(), matched: new Set(), hasMultiBranch: false }
  for (const file of files) collectOneStoreFile(ts, file, hasSsr, opts, batch, findings, acc)
  return () => finalizeStoreBatch(acc, findings, batch)
}

/** Verify React 19 `useSyncExternalStore` contracts across the supplied source files. */
export const verifySyncStore = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareSyncStore(files, opts, batch)
  await batch.flush(opts)
  return finish()
}
