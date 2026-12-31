// lemmascript-exempt(io-adapter): Lowers React tree CFG/IR facts into Bayleaf Dafny kernel modules and Z3 SMT-LIB2 obligations.
import type { EngineReceipt, ProofLevel, ReceiptClaim } from "../../../receipt"
import { proveAgainstFrameworkKernel, type ComposeKernelResult, type KernelId } from "../../kernel-compose"
import { runZ3Smt2, type SmtRunResult } from "../../smt"
import type { ReactTreeCheckResult, ReactTreeDeepFinding, ReactTreeDeepOptions } from "./index"

export interface StoreBranchSpec {
  readonly cond: string
  readonly mutates: boolean
  readonly notifies: boolean
}
export interface StoreFnSpec {
  readonly id: string
  readonly name: string
  readonly branches: readonly StoreBranchSpec[]
}
export interface SnapSpec {
  readonly id: string
  readonly freshAlloc: boolean
}
export interface SubSpec {
  readonly id: string
  readonly hasCleanup: boolean
}
export interface CommitFenceSpec {
  readonly id: string
  readonly writesInCommit: boolean
}
export interface ExtStoreObligations {
  readonly fns: readonly StoreFnSpec[]
  readonly snaps: readonly SnapSpec[]
  readonly subs: readonly SubSpec[]
  readonly fences: readonly CommitFenceSpec[]
}

export interface ReducerArmSpec {
  readonly label: string
  readonly changesState: boolean
  readonly returnsSameRef: boolean
  readonly mutatesInPlace: boolean
}
export interface ReducerSpec {
  readonly id: string
  readonly name: string
  readonly arms: readonly ReducerArmSpec[]
}
export interface RenderAdjSpec {
  readonly id: string
  readonly guarded: boolean
}
export interface PuritySpec {
  readonly id: string
  readonly impure: boolean
}
export interface UpdateQueueObligations {
  readonly reducers: readonly ReducerSpec[]
  readonly adjustments: readonly RenderAdjSpec[]
  readonly purities: readonly PuritySpec[]
}

export type LoweredAsyncStep = "SyncWrite" | "AwaitBoundary" | "RewrapTransitionWrite"
export interface TransitionPathSpec {
  readonly id: string
  readonly steps: readonly LoweredAsyncStep[]
}
export interface OptimisticSpec {
  readonly id: string
  readonly mode: "id-update" | "id-delete" | "index-clobber" | "non-commutative"
}
export interface BoundaryPathSpec {
  readonly id: string
  readonly hasSuspense: boolean
  readonly hasErrorBoundary: boolean
}
export interface TransitionsObligations {
  readonly paths: readonly TransitionPathSpec[]
  readonly optimistic: readonly OptimisticSpec[]
  readonly boundaries: readonly BoundaryPathSpec[]
}

export type LoweredPhase = "Mutation" | "LayoutCleanup" | "LayoutSetup" | "Paint" | "PassiveCleanup" | "PassiveSetup"
export interface CommitOrderSpec {
  readonly id: string
  readonly readerPhase: LoweredPhase
  readonly writerPhase: LoweredPhase
  readonly readerBeforeWriter: boolean
}
export interface RefLifecycleSpec {
  readonly id: string
  readonly balanced: boolean
}
export interface RenderCommitObligations {
  readonly orders: readonly CommitOrderSpec[]
  readonly refs: readonly RefLifecycleSpec[]
}

export interface KeyCheckSpec {
  readonly id: string
  readonly kind: "unique" | "duplicate" | "unstable" | "index"
}
export interface IdentityIsoSpec {
  readonly id: string
  readonly keyed: boolean
}
export interface HydrationSpec {
  readonly id: string
  readonly deterministic: boolean
}
export interface FlightPropSpec {
  readonly id: string
  readonly kind: "serializable" | "function" | "class" | "symbol"
}
export interface ReconcileObligations {
  readonly keys: readonly KeyCheckSpec[]
  readonly identities: readonly IdentityIsoSpec[]
  readonly hydrations: readonly HydrationSpec[]
  readonly flights: readonly FlightPropSpec[]
}

export interface MemoCompSpec {
  readonly constTrue: boolean
  readonly constFalse: boolean
  readonly unsafeNested: boolean
  readonly symmetric: boolean
}

const SAFE_ID_RE = /[^A-Za-z0-9_]/g
export const safeDafnyId = (raw: string, fallback: string): string => {
  const cleaned = raw.replace(SAFE_ID_RE, "_").replace(/^_+/, "")
  return cleaned.length > 0 && !/^\d/.test(cleaned) ? cleaned : fallback
}

export const uniqueModuleName = (prefix: string, file: string): string => {
  let hash = 2166136261
  for (let i = 0; i < file.length; i += 1) hash = Math.imul(hash ^ file.charCodeAt(i), 16777619)
  return `${prefix}_${(hash >>> 0).toString(16)}`
}

export const failedMemberSet = (res: ComposeKernelResult | undefined): ReadonlySet<string> => {
  const set = new Set<string>()
  if (res === undefined) return set
  for (const m of res.failedMembers) {
    const dot = m.name.indexOf(".")
    set.add(dot >= 0 ? m.name.slice(dot + 1) : m.name)
  }
  return set
}

const optFields = (opts: ReactTreeDeepOptions) => ({
  ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

export const runKernelObligations = async (
  kernelId: KernelId,
  userModuleName: string,
  userModuleSource: string,
  fileName: string,
  opts: ReactTreeDeepOptions
): Promise<ComposeKernelResult> =>
  proveAgainstFrameworkKernel({
    kernelId,
    userModuleName,
    userModuleSource,
    fileName,
    ruleId: `screenproof/react-kernel/${kernelId}/${userModuleName}`,
    timeoutMs: opts.timeoutMs ?? 8_000,
    ...optFields(opts),
  })

const storeBranchExpr = (b: StoreBranchSpec, idx: number, isLast: boolean): string => {
  const action = !b.mutates ? "s" : b.notifies ? "NotifyingWrite(s, newVal)" : "SilentWrite(s, newVal)"
  return isLast ? action : `if branch == ${idx} then ${action} else `
}

const emitStoreFn = (spec: StoreFnSpec): string => {
  const branches = spec.branches.length > 0 ? spec.branches : [{ cond: "entry", mutates: false, notifies: true }]
  const body = branches.map((b, i) => storeBranchExpr(b, i, i === branches.length - 1)).join("")
  return [
    `  function Apply_${spec.id}(s: Store, branch: nat, newVal: int): Store`,
    `    requires StoreWellFormed(s) && !s.inCommitWindow && NotifyInvariant(s)`,
    `  { ${body} }`,
    `  lemma ${spec.id}(s: Store, branch: nat, newVal: int)`,
    `    requires StoreWellFormed(s) && !s.inCommitWindow && NotifyInvariant(s) && branch < ${branches.length}`,
    `    ensures NotifyInvariant(Apply_${spec.id}(s, branch, newVal))`,
    `  {}`,
  ].join("\n")
}

const emitSnapLemma = (spec: SnapSpec): string => {
  const expr = (n: string) => (spec.freshAlloc ? `ReadUnstableSnapshot(s, ${n})` : "ReadStableSnapshot(s)")
  return `  lemma ${spec.id}(s: Store, n1: nat, n2: nat)\n    requires n1 != n2\n    ensures ${expr("n1")} == ${expr("n2")}\n  {}`
}

const emitSubLemma = (spec: SubSpec): string => {
  const cleanup = spec.hasCleanup ? "Unsubscribe(afterMount, c)" : "afterMount"
  const unmount = spec.hasCleanup ? "Unsubscribe(afterRemount, c)" : "afterRemount"
  return [
    `  lemma ${spec.id}(s: Store, c: nat)`,
    `    requires StoreWellFormed(s) && c !in s.listeners && CountOf(s.subCounts, c) == 0`,
    `    ensures var afterMount := Subscribe(s, c);`,
    `      var afterCleanup := ${cleanup};`,
    `      var afterRemount := Subscribe(afterCleanup, c);`,
    `      var afterUnmount := ${unmount};`,
    `      CountOf(afterRemount.subCounts, c) == 1 && CountOf(afterUnmount.subCounts, c) == 0`,
    `  {}`,
  ].join("\n")
}

const emitFenceLemma = (spec: CommitFenceSpec): string => {
  if (spec.writesInCommit) {
    return [
      `  lemma ${spec.id}(s: Store, newVal: int)`,
      `    requires StoreWellFormed(s) && s.inCommitWindow`,
      `    ensures SilentWrite(s, newVal).version == s.version`,
      `  {}`,
    ].join("\n")
  }
  return [
    `  lemma ${spec.id}(s: Store, cmds: seq<StoreCmd>)`,
    `    requires StoreWellFormed(s) && s.inCommitWindow`,
    `    ensures RunFenced(s, cmds).version == s.version`,
    `  { CommitWindowFenceFreezesVersion(s, cmds); }`,
  ].join("\n")
}

/** Lower external store obligations into a `ReactExternalStore` Dafny module. */
export const buildExternalStoreModule = (modName: string, ob: ExtStoreObligations): string | undefined => {
  const parts = [...ob.fns.map(emitStoreFn), ...ob.snaps.map(emitSnapLemma), ...ob.subs.map(emitSubLemma), ...ob.fences.map(emitFenceLemma)]
  if (parts.length === 0) return undefined
  return `module ${modName} {\n  import opened ReactExternalStore\n${parts.join("\n")}\n}`
}

const armReturnExpr = (arm: ReducerArmSpec): string => {
  if (arm.mutatesInPlace && arm.returnsSameRef) return "prev"
  return arm.changesState ? "Ref(id + 1)" : "prev"
}

const emitReducer = (spec: ReducerSpec): string => {
  const arms = spec.arms.length > 0 ? spec.arms : [{ label: "default", changesState: false, returnsSameRef: true, mutatesInPlace: false }]
  const body = arms.map((a, i) => (i === arms.length - 1 ? armReturnExpr(a) : `if arm == ${i} then ${armReturnExpr(a)} else `)).join("")
  const changeCond = arms.map((a, i) => (a.changesState ? `arm == ${i}` : "")).filter(Boolean)
  const req = changeCond.length > 0 ? `(${changeCond.join(" || ")})` : "arm == 999"
  if (changeCond.length === 0) {
    return `  lemma ${spec.id}(id: nat)\n    ensures ShouldBailout(Ref(id), Ref(id))\n  {}`
  }
  return [
    `  function Arm_${spec.id}(id: nat, prev: Value, arm: nat): Value { ${body} }`,
    `  lemma ${spec.id}(id: nat, arm: nat)`,
    `    requires arm < ${arms.length} && ${req}`,
    `    ensures !ShouldBailout(Ref(id), Arm_${spec.id}(id, Ref(id), arm))`,
    `  {}`,
  ].join("\n")
}

const emitRenderAdj = (spec: RenderAdjSpec): string =>
  spec.guarded
    ? `  lemma ${spec.id}(cur: int, target: int)\n    ensures var d := if cur <= target then target - cur else cur - target; IterGuarded(cur, target, d) == target\n  { GuardedRenderAdjustmentTerminates(cur, target); }`
    : `  lemma ${spec.id}(s0: int, k: nat)\n    ensures ShouldBailout(Num(UnguardedStep(s0, k)), Num(UnguardedStep(s0, k + 1)))\n  {}`

const emitPurity = (spec: PuritySpec): string => {
  const step = spec.impure ? "env + 1" : "env"
  return [
    `  function Render_${spec.id}(env: int): int { ${step} }`,
    `  lemma ${spec.id}(env: int)`,
    `    ensures Render_${spec.id}(Render_${spec.id}(env)) == Render_${spec.id}(env)`,
    `  {}`,
  ].join("\n")
}

/** Lower reducer, render-phase adjustment, and StrictMode purity obligations into `ReactUpdateQueue`. */
export const buildUpdateQueueModule = (modName: string, ob: UpdateQueueObligations): string | undefined => {
  const parts = [...ob.reducers.map(emitReducer), ...ob.adjustments.map(emitRenderAdj), ...ob.purities.map(emitPurity)]
  if (parts.length === 0) return undefined
  return `module ${modName} {\n  import opened ReactUpdateQueue\n${parts.join("\n")}\n}`
}

const memoCmpBody = (spec: MemoCompSpec): string => {
  if (spec.constTrue) return "true"
  if (spec.constFalse) return "false"
  return spec.symmetric ? "(= a b)" : "(<= a b)"
}

/** Verify a `React.memo` comparator's reflexivity, symmetry, non-triviality, and null-safety with Z3. */
export const checkMemoComparatorZ3 = async (spec: MemoCompSpec, ruleId: string, opts: ReactTreeDeepOptions): Promise<SmtRunResult> => {
  const nullAssert = spec.unsafeNested ? "(= midA 0)" : "false"
  const smt2 = [
    "(set-logic QF_LIA)",
    "(declare-const a Int)",
    "(declare-const b Int)",
    "(declare-const midA Int)",
    `(define-fun cmp ((a Int) (b Int)) Bool ${memoCmpBody(spec)})`,
    "(assert (or (not (cmp a a)) (not (= (cmp a b) (cmp b a))) (and (not (= a b)) (cmp a b))",
    `  ${nullAssert}))`,
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runZ3Smt2(smt2, { logic: "QF_LIA", ruleId, timeoutMs: opts.timeoutMs ?? 3_000, ...optFields(opts) })
}

const emitTransPath = (spec: TransitionPathSpec): string => {
  const seq = `[${spec.steps.join(", ")}]`
  const hasPostAwaitBare = spec.steps.some((st, i) => st === "SyncWrite" && spec.steps.slice(0, i).includes("AwaitBoundary"))
  if (hasPostAwaitBare) {
    return [
      `  function WalkScope_${spec.id}(inS: bool, steps: seq<AsyncStep>): bool decreases |steps|`,
      `  { if |steps| == 0 then inS else WalkScope_${spec.id}(StepScope(inS, steps[0]), steps[1..]) }`,
      `  predicate AllStayTrans_${spec.id}(inS: bool, steps: seq<AsyncStep>) decreases |steps|`,
      `  { if |steps| == 0 then true else (steps[0] == SyncWrite ==> StepPriority(inS, SyncWrite) == Transition) && AllStayTrans_${spec.id}(StepScope(inS, steps[0]), steps[1..]) }`,
      `  lemma ${spec.id}()`,
      `    ensures AllStayTrans_${spec.id}(true, ${seq})`,
      `  {}`,
    ].join("\n")
  }
  return [`  lemma ${spec.id}()`, `    ensures AllRewrappedStayTransition(${seq}, true)`, `  { PostAwaitRewrappedAlwaysTransition(${seq}, true); }`].join("\n")
}

const emitOptimistic = (spec: OptimisticSpec): string => {
  if (spec.mode === "id-update") {
    return `  lemma ${spec.id}(items: seq<Item>, id1: nat, v1: int, id2: nat, v2: int)\n    requires id1 != id2\n    ensures UpdateById(UpdateById(items, id1, v1), id2, v2) == UpdateById(UpdateById(items, id2, v2), id1, v1)\n  { IdKeyedUpdatesCommuteOnDistinctIds(items, id1, v1, id2, v2); }`
  }
  if (spec.mode === "id-delete") {
    return `  lemma ${spec.id}(items: seq<Item>, fid: nat, oid: nat, ov: int)\n    requires fid != oid\n    ensures var wb := UpdateById(DeleteById(items, fid), oid, ov); var rb := UpdateById(items, oid, ov); forall i :: 0 <= i < |rb| && rb[i].id != fid ==> exists j :: 0 <= j < |wb| && wb[j] == rb[i]\n  { IdKeyedRollbackPreservesOtherIds(items, fid, oid, ov); }`
  }
  if (spec.mode === "index-clobber") {
    return `  lemma ${spec.id}()\n    ensures var base := [Item(5, 0), Item(10, 1), Item(20, 2)]; RemoveAt(base, 0) == [Item(5, 0), Item(20, 2)]\n  {}`
  }
  return `  function NonCommA_${spec.id}(s: int, v: int): int { s + v }\n  function NonCommB_${spec.id}(s: int, f: int): int { s * f }\n  lemma ${spec.id}(s: int, v: int, f: int)\n    ensures NonCommA_${spec.id}(NonCommB_${spec.id}(s, f), v) == NonCommB_${spec.id}(NonCommA_${spec.id}(s, v), f)\n  {}`
}

const emitBoundaryPath = (spec: BoundaryPathSpec): string => {
  const errAnc = spec.hasErrorBoundary ? "[1]" : "[]"
  const suspChild = spec.hasSuspense ? "[Ready(1)]" : "[Suspended]"
  return [
    `  lemma ${spec.id}(errId: nat)`,
    `    ensures !RouteRenderOutcome(RenderThrew(errId), ${errAnc}).Uncaught? && ResolveSuspense(Fallback(0, 0), ${suspChild}, 1, 0).Revealed?`,
    `  {}`,
  ].join("\n")
}

/** Lower async transitions, `useOptimistic`, and boundary dominance into `ReactTransitionsSuspense`. */
export const buildTransitionsModule = (modName: string, ob: TransitionsObligations): string | undefined => {
  const parts = [...ob.paths.map(emitTransPath), ...ob.optimistic.map(emitOptimistic), ...ob.boundaries.map(emitBoundaryPath)]
  if (parts.length === 0) return undefined
  return `module ${modName} {\n  import opened ReactTransitionsSuspense\n${parts.join("\n")}\n}`
}

const emitCommitOrder = (spec: CommitOrderSpec): string => {
  const log = spec.readerBeforeWriter
    ? `[CommitEntry(0, ${spec.readerPhase}, 1, 1), CommitEntry(0, ${spec.writerPhase}, 2, 1)]`
    : `[CommitEntry(0, ${spec.writerPhase}, 2, 1), CommitEntry(0, ${spec.readerPhase}, 1, 1)]`
  return `  lemma ${spec.id}()\n    ensures LogOrderedInCommit(${log}, 0)\n  {}`
}

const emitRefLifecycle = (spec: RefLifecycleSpec): string =>
  spec.balanced
    ? `  lemma ${spec.id}(t: RefTracker, f: nat, g: nat)\n    requires RefInvariant(t) && f !in t.mounted && f !in t.attached\n    ensures RefInvariant(MountAndAttach(t, f, g))\n  { RefOperationsPreserveBalance(t, f, g); }`
    : `  lemma ${spec.id}(t: RefTracker, f: nat)\n    requires RefInvariant(t) && f in t.attached\n    ensures f in DetachAndUnmount(t, f).attached\n  {}`

/** Lower commit-order phase logs and ref lifecycle obligations into `ReactRenderCommit`. */
export const buildRenderCommitModule = (modName: string, ob: RenderCommitObligations): string | undefined => {
  const parts = [...ob.orders.map(emitCommitOrder), ...ob.refs.map(emitRefLifecycle)]
  if (parts.length === 0) return undefined
  return `module ${modName} {\n  import opened ReactRenderCommit\n${parts.join("\n")}\n}`
}

const emitKeyCheck = (spec: KeyCheckSpec): string => {
  if (spec.kind === "unique") {
    return `  lemma ${spec.id}(k1: nat, k2: nat)\n    requires k1 != k2\n    ensures UniqueKeys([Child(k1, 0, 1), Child(k2, 0, 2)])\n  {}`
  }
  if (spec.kind === "unstable") {
    return `  lemma ${spec.id}(k1: nat, k2: nat)\n    requires k1 != k2\n    ensures FindMatch([Child(k1, 0, 1)], k2, 0) >= 0\n  {}`
  }
  return `  lemma ${spec.id}(k: nat)\n    ensures UniqueKeys([Child(k, 0, 1), Child(k, 0, 2)])\n  {}`
}

const emitIdentityIso = (spec: IdentityIsoSpec): string =>
  spec.keyed
    ? `  lemma ${spec.id}(id1: nat, id2: nat)\n    requires id1 != id2\n    ensures ReconcileChild([Child(id1, 0, 100)], Child(id2, 0, 200)).stateId == 200\n  {}`
    : `  lemma ${spec.id}(k: nat)\n    ensures ReconcileChild([Child(k, 0, 100)], Child(k, 0, 200)).stateId == 200\n  {}`

const emitHydration = (spec: HydrationSpec): string =>
  spec.deterministic
    ? `  lemma ${spec.id}(v: int)\n    ensures CanHydrate(RenderEnvNode(v), RenderEnvNode(v))\n  { HydrationSoundAndComplete(RenderEnvNode(v), RenderEnvNode(v)); }`
    : `  lemma ${spec.id}(sEnv: int, cEnv: int)\n    requires sEnv != cEnv\n    ensures CanHydrate(RenderEnvNode(sEnv), RenderEnvNode(cEnv))\n  {}`

const WIRE_EXPR: Readonly<Record<FlightPropSpec["kind"], string>> = {
  serializable: "WInt(1)",
  function: "WFunction(0)",
  class: "WClassInst(0)",
  symbol: "WSymbol(0)",
}

const emitFlight = (spec: FlightPropSpec): string => `  lemma ${spec.id}()\n    ensures SerializeFlight(${WIRE_EXPR[spec.kind]}).FlightOk?\n  {}`

/** Lower reconciliation keys, identity isolation, hydration, and RSC Flight checks into `ReactReconcileHydration`. */
export const buildReconcileModule = (modName: string, ob: ReconcileObligations): string | undefined => {
  const parts = [...ob.keys.map(emitKeyCheck), ...ob.identities.map(emitIdentityIso), ...ob.hydrations.map(emitHydration), ...ob.flights.map(emitFlight)]
  if (parts.length === 0) return undefined
  return `module ${modName} {\n  import opened ReactReconcileHydration\n${parts.join("\n")}\n}`
}

/** Verify pairwise key injectivity using Z3 SMT-LIB2 (`QF_LIA`). */
export const checkKeyInjectivityZ3 = async (keys: readonly KeyCheckSpec[], ruleId: string, opts: ReactTreeDeepOptions): Promise<SmtRunResult> => {
  const keyExpr = keys.some((k) => k.kind !== "unique") ? "0" : "x"
  const smt2 = [
    "(set-logic QF_LIA)",
    "(declare-const i Int)",
    "(declare-const j Int)",
    "(assert (not (= i j)))",
    `(define-fun keyOf ((x Int)) Int ${keyExpr})`,
    "(assert (= (keyOf i) (keyOf j)))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  return runZ3Smt2(smt2, { logic: "QF_LIA", ruleId, timeoutMs: opts.timeoutMs ?? 3_000, ...optFields(opts) })
}

export const collectReceipts = (results: readonly (ComposeKernelResult | undefined)[]): EngineReceipt[] => {
  const out: EngineReceipt[] = []
  for (const r of results) {
    if (r?.receipt !== undefined) out.push(r.receipt)
  }
  return out
}

export const collectSmtReceipts = (results: readonly (SmtRunResult | undefined)[]): EngineReceipt[] => {
  const out: EngineReceipt[] = []
  for (const r of results) {
    if (r?.receipt !== undefined) out.push(r.receipt)
  }
  return out
}

export const isKernelActive = (res: ComposeKernelResult): boolean => res.status === "proved" || res.status === "refuted"
export const isSmtActive = (res: SmtRunResult): boolean => res.status === "unsat" || res.status === "sat"
export const maybePushReceipt = (out: EngineReceipt[], receipt: EngineReceipt | undefined): void => {
  if (receipt !== undefined) out.push(receipt)
}
export const markFileSmt = (findings: ReactTreeDeepFinding[], file: string): ReactTreeDeepFinding[] =>
  findings.map((f) => (f.file === file ? { ...f, level: "smt-proved" as const } : f))
export const markAllSmt = (findings: ReactTreeDeepFinding[]): ReactTreeDeepFinding[] => findings.map((f) => ({ ...f, level: "smt-proved" as const }))

export const upgradeResultWithReceipts = (
  findings: readonly ReactTreeDeepFinding[],
  proved: readonly ReceiptClaim[],
  receipts: readonly EngineReceipt[],
  hasFormal: boolean
): ReactTreeCheckResult => {
  const level: ProofLevel = hasFormal ? "smt-proved" : "static-ir-proved"
  return {
    ok: !findings.some((f) => f.severity === "error"),
    proofLevel: level,
    findings,
    proved,
    receipts,
  }
}
