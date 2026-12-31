// SolidJS fine-grained reactive owner and tracking graph contracts:
// 1. Props proxy & signal getter tracking (destructured/top-level snapshot read vs tracked read)
// 2. createMemo purity (no signal setter writes during glitch-free diamond evaluation)
// 3. createEffect acyclic signal update (direct self-cycle and 2-node SCC cycle without untrack/guard)
// 4. Reactive Owner lifetime across await (post-await signal read or onCleanup executes with null Owner)
// 5. onCleanup teardown pairing for timers, event listeners, and subscriptions inside createEffect
module SolidSignalsKernel {
  // ---- 1. Props proxy & signal getter tracking ----

  datatype ReadSite = TopLevelBody | ReactiveTracking

  datatype PropsAccess =
    | DestructuredParam
    | TopLevelSignalRead
    | TrackedPropAccess
    | TrackedSignalRead

  datatype PropUpdate = PropUpdate(oldVal: int, newVal: int)

  predicate PreservesTracking(access: PropsAccess, site: ReadSite)
  {
    match access {
      case DestructuredParam => false
      case TopLevelSignalRead => false
      case TrackedPropAccess => site == ReactiveTracking
      case TrackedSignalRead => site == ReactiveTracking
    }
  }

  function ReadPropSnapshot(u: PropUpdate, access: PropsAccess, site: ReadSite): int
  {
    if PreservesTracking(access, site) then u.newVal else u.oldVal
  }

  datatype LiveBinding = LiveBinding(
    initialVal: int,
    observedVal: int,
    tracked: bool
  )

  function UpdateBinding(b: LiveBinding, newVal: int): LiveBinding
  {
    if b.tracked then LiveBinding(b.initialVal, newVal, true)
    else LiveBinding(b.initialVal, b.initialVal, false)
  }

  predicate BindingConsistent(b: LiveBinding, latestVal: int)
  {
    b.tracked && b.observedVal == latestVal
  }

  lemma DestructureBreaksLiveUpdate(u: PropUpdate)
    requires u.oldVal != u.newVal
    ensures ReadPropSnapshot(u, DestructuredParam, TopLevelBody) != u.newVal
    ensures ReadPropSnapshot(u, TopLevelSignalRead, TopLevelBody) != u.newVal
    ensures ReadPropSnapshot(u, TrackedPropAccess, ReactiveTracking) == u.newVal
    ensures ReadPropSnapshot(u, TrackedSignalRead, ReactiveTracking) == u.newVal
  {
    assert PreservesTracking(TrackedPropAccess, ReactiveTracking);
    assert !PreservesTracking(DestructuredParam, TopLevelBody);
  }

  lemma TrackedBindingFollowsUpdates(initialVal: int, v1: int, v2: int)
    ensures BindingConsistent(UpdateBinding(UpdateBinding(LiveBinding(initialVal, initialVal, true), v1), v2), v2)
    ensures v2 != initialVal ==> !BindingConsistent(UpdateBinding(LiveBinding(initialVal, initialVal, false), v2), v2)
  {
  }

  // ---- 2. createMemo purity & glitch-free diamond evaluation ----

  datatype EvalPhase = MemoEval | EffectRun | EventHandler
  datatype WriteOp = NoWrite | WriteSignal(sigId: int)

  datatype MemoState = MemoState(
    phase: EvalPhase,
    version: int,
    dirty: bool,
    writeCount: int
  )

  datatype DiamondState = DiamondState(
    root: int,
    left: int,
    right: int,
    sink: int
  )

  predicate ValidMemoState(m: MemoState)
  {
    m.version >= 0 && m.writeCount == 0
  }

  predicate MemoWriteAllowed(phase: EvalPhase, op: WriteOp)
  {
    op.NoWrite? || phase != MemoEval
  }

  function EvalMemo(m: MemoState, op: WriteOp): MemoState
  {
    if m.phase == MemoEval && op.WriteSignal? then
      MemoState(m.phase, m.version, true, m.writeCount + 1)
    else
      MemoState(m.phase, m.version + 1, false, m.writeCount)
  }

  function EvalDiamond(root: int): DiamondState
  {
    DiamondState(root, root + 1, root * 2, (root + 1) + (root * 2))
  }

  lemma DiamondGlitchFree(m: MemoState, root: int)
    requires ValidMemoState(m) && m.phase == MemoEval
    ensures ValidMemoState(EvalMemo(m, NoWrite))
    ensures EvalMemo(m, NoWrite).version == m.version + 1
    ensures !EvalMemo(m, NoWrite).dirty
    ensures MemoWriteAllowed(MemoEval, NoWrite)
    ensures EvalDiamond(root).sink == EvalDiamond(root).left + EvalDiamond(root).right
  {
  }

  lemma ImpureMemoBreaksInvariant(m: MemoState, sigId: int)
    requires ValidMemoState(m) && m.phase == MemoEval
    ensures !ValidMemoState(EvalMemo(m, WriteSignal(sigId)))
    ensures !MemoWriteAllowed(MemoEval, WriteSignal(sigId))
    ensures EvalMemo(m, WriteSignal(sigId)).dirty
  {
  }

  lemma EffectAndEventWritesAllowed(sigId: int)
    ensures MemoWriteAllowed(EffectRun, WriteSignal(sigId))
    ensures MemoWriteAllowed(EventHandler, WriteSignal(sigId))
  {
  }

  // ---- 3. createEffect acyclic signal update ----

  datatype CycleGuard = Unguarded | Untracked | ConvergingGuard

  datatype EffectEdge = EffectEdge(
    readSig: int,
    writeSig: int,
    guard: CycleGuard
  )

  predicate DirectCycle(e: EffectEdge)
  {
    e.readSig == e.writeSig && e.guard == Unguarded
  }

  predicate TwoNodeCycle(e1: EffectEdge, e2: EffectEdge)
  {
    e1.writeSig == e2.readSig &&
    e2.writeSig == e1.readSig &&
    e1.guard == Unguarded &&
    e2.guard == Unguarded
  }

  predicate EdgeTerminates(e: EffectEdge)
  {
    e.readSig != e.writeSig || e.guard != Unguarded
  }

  datatype EffectStepState = EffectStepState(
    fuel: int,
    val: int,
    settled: bool
  )

  function RunGuardedEffect(s: EffectStepState, target: int, guard: CycleGuard): EffectStepState
  {
    match guard {
      case Untracked => EffectStepState(s.fuel, target, true)
      case ConvergingGuard =>
        if s.val == target then EffectStepState(s.fuel, s.val, true)
        else if s.fuel > 0 then EffectStepState(s.fuel - 1, target, true)
        else EffectStepState(0, s.val, false)
      case Unguarded =>
        if s.fuel > 0 then EffectStepState(s.fuel - 1, s.val + 1, false)
        else EffectStepState(0, s.val, false)
    }
  }

  lemma GuardedSelfUpdateSettles(s: EffectStepState, target: int, guard: CycleGuard)
    requires s.fuel >= 1 && guard != Unguarded
    ensures RunGuardedEffect(s, target, guard).settled
    ensures RunGuardedEffect(s, target, guard).val == target
    ensures EdgeTerminates(EffectEdge(target, target, guard))
  {
  }

  lemma UnguardedSelfCycleDiverges(s: EffectStepState, target: int)
    requires s.fuel >= 1
    ensures !RunGuardedEffect(s, target, Unguarded).settled
    ensures !EdgeTerminates(EffectEdge(target, target, Unguarded))
    ensures DirectCycle(EffectEdge(target, target, Unguarded))
  {
  }

  lemma TwoNodeCycleGuardBreaksScc(a: int, b: int)
    ensures TwoNodeCycle(EffectEdge(a, b, Unguarded), EffectEdge(b, a, Unguarded))
    ensures !TwoNodeCycle(EffectEdge(a, b, Untracked), EffectEdge(b, a, Unguarded))
    ensures !TwoNodeCycle(EffectEdge(a, b, ConvergingGuard), EffectEdge(b, a, Unguarded))
  {
  }

  // ---- 4. Reactive Owner lifetime across await ----

  datatype OwnerSlot = ActiveOwner(ownerId: int) | NullOwner
  datatype AsyncOp = PureWork | ReadSignal | RegisterCleanup

  datatype AsyncState = AsyncState(
    owner: OwnerSlot,
    awaited: bool,
    orphanedReads: int,
    orphanedCleanups: int
  )

  predicate ValidAsyncState(s: AsyncState)
  {
    s.orphanedReads == 0 && s.orphanedCleanups == 0
  }

  function CrossAwait(s: AsyncState): AsyncState
  {
    AsyncState(NullOwner, true, s.orphanedReads, s.orphanedCleanups)
  }

  function StepAsync(s: AsyncState, op: AsyncOp): AsyncState
  {
    match op {
      case PureWork => s
      case ReadSignal =>
        if s.owner.NullOwner? then AsyncState(s.owner, s.awaited, s.orphanedReads + 1, s.orphanedCleanups)
        else s
      case RegisterCleanup =>
        if s.owner.NullOwner? then AsyncState(s.owner, s.awaited, s.orphanedReads, s.orphanedCleanups + 1)
        else s
    }
  }

  lemma PreAwaitKeepsOwner(ownerId: int, op: AsyncOp)
    requires op == ReadSignal || op == RegisterCleanup
    ensures var s0 := AsyncState(ActiveOwner(ownerId), false, 0, 0);
            ValidAsyncState(StepAsync(s0, op)) && StepAsync(s0, op).owner.ActiveOwner?
  {
  }

  lemma PostAwaitDropsOwner(ownerId: int)
    ensures var s1 := CrossAwait(AsyncState(ActiveOwner(ownerId), false, 0, 0));
            s1.owner.NullOwner? &&
            s1.awaited &&
            !ValidAsyncState(StepAsync(s1, ReadSignal)) &&
            !ValidAsyncState(StepAsync(s1, RegisterCleanup)) &&
            ValidAsyncState(StepAsync(s1, PureWork))
  {
  }

  // ---- 5. onCleanup teardown pairing ----

  datatype ResourceKind = Timer | EventListener | Subscription

  datatype EffectResource = EffectResource(
    kind: ResourceKind,
    acquired: int,
    cleanupsRegistered: int,
    leaked: int
  )

  predicate ResourceClean(r: EffectResource)
  {
    r.acquired >= 0 && r.cleanupsRegistered >= 0 && r.leaked == 0 && r.cleanupsRegistered >= r.acquired
  }

  function RunEffectTeardown(kind: ResourceKind, acquires: int, hasCleanup: bool): EffectResource
    requires acquires >= 0
  {
    if hasCleanup then EffectResource(kind, acquires, acquires, 0)
    else EffectResource(kind, acquires, 0, acquires)
  }

  function DisposeEffect(r: EffectResource): EffectResource
    requires r.acquired >= 0 && r.cleanupsRegistered >= 0
  {
    if r.cleanupsRegistered >= r.acquired then EffectResource(r.kind, 0, 0, 0)
    else EffectResource(r.kind, r.acquired - r.cleanupsRegistered, 0, r.acquired - r.cleanupsRegistered)
  }

  lemma CleanupPairingPreventsLeak(kind: ResourceKind, acquires: int)
    requires acquires >= 1
    ensures ResourceClean(RunEffectTeardown(kind, acquires, true))
    ensures DisposeEffect(RunEffectTeardown(kind, acquires, true)).leaked == 0
    ensures !ResourceClean(RunEffectTeardown(kind, acquires, false))
    ensures DisposeEffect(RunEffectTeardown(kind, acquires, false)).leaked == acquires
  {
  }
}
