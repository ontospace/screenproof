// Vue 3 reactivity semantics kernel (quantifier-free for fast native and WASM verification):
// 1. reactive proxy tracking (destructuring drops proxy tracking vs toRefs/storeToRefs)
// 2. computed(...) evaluation purity (zero writes to ref/reactive state)
// 3. watch/watchEffect pre-await tracking boundary and lifecycle hook registration
// 4. onCleanup / AbortSignal cancellation (no stale async write after newer trigger)
// 5. acyclic watch/watchEffect convergence vs unguarded cyclic divergence
module VueReactivityKernel {
  // ---- 1. Reactive proxy tracking ----

  datatype BindingKind =
    | ReactiveProxy
    | ToRefsProxy
    | StoreToRefsProxy
    | RawDestructured

  function DestructureBinding(source: BindingKind, usesRefHelper: bool): BindingKind
  {
    match source {
      case ReactiveProxy => if usesRefHelper then ToRefsProxy else RawDestructured
      case ToRefsProxy => ToRefsProxy
      case StoreToRefsProxy => StoreToRefsProxy
      case RawDestructured => RawDestructured
    }
  }

  function DestructureStore(usesStoreToRefs: bool): BindingKind
  {
    if usesStoreToRefs then StoreToRefsProxy else RawDestructured
  }

  predicate TracksUpdates(b: BindingKind)
  {
    match b {
      case ReactiveProxy => true
      case ToRefsProxy => true
      case StoreToRefsProxy => true
      case RawDestructured => false
    }
  }

  function ReadObservedVersion(b: BindingKind, initialVersion: int, currentVersion: int): int
  {
    if TracksUpdates(b) then currentVersion else initialVersion
  }

  lemma DestructureReactiveLosesTracking()
    ensures !TracksUpdates(DestructureBinding(ReactiveProxy, false))
    ensures ReadObservedVersion(DestructureBinding(ReactiveProxy, false), 0, 1) == 0
  {
  }

  lemma ToRefsPreservesTracking(v0: int, v1: int)
    ensures TracksUpdates(DestructureBinding(ReactiveProxy, true))
    ensures ReadObservedVersion(DestructureBinding(ReactiveProxy, true), v0, v1) == v1
  {
  }

  lemma StoreToRefsPreservesTracking(v0: int, v1: int)
    ensures TracksUpdates(DestructureStore(true))
    ensures !TracksUpdates(DestructureStore(false))
    ensures ReadObservedVersion(DestructureStore(true), v0, v1) == v1
  {
  }

  // ---- 2. computed(...) evaluation purity ----

  datatype EvalEffect = PureRead | WriteReactive

  function CountWrites(effects: seq<EvalEffect>): int
    decreases |effects|
  {
    if |effects| == 0 then 0
    else
      var head := if effects[0].WriteReactive? then 1 else 0;
      head + CountWrites(effects[1..])
  }

  predicate IsPureComputed(writes: int)
  {
    writes == 0
  }

  function ApplyEvalStep(writes: int, eff: EvalEffect): int
  {
    match eff {
      case PureRead => writes
      case WriteReactive => writes + 1
    }
  }

  function RunComputedEval(writes: int, trace: seq<EvalEffect>): int
    decreases |trace|
  {
    if |trace| == 0 then writes
    else RunComputedEval(ApplyEvalStep(writes, trace[0]), trace[1..])
  }

  lemma PureReadPreservesPurity(writes: int)
    requires IsPureComputed(writes)
    ensures IsPureComputed(ApplyEvalStep(writes, PureRead))
  {
  }

  lemma WriteBreaksComputedPurity(writes: int)
    requires writes >= 0
    ensures !IsPureComputed(ApplyEvalStep(writes, WriteReactive))
  {
  }

  lemma ComputedEvalMatchesCount(writes: int, trace: seq<EvalEffect>)
    ensures RunComputedEval(writes, trace) == writes + CountWrites(trace)
    decreases |trace|
  {
    if |trace| > 0 {
      ComputedEvalMatchesCount(ApplyEvalStep(writes, trace[0]), trace[1..]);
    }
  }

  // ---- 3. Pre-await tracking boundary and lifecycle hooks ----

  datatype HookPhase = SyncBeforeAwait | AfterAwait

  datatype EffectCtx = EffectCtx(
    phase: HookPhase,
    trackedReads: int,
    untrackedReads: int,
    hooksRegistered: int,
    lateHooks: int
  )

  predicate IsEffectPhaseTracked(p: HookPhase)
  {
    match p {
      case SyncBeforeAwait => true
      case AfterAwait => false
    }
  }

  predicate ValidEffectCtx(ctx: EffectCtx)
  {
    ctx.trackedReads >= 0 &&
    ctx.untrackedReads == 0 &&
    ctx.hooksRegistered >= 0 &&
    ctx.lateHooks == 0
  }

  function InitEffectCtx(): EffectCtx
  {
    EffectCtx(SyncBeforeAwait, 0, 0, 0, 0)
  }

  function AwaitSuspend(ctx: EffectCtx): EffectCtx
  {
    EffectCtx(AfterAwait, ctx.trackedReads, ctx.untrackedReads, ctx.hooksRegistered, ctx.lateHooks)
  }

  function RecordDepRead(ctx: EffectCtx): EffectCtx
  {
    match ctx.phase {
      case SyncBeforeAwait =>
        EffectCtx(ctx.phase, ctx.trackedReads + 1, ctx.untrackedReads, ctx.hooksRegistered, ctx.lateHooks)
      case AfterAwait =>
        EffectCtx(ctx.phase, ctx.trackedReads, ctx.untrackedReads + 1, ctx.hooksRegistered, ctx.lateHooks)
    }
  }

  function RegisterHook(ctx: EffectCtx): EffectCtx
  {
    match ctx.phase {
      case SyncBeforeAwait =>
        EffectCtx(ctx.phase, ctx.trackedReads, ctx.untrackedReads, ctx.hooksRegistered + 1, ctx.lateHooks)
      case AfterAwait =>
        EffectCtx(ctx.phase, ctx.trackedReads, ctx.untrackedReads, ctx.hooksRegistered, ctx.lateHooks + 1)
    }
  }

  lemma PreAwaitReadTracked(ctx: EffectCtx)
    requires ValidEffectCtx(ctx) && ctx.phase == SyncBeforeAwait
    ensures ValidEffectCtx(RecordDepRead(ctx))
    ensures RecordDepRead(ctx).trackedReads == ctx.trackedReads + 1
  {
  }

  lemma PostAwaitReadUntracked(ctx: EffectCtx)
    requires ValidEffectCtx(ctx) && ctx.phase == AfterAwait
    ensures !ValidEffectCtx(RecordDepRead(ctx))
    ensures RecordDepRead(ctx).untrackedReads == 1
  {
  }

  lemma PreAwaitHookRegistered(ctx: EffectCtx)
    requires ValidEffectCtx(ctx) && ctx.phase == SyncBeforeAwait
    ensures ValidEffectCtx(RegisterHook(ctx))
    ensures RegisterHook(ctx).hooksRegistered == ctx.hooksRegistered + 1
  {
  }

  lemma PostAwaitHookOrphaned(ctx: EffectCtx)
    requires ValidEffectCtx(ctx) && ctx.phase == AfterAwait
    ensures !ValidEffectCtx(RegisterHook(ctx))
    ensures RegisterHook(ctx).lateHooks == 1
  {
  }

  // ---- 4. onCleanup / AbortSignal async cancellation ----

  datatype AsyncWatchState = AsyncWatchState(
    nextEpoch: int,
    activeEpoch: int,
    lastCommittedEpoch: int,
    canceledUpTo: int
  )

  datatype AsyncWatchEvent =
    | TriggerWithCleanup
    | CommitWrite(epoch: int)

  predicate IsEpochCanceled(canceledUpTo: int, activeEpoch: int)
  {
    canceledUpTo >= activeEpoch
  }

  function NextCanceledUpTo(withCleanup: bool, prevCanceled: int, activeEpoch: int): int
  {
    if withCleanup then activeEpoch else prevCanceled
  }

  predicate ValidAsyncWatch(s: AsyncWatchState)
  {
    s.nextEpoch >= 1 &&
    s.activeEpoch >= 0 &&
    s.activeEpoch < s.nextEpoch &&
    s.lastCommittedEpoch >= 0 &&
    s.lastCommittedEpoch <= s.activeEpoch &&
    s.canceledUpTo >= 0 &&
    s.canceledUpTo <= s.activeEpoch
  }

  function InitAsyncWatch(): AsyncWatchState
  {
    AsyncWatchState(1, 0, 0, 0)
  }

  function TriggerCleaned(s: AsyncWatchState): AsyncWatchState
  {
    AsyncWatchState(s.nextEpoch + 1, s.nextEpoch, s.lastCommittedEpoch, NextCanceledUpTo(true, s.canceledUpTo, s.activeEpoch))
  }

  function TriggerUncleaned(s: AsyncWatchState): AsyncWatchState
  {
    AsyncWatchState(s.nextEpoch + 1, s.nextEpoch, s.lastCommittedEpoch, NextCanceledUpTo(false, s.canceledUpTo, s.activeEpoch))
  }

  function CommitGuarded(s: AsyncWatchState, epoch: int): AsyncWatchState
  {
    if epoch == s.activeEpoch && epoch > s.canceledUpTo && epoch >= s.lastCommittedEpoch then
      AsyncWatchState(s.nextEpoch, s.activeEpoch, epoch, s.canceledUpTo)
    else
      s
  }

  function StepAsyncWatch(s: AsyncWatchState, ev: AsyncWatchEvent): AsyncWatchState
  {
    match ev {
      case TriggerWithCleanup => TriggerCleaned(s)
      case CommitWrite(epoch) => CommitGuarded(s, epoch)
    }
  }

  function RunAsyncWatchTrace(s: AsyncWatchState, events: seq<AsyncWatchEvent>): AsyncWatchState
    decreases |events|
  {
    if |events| == 0 then s
    else RunAsyncWatchTrace(StepAsyncWatch(s, events[0]), events[1..])
  }

  lemma CleanupBlocksStaleWrite(s: AsyncWatchState)
    requires ValidAsyncWatch(s)
    ensures var s1 := TriggerCleaned(s);
            s1.canceledUpTo == s.activeEpoch &&
            CommitGuarded(s1, s.activeEpoch) == s1
  {
  }

  lemma AsyncWatchStepPreservesValid(s: AsyncWatchState, ev: AsyncWatchEvent)
    requires ValidAsyncWatch(s)
    ensures ValidAsyncWatch(StepAsyncWatch(s, ev))
  {
  }

  lemma AsyncWatchTracePreservesValid(s: AsyncWatchState, events: seq<AsyncWatchEvent>)
    requires ValidAsyncWatch(s)
    ensures ValidAsyncWatch(RunAsyncWatchTrace(s, events))
    decreases |events|
  {
    if |events| > 0 {
      AsyncWatchStepPreservesValid(s, events[0]);
      AsyncWatchTracePreservesValid(StepAsyncWatch(s, events[0]), events[1..]);
    }
  }

  // ---- 5. Acyclic watch/watchEffect convergence ----

  predicate WatchConverges(inCycle: bool, hasConvergingGuard: bool)
  {
    !inCycle || hasConvergingGuard
  }

  function StepMonotoneCycle(value: int, limit: int, guarded: bool): int
  {
    if guarded then
      if value < limit then value + 1 else value
    else
      value + 1
  }

  lemma AcyclicWatcherConverges(hasGuard: bool)
    ensures WatchConverges(false, hasGuard)
  {
  }

  lemma GuardedCycleStopsAtFixedPoint(value: int, limit: int)
    requires value >= limit
    ensures WatchConverges(true, true)
    ensures StepMonotoneCycle(value, limit, true) == value
  {
  }

  lemma UnguardedCycleDiverges(value: int, limit: int)
    ensures !WatchConverges(true, false)
    ensures StepMonotoneCycle(value, limit, false) != value
  {
  }
}
