// Svelte 5 runes semantics kernel:
// 1. $state / $state.raw reference-equality bailout vs fresh-reference update
// 2. $derived / $derived.by purity (no $state mutations during evaluation)
// 3. $effect acyclic flush & converging guard (direct and $derived-mediated cycles)
// 4. $effect async tracking boundary (pre-await reads tracked, post-await untracked)
// 5. $effect teardown registration before await (resource acquisition requires cleanup)
module SvelteRunesKernel {
  // ---- 1. $state / $state.raw reference-equality bailout ----

  datatype RuneValue = RuneVal(refId: nat, version: nat)

  predicate ShouldBailout(prev: RuneValue, next: RuneValue)
  {
    prev.refId == next.refId
  }

  datatype StateWrite = FreshRefWrite(newRefId: nat) | InPlaceWrite(mutatedVersion: nat)

  function ApplyStateRawWrite(prev: RuneValue, w: StateWrite): RuneValue
  {
    match w {
      case FreshRefWrite(newRefId) => RuneVal(newRefId, prev.version + 1)
      case InPlaceWrite(mutatedVersion) => RuneVal(prev.refId, mutatedVersion)
    }
  }

  predicate RawWriteNotifies(prev: RuneValue, w: StateWrite)
  {
    !ShouldBailout(prev, ApplyStateRawWrite(prev, w))
  }

  lemma FreshRefTriggersUpdate(prev: RuneValue, newRefId: nat)
    requires newRefId != prev.refId
    ensures !ShouldBailout(prev, ApplyStateRawWrite(prev, FreshRefWrite(newRefId)))
    ensures RawWriteNotifies(prev, FreshRefWrite(newRefId))
  {
  }

  lemma InPlaceMutationBailsOut(prev: RuneValue, mutatedVersion: nat)
    ensures ShouldBailout(prev, ApplyStateRawWrite(prev, InPlaceWrite(mutatedVersion)))
    ensures !RawWriteNotifies(prev, InPlaceWrite(mutatedVersion))
  {
  }

  datatype RawCommit = RawCommit(prev: RuneValue, next: RuneValue, notified: bool)

  predicate ValidRawCommit(c: RawCommit)
  {
    c.notified == !ShouldBailout(c.prev, c.next)
  }

  lemma SameRefCommitNeverNotifies(c: RawCommit)
    requires ValidRawCommit(c)
    requires c.prev.refId == c.next.refId
    ensures !c.notified
  {
  }

  // ---- 2. $derived / $derived.by purity ----

  datatype DerivedEvalResult = DerivedEval(value: int, writesCount: nat)

  predicate PureDerived(r: DerivedEvalResult)
  {
    r.writesCount == 0
  }

  function EvalDerivedOp(base: int, delta: int, writes: nat): DerivedEvalResult
  {
    DerivedEval(base + delta, writes)
  }

  function CombineDerivedEvals(a: DerivedEvalResult, b: DerivedEvalResult): DerivedEvalResult
  {
    DerivedEval(a.value + b.value, a.writesCount + b.writesCount)
  }

  lemma DerivedWithoutWritesIsPure(base: int, delta: int)
    ensures PureDerived(EvalDerivedOp(base, delta, 0))
  {
  }

  lemma DerivedWithWriteViolatesPurity(base: int, delta: int, writes: nat)
    requires writes > 0
    ensures !PureDerived(EvalDerivedOp(base, delta, writes))
  {
  }

  lemma PureDerivedComposition(a: DerivedEvalResult, b: DerivedEvalResult)
    requires PureDerived(a) && PureDerived(b)
    ensures PureDerived(CombineDerivedEvals(a, b))
  {
  }

  // ---- 3. $effect acyclic flush & converging guard ----

  datatype EffectEdge = AcyclicReadWrite | DirectCycle | DerivedCycle

  predicate IsAcyclicFlush(edge: EffectEdge, hasGuard: bool)
  {
    edge == AcyclicReadWrite || hasGuard
  }

  datatype EffectState = EffectState(stateVal: int, targetVal: int, flushCount: nat, dirty: bool)

  function StepGuardedEffect(s: EffectState): EffectState
  {
    if s.dirty && s.stateVal != s.targetVal then
      EffectState(s.targetVal, s.targetVal, s.flushCount + 1, false)
    else
      EffectState(s.stateVal, s.targetVal, s.flushCount, false)
  }

  function StepUnguardedCycle(s: EffectState): EffectState
  {
    EffectState(s.stateVal + 1, s.targetVal, s.flushCount + 1, true)
  }

  function RunGuardedFlushes(s: EffectState, steps: nat): EffectState
    decreases steps
  {
    if steps == 0 then s
    else RunGuardedFlushes(StepGuardedEffect(s), steps - 1)
  }

  lemma GuardedEffectConverges(s: EffectState)
    ensures !StepGuardedEffect(s).dirty
    ensures StepGuardedEffect(StepGuardedEffect(s)).flushCount == StepGuardedEffect(s).flushCount
  {
  }

  lemma GuardedEffectFixedPoint(s: EffectState, steps: nat)
    requires !s.dirty
    ensures RunGuardedFlushes(s, steps).flushCount == s.flushCount
    ensures !RunGuardedFlushes(s, steps).dirty
    decreases steps
  {
    if steps > 0 {
      GuardedEffectFixedPoint(StepGuardedEffect(s), steps - 1);
    }
  }

  lemma GuardedEffectBoundedFlushes(s: EffectState, steps: nat)
    ensures RunGuardedFlushes(s, steps).flushCount <= s.flushCount + 1
  {
    if steps > 0 {
      var next := StepGuardedEffect(s);
      GuardedEffectFixedPoint(next, steps - 1);
    }
  }

  lemma UnguardedCycleNeverConverges(s: EffectState)
    ensures StepUnguardedCycle(s).dirty
    ensures StepUnguardedCycle(s).flushCount == s.flushCount + 1
    ensures StepUnguardedCycle(s).stateVal == s.stateVal + 1
  {
  }

  lemma CycleRequiresGuard()
    ensures !IsAcyclicFlush(DirectCycle, false)
    ensures !IsAcyclicFlush(DerivedCycle, false)
    ensures IsAcyclicFlush(DirectCycle, true)
    ensures IsAcyclicFlush(DerivedCycle, true)
    ensures IsAcyclicFlush(AcyclicReadWrite, false)
  {
  }

  // ---- 4. $effect async tracking boundary ----

  datatype TrackingPhase = SyncPreAwait | AsyncPostAwait

  function ClassifyRead(phase: TrackingPhase): bool
  {
    phase == SyncPreAwait
  }

  datatype RuneRead = RuneRead(phase: TrackingPhase, isTracked: bool)

  predicate ValidTrackingRead(r: RuneRead)
  {
    r.isTracked == ClassifyRead(r.phase)
  }

  predicate AsyncBoundarySafe(preAwaitReads: nat, postAwaitReads: nat, postAwaitCleanup: bool)
  {
    postAwaitReads == 0 && !postAwaitCleanup
  }

  lemma PreAwaitReadIsTracked()
    ensures ClassifyRead(SyncPreAwait)
    ensures ValidTrackingRead(RuneRead(SyncPreAwait, true))
  {
  }

  lemma PostAwaitReadIsUntracked()
    ensures !ClassifyRead(AsyncPostAwait)
    ensures !ValidTrackingRead(RuneRead(AsyncPostAwait, true))
  {
  }

  lemma PostAwaitReadBreaksAsyncSafety(pre: nat, post: nat)
    requires post > 0
    ensures !AsyncBoundarySafe(pre, post, false)
  {
  }

  lemma PostAwaitCleanupBreaksAsyncSafety(pre: nat)
    ensures !AsyncBoundarySafe(pre, 0, true)
  {
  }

  lemma PreAwaitOnlyIsAsyncSafe(pre: nat)
    ensures AsyncBoundarySafe(pre, 0, false)
  {
  }

  // ---- 5. $effect teardown registration before await ----

  datatype ResourceState = ResourceState(acquired: nat, cleanedUp: nat, allBeforeAwait: bool)

  function InitResources(): ResourceState
  {
    ResourceState(0, 0, true)
  }

  function AcquireResource(s: ResourceState, registersBeforeAwait: bool): ResourceState
  {
    var nextCleaned := if registersBeforeAwait then s.cleanedUp + 1 else s.cleanedUp;
    ResourceState(s.acquired + 1, nextCleaned, s.allBeforeAwait && registersBeforeAwait)
  }

  predicate NoResourceLeak(s: ResourceState)
  {
    s.acquired == s.cleanedUp && s.allBeforeAwait
  }

  predicate CleanupContractSafe(acquiresResource: bool, returnsCleanup: bool, cleanupAfterAwait: bool)
  {
    !acquiresResource || (returnsCleanup && !cleanupAfterAwait)
  }

  lemma AcquiringWithPreAwaitCleanupNoLeak(s: ResourceState)
    requires NoResourceLeak(s)
    ensures NoResourceLeak(AcquireResource(s, true))
  {
  }

  lemma AcquiringWithoutCleanupLeaks(s: ResourceState)
    ensures !NoResourceLeak(AcquireResource(s, false))
  {
  }

  lemma CleanupContractAcceptsPreAwaitTeardown()
    ensures CleanupContractSafe(true, true, false)
    ensures CleanupContractSafe(false, false, false)
  {
  }

  lemma CleanupContractRejectsMissingOrLateTeardown()
    ensures !CleanupContractSafe(true, false, false)
    ensures !CleanupContractSafe(true, true, true)
  {
  }
}
