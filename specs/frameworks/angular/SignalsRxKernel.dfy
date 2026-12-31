// Angular Signals, OnPush change detection, and RxJS subscription lifecycle contracts:
// - subscription cleanup (takeUntilDestroyed / takeUntil / DestroyRef.onDestroy / ngOnDestroy)
// - computed() purity (NG0600: no signal writes during evaluation)
// - effect() acyclic signal mutation (untracked or converging guard)
// - OnPush reference-identity bailout (in-place mutation leaves view stale)
// - flattening operator race safety (switchMap / exhaustMap vs mergeMap)
module AngularSignalsRxKernel {
  // ---- 1. RxJS subscription lifecycle cleanup ----

  datatype CleanupStrategy =
    | NoCleanup
    | TakeUntilDestroyed
    | TakeUntilDestroySubject
    | DestroyRefOnDestroy
    | NgOnDestroyUnsubscribe

  datatype SubState = SubState(
    alive: bool,
    activeSubs: int,
    leakedAfterDestroy: int,
    strategy: CleanupStrategy
  )

  predicate HasAutoCleanup(st: CleanupStrategy)
  {
    st != NoCleanup
  }

  predicate ValidSubState(s: SubState)
  {
    s.activeSubs >= 0 &&
    s.leakedAfterDestroy >= 0 &&
    (s.alive ==> s.leakedAfterDestroy == 0) &&
    (!s.alive && HasAutoCleanup(s.strategy) ==> s.activeSubs == 0 && s.leakedAfterDestroy == 0)
  }

  function InitSubState(st: CleanupStrategy): SubState
  {
    SubState(true, 0, 0, st)
  }

  function OpenSub(s: SubState): SubState
  {
    if s.alive then
      SubState(true, s.activeSubs + 1, s.leakedAfterDestroy, s.strategy)
    else if HasAutoCleanup(s.strategy) then
      s
    else
      SubState(false, s.activeSubs + 1, s.leakedAfterDestroy + 1, s.strategy)
  }

  function DestroyComponent(s: SubState): SubState
  {
    if HasAutoCleanup(s.strategy) then
      SubState(false, 0, s.leakedAfterDestroy, s.strategy)
    else
      SubState(false, s.activeSubs, s.leakedAfterDestroy + s.activeSubs, s.strategy)
  }

  datatype SubEvent = SubOpen | SubDestroy

  function StepSub(s: SubState, e: SubEvent): SubState
  {
    match e {
      case SubOpen => OpenSub(s)
      case SubDestroy => DestroyComponent(s)
    }
  }

  function RunSubTrace(s: SubState, events: seq<SubEvent>): SubState
    decreases |events|
  {
    if |events| == 0 then s
    else RunSubTrace(StepSub(s, events[0]), events[1..])
  }

  lemma StepSubPreservesValid(s: SubState, e: SubEvent)
    requires ValidSubState(s)
    ensures ValidSubState(StepSub(s, e))
  {
  }

  lemma SubTracePreservesNoLeak(s: SubState, events: seq<SubEvent>)
    requires ValidSubState(s)
    ensures ValidSubState(RunSubTrace(s, events))
    ensures HasAutoCleanup(s.strategy) ==> RunSubTrace(s, events).leakedAfterDestroy == 0
    decreases |events|
  {
    if |events| > 0 {
      StepSubPreservesValid(s, events[0]);
      SubTracePreservesNoLeak(StepSub(s, events[0]), events[1..]);
    }
  }

  lemma ManagedDestroyClearsSubs(st: CleanupStrategy, active: int)
    requires HasAutoCleanup(st) && active >= 0
    ensures DestroyComponent(SubState(true, active, 0, st)).activeSubs == 0
    ensures DestroyComponent(SubState(true, active, 0, st)).leakedAfterDestroy == 0
  {
  }

  lemma UnmanagedDestroyLeaksLiveSubs(active: int)
    requires active > 0
    ensures DestroyComponent(SubState(true, active, 0, NoCleanup)).leakedAfterDestroy == active
    ensures DestroyComponent(SubState(true, active, 0, NoCleanup)).activeSubs == active
  {
  }

  // ---- 2. computed() purity (NG0600) ----

  datatype SignalOp = SigRead(sigId: int) | SigSet(sigId: int) | SigUpdate(sigId: int)

  predicate IsPureSignalOp(op: SignalOp)
  {
    op.SigRead?
  }

  datatype ComputedState = ComputedState(
    evaluating: bool,
    wroteSignal: bool,
    readCount: int
  )

  predicate ComputedPure(s: ComputedState)
  {
    !s.wroteSignal && s.readCount >= 0
  }

  function InitComputed(): ComputedState
  {
    ComputedState(true, false, 0)
  }

  function StepComputed(s: ComputedState, op: SignalOp): ComputedState
  {
    match op {
      case SigRead(_) => ComputedState(s.evaluating, s.wroteSignal, s.readCount + 1)
      case SigSet(_) => ComputedState(s.evaluating, s.wroteSignal || s.evaluating, s.readCount)
      case SigUpdate(_) => ComputedState(s.evaluating, s.wroteSignal || s.evaluating, s.readCount)
    }
  }

  lemma PureReadPreservesComputed(s: ComputedState, sigId: int)
    requires ComputedPure(s)
    ensures ComputedPure(StepComputed(s, SigRead(sigId)))
    ensures StepComputed(s, SigRead(sigId)).readCount == s.readCount + 1
  {
  }

  lemma WriteInsideComputedViolatesNG0600(s: ComputedState, sigId: int)
    requires s.evaluating
    ensures !ComputedPure(StepComputed(s, SigSet(sigId)))
    ensures !ComputedPure(StepComputed(s, SigUpdate(sigId)))
  {
  }

  // ---- 3. effect() acyclic signal mutation ----

  datatype EffectSpec = EffectSpec(
    readSig: int,
    writeSig: int,
    untracked: bool,
    hasConvergingGuard: bool,
    remainingSteps: int
  )

  datatype EffectOutcome = EffectIdle | EffectTerminates | EffectCycles

  predicate AcyclicEffect(e: EffectSpec)
  {
    e.readSig != e.writeSig || e.untracked || e.hasConvergingGuard
  }

  function EvaluateEffect(e: EffectSpec): EffectOutcome
  {
    if e.readSig != e.writeSig then EffectIdle
    else if e.untracked then EffectIdle
    else if e.hasConvergingGuard && e.remainingSteps >= 0 then EffectTerminates
    else EffectCycles
  }

  lemma AcyclicEffectNeverCycles(e: EffectSpec)
    requires AcyclicEffect(e)
    requires e.remainingSteps >= 0
    ensures EvaluateEffect(e) != EffectCycles
  {
  }

  lemma SelfWriteTrackedCycles(sigId: int)
    ensures EvaluateEffect(EffectSpec(sigId, sigId, false, false, 0)) == EffectCycles
  {
  }

  // ---- 4. OnPush reference-identity bailout ----

  datatype ChangeDetectionMode = DefaultCD | OnPushCD

  datatype InputSlot = InputSlot(
    refId: int,
    contentVersion: int,
    renderedVersion: int
  )

  function MutateInPlace(slot: InputSlot): InputSlot
  {
    InputSlot(slot.refId, slot.contentVersion + 1, slot.renderedVersion)
  }

  function ReplaceRef(slot: InputSlot, nextRefId: int): InputSlot
  {
    InputSlot(nextRefId, slot.contentVersion + 1, slot.renderedVersion)
  }

  function RunChangeDetection(mode: ChangeDetectionMode, prevRefId: int, slot: InputSlot): InputSlot
  {
    match mode {
      case DefaultCD => InputSlot(slot.refId, slot.contentVersion, slot.contentVersion)
      case OnPushCD =>
        if slot.refId != prevRefId then
          InputSlot(slot.refId, slot.contentVersion, slot.contentVersion)
        else
          slot
    }
  }

  lemma OnPushNewRefUpdatesView(slot: InputSlot, nextRefId: int)
    requires nextRefId != slot.refId
    ensures var updated := ReplaceRef(slot, nextRefId);
            var checked := RunChangeDetection(OnPushCD, slot.refId, updated);
            checked.renderedVersion == updated.contentVersion
  {
  }

  lemma OnPushInPlaceMutationBailsOut(slot: InputSlot)
    requires slot.renderedVersion == slot.contentVersion
    ensures var mutated := MutateInPlace(slot);
            var checked := RunChangeDetection(OnPushCD, slot.refId, mutated);
            checked.renderedVersion != mutated.contentVersion
  {
  }

  // ---- 5. RxJS flattening operator state-race safety ----

  datatype FlattenOp = SwitchMap | ExhaustMap | MergeMap

  datatype RaceState = RaceState(
    op: FlattenOp,
    nextReq: int,
    activeReq: int,
    committedReq: int,
    staleOverwrites: int
  )

  predicate ValidRaceState(s: RaceState)
  {
    s.nextReq >= 0 &&
    s.activeReq >= -1 &&
    s.committedReq >= -1 &&
    s.activeReq < s.nextReq &&
    s.committedReq < s.nextReq &&
    s.staleOverwrites >= 0
  }

  function InitRaceState(op: FlattenOp): RaceState
  {
    RaceState(op, 0, -1, -1, 0)
  }

  function StartFlattenReq(s: RaceState): RaceState
  {
    match s.op {
      case SwitchMap =>
        RaceState(SwitchMap, s.nextReq + 1, s.nextReq, s.committedReq, s.staleOverwrites)
      case ExhaustMap =>
        if s.activeReq == -1 then
          RaceState(ExhaustMap, s.nextReq + 1, s.nextReq, s.committedReq, s.staleOverwrites)
        else
          s
      case MergeMap =>
        RaceState(MergeMap, s.nextReq + 1, s.nextReq, s.committedReq, s.staleOverwrites)
    }
  }

  function CompleteFlattenReq(s: RaceState, reqId: int): RaceState
  {
    match s.op {
      case SwitchMap =>
        if reqId == s.activeReq && reqId >= s.committedReq then
          RaceState(SwitchMap, s.nextReq, -1, reqId, s.staleOverwrites)
        else
          s
      case ExhaustMap =>
        if reqId == s.activeReq && reqId >= s.committedReq then
          RaceState(ExhaustMap, s.nextReq, -1, reqId, s.staleOverwrites)
        else
          s
      case MergeMap =>
        if reqId >= 0 && reqId < s.nextReq then
          var stale := if reqId < s.committedReq then s.staleOverwrites + 1 else s.staleOverwrites;
          RaceState(MergeMap, s.nextReq, s.activeReq, reqId, stale)
        else
          s
    }
  }

  lemma SwitchMapPreventsStaleOverwrite(s: RaceState, reqId: int)
    requires ValidRaceState(s) && s.op == SwitchMap
    requires reqId < s.committedReq || reqId != s.activeReq
    ensures CompleteFlattenReq(s, reqId) == s
    ensures CompleteFlattenReq(s, reqId).staleOverwrites == s.staleOverwrites
  {
  }

  lemma ExhaustMapPreventsStaleOverwrite(s: RaceState, reqId: int)
    requires ValidRaceState(s) && s.op == ExhaustMap
    requires reqId < s.committedReq || reqId != s.activeReq
    ensures CompleteFlattenReq(s, reqId) == s
    ensures CompleteFlattenReq(s, reqId).staleOverwrites == s.staleOverwrites
  {
  }

  lemma MergeMapPermitsStaleOverwrite()
    ensures var s1 := StartFlattenReq(InitRaceState(MergeMap));
            var s2 := StartFlattenReq(s1);
            var s3 := CompleteFlattenReq(s2, 1);
            var s4 := CompleteFlattenReq(s3, 0);
            s4.committedReq == 0 && s4.staleOverwrites == 1
  {
  }
}
