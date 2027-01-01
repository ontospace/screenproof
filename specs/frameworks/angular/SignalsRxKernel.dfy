// Angular Signals, OnPush recursive component tree, DestroyRef lifecycle,
// NG0600 computed write-guard, effect convergence, and multi-flight RxJS flattening formal kernel.
// Unbounded inductive proofs over arbitrary component trees, subscription traces,
// signal store traces, dependency graphs, and out-of-order async completion traces.

module AngularSignalsRxKernel {
  // ---- 1. Recursive Component Tree: OnPush vs Default & markForCheck() ancestor chain ----

  datatype ChangeDetectionMode = DefaultCD | OnPushCD

  datatype Comp = Comp(
    id: nat,
    strategy: ChangeDetectionMode,
    dirty: bool,
    inputRef: int,
    contentVer: nat,
    renderedVer: nat,
    children: seq<Comp>
  )

  // Single-slot helpers retained for lightweight projection rules.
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

  // Recursive component tree operations & invariants.
  predicate ContainsId(c: Comp, targetId: nat)
    decreases c, 1
  {
    c.id == targetId || ChildrenContainId(c.children, targetId)
  }

  predicate ChildrenContainId(cs: seq<Comp>, targetId: nat)
    decreases cs, 0
  {
    if |cs| == 0 then false
    else ContainsId(cs[0], targetId) || ChildrenContainId(cs[1..], targetId)
  }

  predicate NodeSyncedAt(c: Comp, targetId: nat)
    decreases c, 1
  {
    (c.id == targetId ==> c.renderedVer == c.contentVer) &&
    ChildrenNodeSyncedAt(c.children, targetId)
  }

  predicate ChildrenNodeSyncedAt(cs: seq<Comp>, targetId: nat)
    decreases cs, 0
  {
    if |cs| == 0 then true
    else NodeSyncedAt(cs[0], targetId) && ChildrenNodeSyncedAt(cs[1..], targetId)
  }

  predicate TreeAllSynced(c: Comp)
    decreases c, 1
  {
    c.renderedVer == c.contentVer && ChildrenAllSynced(c.children)
  }

  predicate ChildrenAllSynced(cs: seq<Comp>)
    decreases cs, 0
  {
    if |cs| == 0 then true
    else TreeAllSynced(cs[0]) && ChildrenAllSynced(cs[1..])
  }

  predicate AllDefault(c: Comp)
    decreases c, 1
  {
    c.strategy == DefaultCD && ChildrenAllDefault(c.children)
  }

  predicate ChildrenAllDefault(cs: seq<Comp>)
    decreases cs, 0
  {
    if |cs| == 0 then true
    else AllDefault(cs[0]) && ChildrenAllDefault(cs[1..])
  }

  predicate AncestorChainDirty(c: Comp, targetId: nat)
    decreases c, 1
  {
    (!ContainsId(c, targetId) || c.dirty) &&
    ChildrenAncestorChainDirty(c.children, targetId)
  }

  predicate ChildrenAncestorChainDirty(cs: seq<Comp>, targetId: nat)
    decreases cs, 0
  {
    if |cs| == 0 then true
    else AncestorChainDirty(cs[0], targetId) && ChildrenAncestorChainDirty(cs[1..], targetId)
  }

  function MarkForCheck(c: Comp, targetId: nat): Comp
    decreases c, 1
  {
    var newChildren := MarkChildrenForCheck(c.children, targetId);
    Comp(c.id, c.strategy, c.dirty || ContainsId(c, targetId), c.inputRef, c.contentVer, c.renderedVer, newChildren)
  }

  function MarkChildrenForCheck(cs: seq<Comp>, targetId: nat): seq<Comp>
    decreases cs, 0
  {
    if |cs| == 0 then []
    else [MarkForCheck(cs[0], targetId)] + MarkChildrenForCheck(cs[1..], targetId)
  }

  function MutateTreeInPlace(c: Comp, targetId: nat): Comp
    decreases c, 1
  {
    var ver := if c.id == targetId then c.contentVer + 1 else c.contentVer;
    Comp(c.id, c.strategy, c.dirty, c.inputRef, ver, c.renderedVer, MutateChildrenInPlace(c.children, targetId))
  }

  function MutateChildrenInPlace(cs: seq<Comp>, targetId: nat): seq<Comp>
    decreases cs, 0
  {
    if |cs| == 0 then []
    else [MutateTreeInPlace(cs[0], targetId)] + MutateChildrenInPlace(cs[1..], targetId)
  }

  function RunTreeCD(c: Comp, prevRefs: map<nat, int>): Comp
    decreases c, 1
  {
    var refChanged := c.id !in prevRefs || c.inputRef != prevRefs[c.id];
    var shouldCheck := c.strategy == DefaultCD || c.dirty || refChanged;
    if shouldCheck then
      Comp(c.id, c.strategy, false, c.inputRef, c.contentVer, c.contentVer, RunChildrenCD(c.children, prevRefs))
    else
      c
  }

  function RunChildrenCD(cs: seq<Comp>, prevRefs: map<nat, int>): seq<Comp>
    decreases cs, 0
  {
    if |cs| == 0 then []
    else [RunTreeCD(cs[0], prevRefs)] + RunChildrenCD(cs[1..], prevRefs)
  }

  lemma MarkForCheckPreservesContains(c: Comp, targetId: nat, q: nat)
    ensures ContainsId(MarkForCheck(c, targetId), q) <==> ContainsId(c, q)
    decreases c, 1
  {
    MarkChildrenPreservesContains(c.children, targetId, q);
  }

  lemma MarkChildrenPreservesContains(cs: seq<Comp>, targetId: nat, q: nat)
    ensures ChildrenContainId(MarkChildrenForCheck(cs, targetId), q) <==> ChildrenContainId(cs, q)
    decreases cs, 0
  {
    if |cs| > 0 {
      MarkForCheckPreservesContains(cs[0], targetId, q);
      MarkChildrenPreservesContains(cs[1..], targetId, q);
    }
  }

  lemma MarkForCheckMarksAncestorChain(c: Comp, targetId: nat)
    ensures AncestorChainDirty(MarkForCheck(c, targetId), targetId)
    ensures ContainsId(c, targetId) ==> MarkForCheck(c, targetId).dirty
    decreases c, 1
  {
    MarkForCheckPreservesContains(c, targetId, targetId);
    MarkChildrenMarksAncestorChain(c.children, targetId);
  }

  lemma MarkChildrenMarksAncestorChain(cs: seq<Comp>, targetId: nat)
    ensures ChildrenAncestorChainDirty(MarkChildrenForCheck(cs, targetId), targetId)
    decreases cs, 0
  {
    if |cs| > 0 {
      MarkForCheckMarksAncestorChain(cs[0], targetId);
      MarkChildrenMarksAncestorChain(cs[1..], targetId);
    }
  }

  lemma DefaultCDAlwaysSyncsSubtree(c: Comp, prevRefs: map<nat, int>)
    requires AllDefault(c)
    ensures TreeAllSynced(RunTreeCD(c, prevRefs))
    decreases c, 1
  {
    DefaultChildrenCDAlwaysSyncs(c.children, prevRefs);
  }

  lemma DefaultChildrenCDAlwaysSyncs(cs: seq<Comp>, prevRefs: map<nat, int>)
    requires ChildrenAllDefault(cs)
    ensures ChildrenAllSynced(RunChildrenCD(cs, prevRefs))
    decreases cs, 0
  {
    if |cs| > 0 {
      DefaultCDAlwaysSyncsSubtree(cs[0], prevRefs);
      DefaultChildrenCDAlwaysSyncs(cs[1..], prevRefs);
    }
  }

  lemma OnPushSkipsCleanSubtreeLeavesMutationStale(c: Comp, prevRefs: map<nat, int>, targetId: nat)
    requires c.strategy == OnPushCD
    requires !c.dirty
    requires c.id in prevRefs && c.inputRef == prevRefs[c.id]
    requires TreeAllSynced(c)
    requires ContainsId(c, targetId)
    ensures var mutated := MutateTreeInPlace(c, targetId);
      var after := RunTreeCD(mutated, prevRefs);
      after == mutated &&
      !NodeSyncedAt(after, targetId)
    decreases c, 1
  {
    MutateTreeInPlaceLeavesTargetStale(c, targetId);
  }

  lemma MutateTreeInPlaceLeavesTargetStale(c: Comp, targetId: nat)
    requires TreeAllSynced(c)
    requires ContainsId(c, targetId)
    ensures !NodeSyncedAt(MutateTreeInPlace(c, targetId), targetId)
    decreases c, 1
  {
    if c.id == targetId {
    } else {
      MutateChildrenInPlaceLeavesTargetStale(c.children, targetId);
    }
  }

  lemma MutateChildrenInPlaceLeavesTargetStale(cs: seq<Comp>, targetId: nat)
    requires ChildrenAllSynced(cs)
    requires ChildrenContainId(cs, targetId)
    ensures !ChildrenNodeSyncedAt(MutateChildrenInPlace(cs, targetId), targetId)
    decreases cs, 0
  {
    if ContainsId(cs[0], targetId) {
      MutateTreeInPlaceLeavesTargetStale(cs[0], targetId);
    } else {
      MutateChildrenInPlaceLeavesTargetStale(cs[1..], targetId);
    }
  }

  lemma RunTreeCDPreservesContains(c: Comp, prevRefs: map<nat, int>, targetId: nat)
    ensures ContainsId(RunTreeCD(c, prevRefs), targetId) <==> ContainsId(c, targetId)
    decreases c, 1
  {
    RunChildrenCDPreservesContains(c.children, prevRefs, targetId);
  }

  lemma RunChildrenCDPreservesContains(cs: seq<Comp>, prevRefs: map<nat, int>, targetId: nat)
    ensures ChildrenContainId(RunChildrenCD(cs, prevRefs), targetId) <==> ChildrenContainId(cs, targetId)
    decreases cs, 0
  {
    if |cs| > 0 {
      RunTreeCDPreservesContains(cs[0], prevRefs, targetId);
      RunChildrenCDPreservesContains(cs[1..], prevRefs, targetId);
    }
  }

  lemma AncestorDirtyCDSyncsTarget(c: Comp, prevRefs: map<nat, int>, targetId: nat)
    requires AncestorChainDirty(c, targetId)
    ensures NodeSyncedAt(RunTreeCD(c, prevRefs), targetId)
    decreases c, 1
  {
    if ContainsId(c, targetId) {
      assert c.dirty;
      ChildrenAncestorDirtyCDSyncsTarget(c.children, prevRefs, targetId);
    } else {
      RunTreeCDPreservesContains(c, prevRefs, targetId);
      NodeNotContainedIsVacuouslySynced(RunTreeCD(c, prevRefs), targetId);
    }
  }

  lemma ChildrenAncestorDirtyCDSyncsTarget(cs: seq<Comp>, prevRefs: map<nat, int>, targetId: nat)
    requires ChildrenAncestorChainDirty(cs, targetId)
    ensures ChildrenNodeSyncedAt(RunChildrenCD(cs, prevRefs), targetId)
    decreases cs, 0
  {
    if |cs| > 0 {
      AncestorDirtyCDSyncsTarget(cs[0], prevRefs, targetId);
      ChildrenAncestorDirtyCDSyncsTarget(cs[1..], prevRefs, targetId);
    }
  }

  lemma NodeNotContainedIsVacuouslySynced(c: Comp, targetId: nat)
    requires !ContainsId(c, targetId)
    ensures NodeSyncedAt(c, targetId)
    decreases c, 1
  {
    ChildrenNotContainedAreSynced(c.children, targetId);
  }

  lemma ChildrenNotContainedAreSynced(cs: seq<Comp>, targetId: nat)
    requires !ChildrenContainId(cs, targetId)
    ensures ChildrenNodeSyncedAt(cs, targetId)
    decreases cs, 0
  {
    if |cs| > 0 {
      NodeNotContainedIsVacuouslySynced(cs[0], targetId);
      ChildrenNotContainedAreSynced(cs[1..], targetId);
    }
  }

  lemma MarkForCheckPlusCDSyncsTarget(c: Comp, prevRefs: map<nat, int>, targetId: nat)
    ensures NodeSyncedAt(RunTreeCD(MarkForCheck(c, targetId), prevRefs), targetId)
  {
    MarkForCheckMarksAncestorChain(c, targetId);
    AncestorDirtyCDSyncsTarget(MarkForCheck(c, targetId), prevRefs, targetId);
  }

  // ---- 2. DestroyRef & set<SubId> subscription lifecycle ----

  type SubId = nat

  datatype SubLifecycleState = SubLifecycleState(
    alive: bool,
    activeSubs: set<SubId>,
    managedSubs: set<SubId>,
    leakedSubs: set<SubId>
  )

  datatype SubAction =
    | SubscribeManaged(id: SubId)
    | SubscribeUnmanaged(id: SubId)
    | ManualUnsub(id: SubId)
    | Destroy

  predicate ValidSubLifecycle(s: SubLifecycleState)
  {
    s.managedSubs <= s.activeSubs &&
    s.leakedSubs <= s.activeSubs &&
    (s.alive ==> s.leakedSubs == {}) &&
    (!s.alive ==> s.managedSubs == {} && s.leakedSubs == s.activeSubs)
  }

  function InitSubLifecycle(): SubLifecycleState
  {
    SubLifecycleState(true, {}, {}, {})
  }

  function StepSubLifecycle(s: SubLifecycleState, act: SubAction): SubLifecycleState
  {
    match act {
      case SubscribeManaged(id) =>
        if s.alive then
          SubLifecycleState(true, s.activeSubs + {id}, s.managedSubs + {id}, s.leakedSubs)
        else
          // DestroyRef immediately tears down post-destroy managed subscriptions.
          s
      case SubscribeUnmanaged(id) =>
        if s.alive then
          SubLifecycleState(true, s.activeSubs + {id}, s.managedSubs, s.leakedSubs)
        else
          SubLifecycleState(false, s.activeSubs + {id}, {}, s.leakedSubs + {id})
      case ManualUnsub(id) =>
        if s.alive then
          SubLifecycleState(true, s.activeSubs - {id}, s.managedSubs - {id}, s.leakedSubs)
        else
          SubLifecycleState(false, s.activeSubs - {id}, {}, s.leakedSubs - {id})
      case Destroy =>
        if s.alive then
          var unmanaged := s.activeSubs - s.managedSubs;
          SubLifecycleState(false, unmanaged, {}, unmanaged)
        else
          s
    }
  }

  function RunSubLifecycleTrace(s: SubLifecycleState, trace: seq<SubAction>): SubLifecycleState
    decreases |trace|
  {
    if |trace| == 0 then s
    else RunSubLifecycleTrace(StepSubLifecycle(s, trace[0]), trace[1..])
  }

  predicate AllManagedTrace(trace: seq<SubAction>)
  {
    forall i :: 0 <= i < |trace| ==> !trace[i].SubscribeUnmanaged?
  }

  lemma StepSubLifecyclePreservesValid(s: SubLifecycleState, act: SubAction)
    requires ValidSubLifecycle(s)
    ensures ValidSubLifecycle(StepSubLifecycle(s, act))
  {
  }

  lemma ManagedTraceZeroLeaks(s: SubLifecycleState, trace: seq<SubAction>)
    requires ValidSubLifecycle(s)
    requires s.activeSubs == s.managedSubs
    requires AllManagedTrace(trace)
    ensures var end := RunSubLifecycleTrace(s, trace);
      ValidSubLifecycle(end) &&
      end.activeSubs == end.managedSubs &&
      end.leakedSubs == {} &&
      (!end.alive ==> end.activeSubs == {})
    decreases |trace|
  {
    if |trace| > 0 {
      var s1 := StepSubLifecycle(s, trace[0]);
      StepSubLifecyclePreservesValid(s, trace[0]);
      ManagedTraceZeroLeaks(s1, trace[1..]);
    }
  }

  lemma DestroyClearsAllManagedSubs(s: SubLifecycleState)
    requires ValidSubLifecycle(s)
    ensures var end := StepSubLifecycle(s, Destroy);
      ValidSubLifecycle(end) &&
      end.managedSubs == {} &&
      end.activeSubs * s.managedSubs == {} &&
      (s.alive ==> end.leakedSubs == s.activeSubs - s.managedSubs)
  {
  }

  lemma UnmanagedSubLeaksAfterDestroy(id: SubId)
    ensures var end := RunSubLifecycleTrace(InitSubLifecycle(), [SubscribeUnmanaged(id), Destroy]);
      id in end.activeSubs && id in end.leakedSubs
  {
    var s0 := InitSubLifecycle();
    var s1 := StepSubLifecycle(s0, SubscribeUnmanaged(id));
    assert s1 == SubLifecycleState(true, {id}, {}, {});
    var s2 := StepSubLifecycle(s1, Destroy);
    assert s2 == SubLifecycleState(false, {id}, {}, {id});
    assert [SubscribeUnmanaged(id), Destroy][1..] == [Destroy];
    assert [Destroy][1..] == [];
    assert RunSubLifecycleTrace(s1, [Destroy]) == s2;
    assert RunSubLifecycleTrace(s0, [SubscribeUnmanaged(id), Destroy]) == s2;
  }

  lemma ManualUnsubPreventsUnmanagedLeak(id: SubId)
    ensures var end := RunSubLifecycleTrace(InitSubLifecycle(), [SubscribeUnmanaged(id), ManualUnsub(id), Destroy]);
      end.activeSubs == {} && end.leakedSubs == {}
  {
    var s0 := InitSubLifecycle();
    var s1 := StepSubLifecycle(s0, SubscribeUnmanaged(id));
    assert s1 == SubLifecycleState(true, {id}, {}, {});
    var s2 := StepSubLifecycle(s1, ManualUnsub(id));
    assert s2 == SubLifecycleState(true, {}, {}, {});
    var s3 := StepSubLifecycle(s2, Destroy);
    var emptySubs: set<SubId> := {};
    assert {} - {} == emptySubs;
    assert s3 == SubLifecycleState(false, {}, {}, {});
    assert [SubscribeUnmanaged(id), ManualUnsub(id), Destroy][1..] == [ManualUnsub(id), Destroy];
    assert [ManualUnsub(id), Destroy][1..] == [Destroy];
    assert [Destroy][1..] == [];
    assert RunSubLifecycleTrace(s2, [Destroy]) == s3;
    assert RunSubLifecycleTrace(s1, [ManualUnsub(id), Destroy]) == s3;
    assert RunSubLifecycleTrace(s0, [SubscribeUnmanaged(id), ManualUnsub(id), Destroy]) == s3;
  }

  // ---- 3. Signal Store + computed() NG0600 write-guard + effect DAG / untracked() ----

  datatype SigPhase = IdlePhase | ComputedPhase | EffectPhase

  datatype SignalStore = SignalStore(
    values: map<nat, int>,
    phase: SigPhase,
    ng0600Errors: nat
  )

  datatype StoreOp = ReadSig(id: nat) | WriteSig(id: nat, val: int)

  function StepStore(s: SignalStore, op: StoreOp): SignalStore
  {
    match op {
      case ReadSig(_) => s
      case WriteSig(id, val) =>
        if s.phase == ComputedPhase then
          SignalStore(s.values, s.phase, s.ng0600Errors + 1)
        else
          SignalStore(s.values[id := val], s.phase, s.ng0600Errors)
    }
  }

  function RunStoreTrace(s: SignalStore, ops: seq<StoreOp>): SignalStore
    decreases |ops|
  {
    if |ops| == 0 then s
    else RunStoreTrace(StepStore(s, ops[0]), ops[1..])
  }

  predicate PureStoreOps(ops: seq<StoreOp>)
  {
    forall i :: 0 <= i < |ops| ==> ops[i].ReadSig?
  }

  lemma PureComputedLeavesStoreUnchanged(s: SignalStore, ops: seq<StoreOp>)
    requires s.phase == ComputedPhase
    requires PureStoreOps(ops)
    ensures RunStoreTrace(s, ops) == s
    decreases |ops|
  {
    if |ops| > 0 {
      PureComputedLeavesStoreUnchanged(StepStore(s, ops[0]), ops[1..]);
    }
  }

  lemma WriteInComputedTriggersNG0600AndProtectsStore(s: SignalStore, ops: seq<StoreOp>)
    requires s.phase == ComputedPhase
    ensures var end := RunStoreTrace(s, ops);
      end.values == s.values &&
      end.ng0600Errors >= s.ng0600Errors
    decreases |ops|
  {
    if |ops| > 0 {
      WriteInComputedTriggersNG0600AndProtectsStore(StepStore(s, ops[0]), ops[1..]);
    }
  }

  lemma SingleWriteInComputedFailsNG0600(s: SignalStore, id: nat, val: int)
    requires s.phase == ComputedPhase
    ensures StepStore(s, WriteSig(id, val)).ng0600Errors == s.ng0600Errors + 1
    ensures StepStore(s, WriteSig(id, val)).values == s.values
  {
  }

  // Effect dependency graph & monotone-guarded convergence.
  datatype EffectEdge = EffectEdge(from: nat, to: nat, tracked: bool)

  function UntrackEffectEdge(edges: set<EffectEdge>, u: nat, v: nat): set<EffectEdge>
  {
    edges - {EffectEdge(u, v, true)} + {EffectEdge(u, v, false)}
  }

  predicate ActiveEffectCycle(edges: set<EffectEdge>, path: seq<nat>)
  {
    |path| >= 2 &&
    path[0] == path[|path| - 1] &&
    (forall i :: 0 <= i < |path| - 1 ==> EffectEdge(path[i], path[i + 1], true) in edges)
  }

  lemma UntrackedBreaksSelfEffectCycle(edges: set<EffectEdge>, a: nat)
    ensures !ActiveEffectCycle(UntrackEffectEdge(edges, a, a), [a, a])
  {
  }

  lemma UntrackedBreaksTwoNodeEffectCycle(edges: set<EffectEdge>, a: nat, b: nat)
    ensures !ActiveEffectCycle(UntrackEffectEdge(edges, a, b), [a, b, a])
    ensures !ActiveEffectCycle(UntrackEffectEdge(edges, b, a), [b, a, b])
  {
    var p1 := [a, b, a];
    assert p1[0] == a && p1[1] == b;
    assert EffectEdge(a, b, true) !in UntrackEffectEdge(edges, a, b);
    var p2 := [b, a, b];
    assert p2[0] == b && p2[1] == a;
    assert EffectEdge(b, a, true) !in UntrackEffectEdge(edges, b, a);
  }

  function StepMonotoneEffect(cur: int, target: int): int
  {
    if cur == target then cur
    else if cur < target then cur + 1
    else cur - 1
  }

  function IterMonotoneEffect(cur: int, target: int, steps: nat): int
    decreases steps
  {
    if steps == 0 then cur
    else IterMonotoneEffect(StepMonotoneEffect(cur, target), target, steps - 1)
  }

  lemma MonotoneGuardedEffectConverges(cur: int, target: int)
    ensures var d := if cur <= target then target - cur else cur - target;
      IterMonotoneEffect(cur, target, d) == target &&
      StepMonotoneEffect(IterMonotoneEffect(cur, target, d), target) == target
    decreases if cur <= target then target - cur else cur - target
  {
    if cur != target {
      MonotoneGuardedEffectConverges(StepMonotoneEffect(cur, target), target);
    }
  }

  // ---- 4. Multi-flight RxJS flattening (SwitchMap | ConcatMap | ExhaustMap | MergeMap) ----

  datatype FlattenOp = SwitchMap | ConcatMap | ExhaustMap | MergeMap

  datatype FlattenState = FlattenState(
    op: FlattenOp,
    nextReq: nat,
    inFlight: set<nat>,
    queue: seq<nat>,
    committed: seq<nat>
  )

  datatype FlattenEvent = Emit | Complete(reqId: nat)

  predicate StrictlyIncreasing(xs: seq<nat>)
  {
    forall i, j :: 0 <= i < j < |xs| ==> xs[i] < xs[j]
  }

  predicate ValidFlatten(s: FlattenState)
  {
    (forall r :: r in s.inFlight ==> r < s.nextReq) &&
    (forall i :: 0 <= i < |s.queue| ==> s.queue[i] < s.nextReq) &&
    (forall i :: 0 <= i < |s.committed| ==> s.committed[i] < s.nextReq) &&
    (s.op != MergeMap ==>
      StrictlyIncreasing(s.committed) &&
      |s.inFlight| <= 1 &&
      (forall r, i :: r in s.inFlight && 0 <= i < |s.committed| ==> s.committed[i] < r)) &&
    ((s.op == SwitchMap || s.op == ExhaustMap) ==> s.queue == []) &&
    (s.op == ConcatMap ==>
      (s.inFlight == {} ==> s.queue == []) &&
      StrictlyIncreasing(s.queue) &&
      (forall r, i :: r in s.inFlight && 0 <= i < |s.queue| ==> r < s.queue[i]) &&
      (forall i, j :: 0 <= i < |s.committed| && 0 <= j < |s.queue| ==> s.committed[i] < s.queue[j]))
  }

  function InitFlatten(op: FlattenOp): FlattenState
  {
    FlattenState(op, 0, {}, [], [])
  }

  function StepFlatten(s: FlattenState, ev: FlattenEvent): FlattenState
  {
    match ev {
      case Emit =>
        match s.op {
          case SwitchMap =>
            FlattenState(SwitchMap, s.nextReq + 1, {s.nextReq}, [], s.committed)
          case ExhaustMap =>
            if s.inFlight == {} then
              FlattenState(ExhaustMap, s.nextReq + 1, {s.nextReq}, [], s.committed)
            else
              s
          case ConcatMap =>
            if s.inFlight == {} then
              FlattenState(ConcatMap, s.nextReq + 1, {s.nextReq}, [], s.committed)
            else
              FlattenState(ConcatMap, s.nextReq + 1, s.inFlight, s.queue + [s.nextReq], s.committed)
          case MergeMap =>
            FlattenState(MergeMap, s.nextReq + 1, s.inFlight + {s.nextReq}, [], s.committed)
        }
      case Complete(reqId) =>
        if reqId !in s.inFlight then s
        else
          match s.op {
            case SwitchMap =>
              FlattenState(SwitchMap, s.nextReq, {}, [], s.committed + [reqId])
            case ExhaustMap =>
              FlattenState(ExhaustMap, s.nextReq, {}, [], s.committed + [reqId])
            case ConcatMap =>
              var nextCommitted := s.committed + [reqId];
              if |s.queue| > 0 then
                FlattenState(ConcatMap, s.nextReq, {s.queue[0]}, s.queue[1..], nextCommitted)
              else
                FlattenState(ConcatMap, s.nextReq, {}, [], nextCommitted)
            case MergeMap =>
              FlattenState(MergeMap, s.nextReq, s.inFlight - {reqId}, [], s.committed + [reqId])
          }
    }
  }

  function RunFlattenTrace(s: FlattenState, trace: seq<FlattenEvent>): FlattenState
    decreases |trace|
  {
    if |trace| == 0 then s
    else RunFlattenTrace(StepFlatten(s, trace[0]), trace[1..])
  }

  lemma StepFlattenPreservesValid(s: FlattenState, ev: FlattenEvent)
    requires ValidFlatten(s)
    ensures ValidFlatten(StepFlatten(s, ev))
  {
    match ev {
      case Emit =>
      case Complete(reqId) =>
        if reqId in s.inFlight && s.op != MergeMap {
          var nextC := s.committed + [reqId];
          assert StrictlyIncreasing(nextC) by {
            forall i, j | 0 <= i < j < |nextC|
              ensures nextC[i] < nextC[j]
            {
              if j == |s.committed| {
                assert nextC[j] == reqId;
                assert nextC[i] == s.committed[i];
              }
            }
          }
          if s.op == ConcatMap && |s.queue| > 0 {
            assert |s.inFlight| <= 1;
            var only :| only in s.inFlight;
            if reqId != only {
              assert {reqId, only} <= s.inFlight;
              assert |{reqId, only}| == 2;
              SetCardMonotonic({reqId, only}, s.inFlight);
            }
            assert reqId == only;
            forall i | 0 <= i < |s.queue[1..]|
              ensures s.queue[0] < s.queue[1..][i]
            {
              assert s.queue[1..][i] == s.queue[i + 1];
            }
          }
        }
    }
  }

  lemma SetCardMonotonic<T>(a: set<T>, b: set<T>)
    requires a <= b
    ensures |a| <= |b|
    decreases |a|
  {
    if a != {} {
      var x :| x in a;
      SetCardMonotonic(a - {x}, b - {x});
    }
  }

  lemma OrderedFlattenTraceStrictlyMonotonic(op: FlattenOp, trace: seq<FlattenEvent>)
    requires op != MergeMap
    ensures var end := RunFlattenTrace(InitFlatten(op), trace);
      ValidFlatten(end) && StrictlyIncreasing(end.committed)
  {
    OrderedFlattenTraceFromValid(InitFlatten(op), trace);
  }

  lemma OrderedFlattenTraceFromValid(s: FlattenState, trace: seq<FlattenEvent>)
    requires ValidFlatten(s)
    requires s.op != MergeMap
    ensures var end := RunFlattenTrace(s, trace);
      ValidFlatten(end) && StrictlyIncreasing(end.committed)
    decreases |trace|
  {
    if |trace| > 0 {
      StepFlattenPreservesValid(s, trace[0]);
      OrderedFlattenTraceFromValid(StepFlatten(s, trace[0]), trace[1..]);
    }
  }

  lemma MergeMapOutOfOrderOverwriteWitness()
    ensures var trace := [Emit, Emit, Complete(1), Complete(0)];
      var end := RunFlattenTrace(InitFlatten(MergeMap), trace);
      end.committed == [1, 0] && !StrictlyIncreasing(end.committed)
  {
    var s0 := InitFlatten(MergeMap);
    var s1 := StepFlatten(s0, Emit);
    assert s1.inFlight == {0};
    var s2 := StepFlatten(s1, Emit);
    assert s2.inFlight == {0, 1};
    var s3 := StepFlatten(s2, Complete(1));
    assert s3.committed == [1] && s3.inFlight == {0};
    var s4 := StepFlatten(s3, Complete(0));
    assert s4.committed == [1, 0];
    assert s4.committed[0] > s4.committed[1];
  }
}
