// Svelte 5 runes semantics kernel:
// 1. Real $state deep proxy vs $state.raw shallow heap store (heap / bindings / refId allocation)
// 2. Real push-pull signal graph (Clean | MaybeDirty | Dirty), lazy $derived purity & glitch-free consistency
// 3. Real nested $effect ownership tree cascading cleanup, cycle convergence, and pre-await tracking stack
module SvelteRunesKernel {
  datatype Option<T> = None | Some(val: T)

  // ---- 1. Real $state Deep Proxy vs $state.raw Shallow Heap Store ----

  datatype HeapStore = HeapStore(
    heap: map<nat, map<nat, int>>,
    bindings: map<nat, nat>,
    nextRef: nat,
    notified: set<nat>
  )

  predicate ValidHeapStore(s: HeapStore)
  {
    (forall sig :: sig in s.bindings.Keys ==> s.bindings[sig] in s.heap.Keys) &&
    (forall r :: r in s.heap.Keys ==> r < s.nextRef)
  }

  function WriteRawInPlace(s: HeapStore, sig: nat, field: nat, val: int): HeapStore
    requires sig in s.bindings.Keys && s.bindings[sig] in s.heap.Keys
  {
    var r := s.bindings[sig];
    HeapStore(s.heap[r := s.heap[r][field := val]], s.bindings, s.nextRef, {})
  }

  function WriteRawFreshAlloc(s: HeapStore, sig: nat, obj: map<nat, int>): HeapStore
  {
    var newRef := s.nextRef;
    HeapStore(s.heap[newRef := obj], s.bindings[sig := newRef], newRef + 1, {sig})
  }

  function WriteDeepProxy(s: HeapStore, sig: nat, field: nat, val: int): HeapStore
    requires sig in s.bindings.Keys && s.bindings[sig] in s.heap.Keys
  {
    var r := s.bindings[sig];
    HeapStore(s.heap[r := s.heap[r][field := val]], s.bindings, s.nextRef, {sig})
  }

  lemma RawInPlaceMutationChangesHeapAndBailsOut(s: HeapStore, sig: nat, field: nat, val: int)
    requires ValidHeapStore(s)
    requires sig in s.bindings.Keys
    ensures var s1 := WriteRawInPlace(s, sig, field, val);
            ValidHeapStore(s1) &&
            s1.bindings[sig] == s.bindings[sig] &&
            field in s1.heap[s1.bindings[sig]] &&
            s1.heap[s1.bindings[sig]][field] == val &&
            !(sig in s1.notified) &&
            s1.notified == {}
  {
  }

  lemma RawFreshAllocUpdatesRefAndNotifies(s: HeapStore, sig: nat, obj: map<nat, int>)
    requires ValidHeapStore(s)
    requires sig in s.bindings.Keys
    ensures var s1 := WriteRawFreshAlloc(s, sig, obj);
            ValidHeapStore(s1) &&
            s1.bindings[sig] != s.bindings[sig] &&
            s1.heap[s1.bindings[sig]] == obj &&
            sig in s1.notified
  {
  }

  lemma DeepProxyMutationNotifiesSubscribers(s: HeapStore, sig: nat, field: nat, val: int)
    requires ValidHeapStore(s)
    requires sig in s.bindings.Keys
    ensures var s1 := WriteDeepProxy(s, sig, field, val);
            ValidHeapStore(s1) &&
            s1.bindings[sig] == s.bindings[sig] &&
            s1.heap[s1.bindings[sig]][field] == val &&
            sig in s1.notified
  {
  }

  lemma RawInPlacePreservesOtherBindings(s: HeapStore, sig: nat, other: nat, field: nat, val: int)
    requires ValidHeapStore(s)
    requires sig in s.bindings.Keys && other in s.bindings.Keys && other != sig
    ensures var s1 := WriteRawInPlace(s, sig, field, val);
            s1.bindings[other] == s.bindings[other] &&
            (s.bindings[other] != s.bindings[sig] ==> s1.heap[s1.bindings[other]] == s.heap[s.bindings[other]])
  {
  }

  // Compatibility view for shallow reference-equality checks emitted by compose.ts.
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

  lemma RefEqMatchesHeapBinding(s: HeapStore, sig: nat, field: nat, val: int, obj: map<nat, int>)
    requires ValidHeapStore(s)
    requires sig in s.bindings.Keys
    ensures var r0 := RuneVal(s.bindings[sig], 0);
            var sInPlace := WriteRawInPlace(s, sig, field, val);
            var sFresh := WriteRawFreshAlloc(s, sig, obj);
            !RawWriteNotifies(r0, InPlaceWrite(1)) &&
            !(sig in sInPlace.notified) &&
            RawWriteNotifies(r0, FreshRefWrite(sFresh.bindings[sig])) &&
            sig in sFresh.notified
  {
  }

  // ---- 2. Real Push-Pull Signal Graph (Clean | MaybeDirty | Dirty) ----

  datatype SignalStatus = Clean | MaybeDirty | Dirty

  datatype SignalNode = SignalNode(
    id: nat,
    isDerived: bool,
    status: SignalStatus,
    epoch: nat,
    value: int,
    deps: set<nat>,
    depEpochs: map<nat, nat>
  )

  datatype SignalGraph = SignalGraph(
    nodes: map<nat, SignalNode>,
    rank: map<nat, nat>,
    stateHeap: map<nat, int>
  )

  predicate CleanDerivedMatchesDeps(g: SignalGraph, id: nat)
    requires id in g.nodes.Keys
  {
    var n := g.nodes[id];
    n.isDerived && n.status == Clean ==>
      (forall u :: u in n.deps ==>
        u in g.nodes.Keys &&
        g.nodes[u].status == Clean &&
        u in n.depEpochs.Keys &&
        n.depEpochs[u] == g.nodes[u].epoch)
  }

  predicate ValidSignalGraph(g: SignalGraph)
  {
    (forall id :: id in g.nodes.Keys ==> id in g.rank.Keys && g.nodes[id].id == id) &&
    (forall id :: id in g.nodes.Keys ==> g.nodes[id].deps <= g.nodes.Keys) &&
    (forall id, u :: id in g.nodes.Keys && u in g.nodes[id].deps ==> g.rank[u] < g.rank[id]) &&
    (forall id :: id in g.nodes.Keys && !g.nodes[id].isDerived ==> g.nodes[id].deps == {} && g.nodes[id].status == Clean) &&
    (forall id :: id in g.nodes.Keys ==> CleanDerivedMatchesDeps(g, id))
  }

  function MarkDownstream(nodes: map<nat, SignalNode>, direct: set<nat>, indirect: set<nat>): map<nat, SignalNode>
  {
    map k | k in nodes.Keys ::
      if k in direct && nodes[k].isDerived then
        SignalNode(nodes[k].id, true, Dirty, nodes[k].epoch, nodes[k].value, nodes[k].deps, nodes[k].depEpochs)
      else if k in indirect && nodes[k].isDerived && nodes[k].status == Clean then
        SignalNode(nodes[k].id, true, MaybeDirty, nodes[k].epoch, nodes[k].value, nodes[k].deps, nodes[k].depEpochs)
      else
        nodes[k]
  }

  function PushSourceUpdate(g: SignalGraph, srcId: nat, newVal: int): SignalGraph
    requires srcId in g.nodes.Keys && !g.nodes[srcId].isDerived
    requires forall k :: k in g.nodes.Keys ==> k in g.rank.Keys
  {
    var src := g.nodes[srcId];
    var updatedSrc := SignalNode(srcId, false, Clean, src.epoch + 1, newVal, {}, map[]);
    var direct := set k | k in g.nodes.Keys && srcId in g.nodes[k].deps;
    var indirect := set k | k in g.nodes.Keys && k != srcId && g.nodes[k].isDerived && g.rank[k] > g.rank[srcId];
    var nextNodes := MarkDownstream(g.nodes[srcId := updatedSrc], direct, indirect);
    SignalGraph(nextNodes, g.rank, g.stateHeap[srcId := newVal])
  }

  function SnapshotDepEpochs(deps: set<nat>, nodes: map<nat, SignalNode>): map<nat, nat>
    requires deps <= nodes.Keys
  {
    map u | u in deps :: nodes[u].epoch
  }

  predicate DepsAreClean(g: SignalGraph, deps: set<nat>)
  {
    forall u :: u in deps ==> u in g.nodes.Keys && g.nodes[u].status == Clean
  }

  predicate DerivedInputsChanged(g: SignalGraph, dId: nat)
    requires dId in g.nodes.Keys
    requires g.nodes[dId].deps <= g.nodes.Keys
  {
    var d := g.nodes[dId];
    d.status == Dirty ||
    exists u :: u in d.deps && (!(u in d.depEpochs.Keys) || d.depEpochs[u] != g.nodes[u].epoch)
  }

  function PullDerived(g: SignalGraph, dId: nat, computedVal: int): SignalGraph
    requires dId in g.nodes.Keys && g.nodes[dId].isDerived
    requires g.nodes[dId].deps <= g.nodes.Keys
    requires DepsAreClean(g, g.nodes[dId].deps)
  {
    var d := g.nodes[dId];
    if d.status == Clean then
      g
    else if DerivedInputsChanged(g, dId) then
      var refreshed := SignalNode(dId, true, Clean, d.epoch + 1, computedVal, d.deps, SnapshotDepEpochs(d.deps, g.nodes));
      SignalGraph(g.nodes[dId := refreshed], g.rank, g.stateHeap)
    else
      // MaybeDirty false alarm: upstream epochs match cached depEpochs, so skip recompute.
      var cleaned := SignalNode(dId, true, Clean, d.epoch, d.value, d.deps, d.depEpochs);
      SignalGraph(g.nodes[dId := cleaned], g.rank, g.stateHeap)
  }

  lemma PushSourcePreservesValidAndMarksDirectDirty(g: SignalGraph, srcId: nat, drvId: nat, newVal: int)
    requires ValidSignalGraph(g)
    requires srcId in g.nodes.Keys && !g.nodes[srcId].isDerived
    requires drvId in g.nodes.Keys && g.nodes[drvId].isDerived && srcId in g.nodes[drvId].deps
    ensures var g1 := PushSourceUpdate(g, srcId, newVal);
            ValidSignalGraph(g1) &&
            g1.nodes[srcId].epoch == g.nodes[srcId].epoch + 1 &&
            g1.nodes[srcId].value == newVal &&
            g1.nodes[drvId].status == Dirty &&
            g1.nodes[drvId].value == g.nodes[drvId].value
  {
    var g1 := PushSourceUpdate(g, srcId, newVal);
    assert g1.nodes.Keys == g.nodes.Keys;
    forall id | id in g1.nodes.Keys
      ensures CleanDerivedMatchesDeps(g1, id)
    {
      if g1.nodes[id].isDerived && g1.nodes[id].status == Clean {
        assert g.nodes[id].status == Clean;
        assert !(srcId in g.nodes[id].deps);
        assert !(g.rank[id] > g.rank[srcId]);
        forall u | u in g1.nodes[id].deps
          ensures u in g1.nodes.Keys && g1.nodes[u].status == Clean && u in g1.nodes[id].depEpochs.Keys && g1.nodes[id].depEpochs[u] == g1.nodes[u].epoch
        {
          assert u != srcId;
          assert g.rank[u] < g.rank[id] <= g.rank[srcId];
          assert g1.nodes[u].epoch == g.nodes[u].epoch;
          assert g1.nodes[u].status == g.nodes[u].status;
        }
      }
    }
  }

  lemma PullDerivedIsPureAndGlitchFree(g: SignalGraph, dId: nat, srcId: nat, computedVal: int)
    requires ValidSignalGraph(g)
    requires dId in g.nodes.Keys && g.nodes[dId].isDerived
    requires srcId in g.nodes[dId].deps
    requires DepsAreClean(g, g.nodes[dId].deps)
    ensures var g1 := PullDerived(g, dId, computedVal);
            ValidSignalGraph(g1) &&
            g1.stateHeap == g.stateHeap &&
            g1.nodes[srcId] == g.nodes[srcId] &&
            g1.nodes[dId].status == Clean &&
            srcId in g1.nodes[dId].depEpochs.Keys &&
            g1.nodes[dId].depEpochs[srcId] == g1.nodes[srcId].epoch
  {
    var g1 := PullDerived(g, dId, computedVal);
    assert g1.nodes.Keys == g.nodes.Keys;
    forall id | id in g1.nodes.Keys
      ensures CleanDerivedMatchesDeps(g1, id)
    {
      if id == dId {
        assert CleanDerivedMatchesDeps(g1, dId);
      } else if g1.nodes[id].isDerived && g1.nodes[id].status == Clean {
        assert g.nodes[id].status == Clean;
        if dId in g.nodes[id].deps {
          assert g.nodes[dId].status == Clean;
          assert g1 == g;
        }
      }
    }
  }

  lemma DiamondPushMarksIndirectMaybeDirty(g: SignalGraph, srcId: nat, midId: nat, leafId: nat, newVal: int)
    requires ValidSignalGraph(g)
    requires srcId in g.nodes.Keys && !g.nodes[srcId].isDerived
    requires midId in g.nodes.Keys && g.nodes[midId].isDerived && srcId in g.nodes[midId].deps
    requires leafId in g.nodes.Keys && g.nodes[leafId].isDerived && midId in g.nodes[leafId].deps && !(srcId in g.nodes[leafId].deps)
    requires g.nodes[leafId].status == Clean
    ensures var g1 := PushSourceUpdate(g, srcId, newVal);
            g1.nodes[midId].status == Dirty &&
            g1.nodes[leafId].status == MaybeDirty &&
            g1.nodes[leafId].value == g.nodes[leafId].value &&
            g1.nodes[leafId].epoch == g.nodes[leafId].epoch
  {
    assert g.rank[srcId] < g.rank[midId] < g.rank[leafId];
  }

  lemma EffectObservesConsistentSourceAndDerived(g: SignalGraph, srcId: nat, drvId: nat)
    requires ValidSignalGraph(g)
    requires srcId in g.nodes.Keys && drvId in g.nodes.Keys
    requires g.nodes[drvId].isDerived && srcId in g.nodes[drvId].deps
    requires g.nodes[drvId].status == Clean
    ensures g.nodes[srcId].status == Clean &&
            srcId in g.nodes[drvId].depEpochs.Keys &&
            g.nodes[drvId].depEpochs[srcId] == g.nodes[srcId].epoch
  {
    assert CleanDerivedMatchesDeps(g, drvId);
  }

  lemma PullMaybeDirtyUnchangedSkipsRecompute(g: SignalGraph, dId: nat, computedVal: int)
    requires ValidSignalGraph(g)
    requires dId in g.nodes.Keys && g.nodes[dId].isDerived
    requires g.nodes[dId].status == MaybeDirty
    requires DepsAreClean(g, g.nodes[dId].deps)
    requires !DerivedInputsChanged(g, dId)
    ensures var g1 := PullDerived(g, dId, computedVal);
            g1.nodes[dId].status == Clean &&
            g1.nodes[dId].epoch == g.nodes[dId].epoch &&
            g1.nodes[dId].value == g.nodes[dId].value &&
            g1.stateHeap == g.stateHeap
  {
  }

  // Impure $derived trace proof: arbitrary sequence of pure reads preserves stateHeap.
  datatype DerivedOp = PureStateRead(sigId: nat) | ImpureStateWrite(sigId: nat, val: int)

  predicate AllPureDerivedOps(ops: seq<DerivedOp>)
    decreases |ops|
  {
    if |ops| == 0 then true
    else ops[0].PureStateRead? && AllPureDerivedOps(ops[1..])
  }

  function RunDerivedOps(heap: map<nat, int>, ops: seq<DerivedOp>): map<nat, int>
    decreases |ops|
  {
    if |ops| == 0 then heap
    else
      var next := match ops[0] {
        case PureStateRead(_) => heap
        case ImpureStateWrite(sigId, val) => heap[sigId := val]
      };
      RunDerivedOps(next, ops[1..])
  }

  lemma PureDerivedTracePreservesHeap(heap: map<nat, int>, ops: seq<DerivedOp>)
    requires AllPureDerivedOps(ops)
    ensures RunDerivedOps(heap, ops) == heap
    decreases |ops|
  {
    if |ops| > 0 {
      PureDerivedTracePreservesHeap(heap, ops[1..]);
    }
  }

  // ---- 3. Real Nested $effect Ownership Tree, Cycle Convergence & Pre-await Tracking Stack ----

  datatype EffectNode = EffectNode(
    id: nat,
    parent: Option<nat>,
    alive: bool,
    resourcesAcquired: nat,
    resourcesCleaned: nat,
    hasPreAwaitCleanup: bool
  )

  datatype EffectTree = EffectTree(
    nodes: map<nat, EffectNode>,
    rank: map<nat, nat>
  )

  predicate IsDescendantOrSelf(t: EffectTree, root: nat, id: nat)
    requires root in t.nodes.Keys && id in t.nodes.Keys
    requires forall k :: k in t.nodes.Keys ==> k in t.rank.Keys
    requires forall k :: k in t.nodes.Keys && t.nodes[k].parent.Some? ==>
      t.nodes[k].parent.val in t.nodes.Keys && t.rank[t.nodes[k].parent.val] < t.rank[k]
    decreases t.rank[id]
  {
    if id == root then true
    else
      match t.nodes[id].parent {
        case None => false
        case Some(p) => IsDescendantOrSelf(t, root, p)
      }
  }

  predicate ValidEffectTree(t: EffectTree)
  {
    (forall k :: k in t.nodes.Keys ==> k in t.rank.Keys && t.nodes[k].id == k) &&
    (forall k :: k in t.nodes.Keys && t.nodes[k].parent.Some? ==>
      t.nodes[k].parent.val in t.nodes.Keys && t.rank[t.nodes[k].parent.val] < t.rank[k]) &&
    (forall k :: k in t.nodes.Keys && t.nodes[k].parent.Some? && t.nodes[k].alive ==>
      t.nodes[t.nodes[k].parent.val].alive) &&
    (forall k :: k in t.nodes.Keys && !t.nodes[k].alive && t.nodes[k].hasPreAwaitCleanup ==>
      t.nodes[k].resourcesCleaned == t.nodes[k].resourcesAcquired)
  }

  function CleanupNode(n: EffectNode): EffectNode
  {
    var cleaned := if n.hasPreAwaitCleanup then n.resourcesAcquired else n.resourcesCleaned;
    EffectNode(n.id, n.parent, false, n.resourcesAcquired, cleaned, n.hasPreAwaitCleanup)
  }

  function DestroySubtree(t: EffectTree, root: nat): EffectTree
    requires ValidEffectTree(t) && root in t.nodes.Keys
  {
    EffectTree(
      map k | k in t.nodes.Keys ::
        if IsDescendantOrSelf(t, root, k) then CleanupNode(t.nodes[k]) else t.nodes[k],
      t.rank
    )
  }

  lemma IsDescendantParentAlsoDescendant(t: EffectTree, root: nat, k: nat, p: nat)
    requires ValidEffectTree(t)
    requires root in t.nodes.Keys && k in t.nodes.Keys && p in t.nodes.Keys
    requires t.nodes[k].parent == Some(p)
    requires IsDescendantOrSelf(t, root, p)
    ensures IsDescendantOrSelf(t, root, k)
  {
    if k != root {
    }
  }

  lemma DestroySubtreeCascadesAndPreservesValid(t: EffectTree, root: nat)
    requires ValidEffectTree(t) && root in t.nodes.Keys
    ensures var t1 := DestroySubtree(t, root);
            ValidEffectTree(t1) &&
            !t1.nodes[root].alive &&
            (forall k :: k in t.nodes.Keys && IsDescendantOrSelf(t, root, k) ==> !t1.nodes[k].alive) &&
            (forall k :: k in t.nodes.Keys && IsDescendantOrSelf(t, root, k) && t.nodes[k].hasPreAwaitCleanup ==>
              t1.nodes[k].resourcesCleaned == t.nodes[k].resourcesAcquired)
  {
    var t1 := DestroySubtree(t, root);
    forall k | k in t1.nodes.Keys && t1.nodes[k].parent.Some? && t1.nodes[k].alive
      ensures t1.nodes[t1.nodes[k].parent.val].alive
    {
      var p := t1.nodes[k].parent.val;
      assert !IsDescendantOrSelf(t, root, k);
      if IsDescendantOrSelf(t, root, p) {
        IsDescendantParentAlsoDescendant(t, root, k, p);
      }
    }
  }

  lemma DestroyMissingPreAwaitCleanupLeaks(t: EffectTree, root: nat, child: nat)
    requires ValidEffectTree(t) && root in t.nodes.Keys && child in t.nodes.Keys
    requires IsDescendantOrSelf(t, root, child)
    requires !t.nodes[child].hasPreAwaitCleanup
    requires t.nodes[child].resourcesCleaned < t.nodes[child].resourcesAcquired
    ensures var t1 := DestroySubtree(t, root);
            !t1.nodes[child].alive &&
            t1.nodes[child].resourcesCleaned < t1.nodes[child].resourcesAcquired
  {
  }

  // Pre-await tracking stack using Option<nat>.
  datatype ReactionCtx = ReactionCtx(
    activeReaction: Option<nat>,
    trackedDeps: map<nat, set<nat>>,
    untrackedReads: nat,
    lateCleanups: nat
  )

  function GetSubs(m: map<nat, set<nat>>, sigId: nat): set<nat>
  {
    if sigId in m then m[sigId] else {}
  }

  function InitReactionCtx(): ReactionCtx
  {
    ReactionCtx(None, map[], 0, 0)
  }

  function BeginReaction(ctx: ReactionCtx, reactionId: nat): ReactionCtx
  {
    ReactionCtx(Some(reactionId), ctx.trackedDeps, ctx.untrackedReads, ctx.lateCleanups)
  }

  function SuspendReactionAtAwait(ctx: ReactionCtx): ReactionCtx
  {
    ReactionCtx(None, ctx.trackedDeps, ctx.untrackedReads, ctx.lateCleanups)
  }

  function ReadSignalInReaction(ctx: ReactionCtx, sigId: nat): ReactionCtx
  {
    match ctx.activeReaction {
      case Some(rId) =>
        ReactionCtx(ctx.activeReaction, ctx.trackedDeps[sigId := GetSubs(ctx.trackedDeps, sigId) + {rId}], ctx.untrackedReads, ctx.lateCleanups)
      case None =>
        ReactionCtx(ctx.activeReaction, ctx.trackedDeps, ctx.untrackedReads + 1, ctx.lateCleanups)
    }
  }

  function RegisterCleanupInReaction(ctx: ReactionCtx): ReactionCtx
  {
    match ctx.activeReaction {
      case Some(_) => ctx
      case None => ReactionCtx(ctx.activeReaction, ctx.trackedDeps, ctx.untrackedReads, ctx.lateCleanups + 1)
    }
  }

  lemma PreAwaitReadSubscribesReaction(ctx: ReactionCtx, rId: nat, sigId: nat)
    ensures var ctx1 := ReadSignalInReaction(BeginReaction(ctx, rId), sigId);
            rId in GetSubs(ctx1.trackedDeps, sigId) &&
            ctx1.untrackedReads == ctx.untrackedReads
  {
  }

  lemma AwaitClearsActiveReactionAndBlocksTracking(rId: nat, sigId: nat)
    ensures var ctx1 := BeginReaction(InitReactionCtx(), rId);
            var ctx2 := SuspendReactionAtAwait(ctx1);
            var ctx3 := ReadSignalInReaction(ctx2, sigId);
            var ctx4 := RegisterCleanupInReaction(ctx3);
            ctx2.activeReaction == None &&
            ctx3.trackedDeps == ctx2.trackedDeps &&
            ctx3.untrackedReads == 1 &&
            ctx4.lateCleanups == 1
  {
  }

  // Guarded vs unguarded $effect flush convergence.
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

  function RunUnguardedFlushes(s: EffectState, steps: nat): EffectState
    decreases steps
  {
    if steps == 0 then s
    else RunUnguardedFlushes(StepUnguardedCycle(s), steps - 1)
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
    ensures steps > 0 ==> !RunGuardedFlushes(s, steps).dirty
  {
    if steps > 0 {
      GuardedEffectFixedPoint(StepGuardedEffect(s), steps - 1);
    }
  }

  lemma UnguardedCycleDivergesInductively(s: EffectState, steps: nat)
    ensures var end := RunUnguardedFlushes(s, steps);
            end.stateVal == s.stateVal + steps &&
            end.flushCount == s.flushCount + steps &&
            (steps > 0 ==> end.dirty)
    decreases steps
  {
    if steps > 0 {
      UnguardedCycleDivergesInductively(StepUnguardedCycle(s), steps - 1);
    }
  }
}
