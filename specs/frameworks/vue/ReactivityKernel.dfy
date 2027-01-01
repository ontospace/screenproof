// Vue 3 reactivity semantics kernel:
// 1. Real proxy dependency tracking map (target / deps / snapshots) vs destructured value copy
// 2. Real reactive dependency DAG (reads / writes / topological rank) & bounded flush convergence
// 3. Real active-effect stack across await & multi-flight onCleanup cancellation
// 4. Real computed purity & dependency-version cache coherence
module VueReactivityKernel {
  // ---- 1. Real Proxy Dependency Tracking Map vs Destructured Value Copy ----

  datatype BindingKind =
    | ReactiveProxy
    | ToRefsProxy
    | StoreToRefsProxy
    | RawDestructured

  datatype ProxyStore = ProxyStore(
    target: map<nat, int>,
    deps: map<nat, set<nat>>,
    snapshots: map<nat, int>,
    versions: map<nat, nat>,
    notified: set<nat>
  )

  datatype StoreMutation = SetKey(key: nat, val: int)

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

  function GetDeps(deps: map<nat, set<nat>>, key: nat): set<nat>
  {
    if key in deps then deps[key] else {}
  }

  function GetVersion(versions: map<nat, nat>, key: nat): nat
  {
    if key in versions then versions[key] else 0
  }

  function InitProxyStore(initial: map<nat, int>): ProxyStore
  {
    ProxyStore(initial, map[], initial, map[], {})
  }

  function TrackRead(s: ProxyStore, effectId: nat, key: nat, kind: BindingKind): ProxyStore
  {
    if TracksUpdates(kind) then
      ProxyStore(s.target, s.deps[key := GetDeps(s.deps, key) + {effectId}], s.snapshots, s.versions, s.notified)
    else
      s
  }

  function MutateTarget(s: ProxyStore, key: nat, val: int): ProxyStore
  {
    ProxyStore(
      s.target[key := val],
      s.deps,
      s.snapshots,
      s.versions[key := GetVersion(s.versions, key) + 1],
      GetDeps(s.deps, key)
    )
  }

  function ApplyMutations(s: ProxyStore, ms: seq<StoreMutation>): ProxyStore
    decreases |ms|
  {
    if |ms| == 0 then s
    else ApplyMutations(MutateTarget(s, ms[0].key, ms[0].val), ms[1..])
  }

  function ReadBinding(s: ProxyStore, key: nat, kind: BindingKind): int
    requires key in s.target && key in s.snapshots
  {
    if TracksUpdates(kind) then s.target[key] else s.snapshots[key]
  }

  function ReadObservedVersion(b: BindingKind, initialVersion: int, currentVersion: int): int
  {
    var s0 := InitProxyStore(map[0 := initialVersion]);
    var s1 := MutateTarget(s0, 0, currentVersion);
    ReadBinding(s1, 0, b)
  }

  lemma TrackedReadSubscribesAndNotifies(s: ProxyStore, effectId: nat, key: nat, val: int, kind: BindingKind)
    requires TracksUpdates(kind)
    ensures var s1 := TrackRead(s, effectId, key, kind);
            var s2 := MutateTarget(s1, key, val);
            effectId in GetDeps(s1.deps, key) &&
            effectId in s2.notified &&
            key in s2.target &&
            s2.target[key] == val &&
            GetVersion(s2.versions, key) == GetVersion(s.versions, key) + 1
  {
  }

  lemma RawDestructureMissesSubscriptionAndNotification(s: ProxyStore, effectId: nat, key: nat, val: int)
    requires effectId !in GetDeps(s.deps, key)
    ensures var kind := DestructureBinding(ReactiveProxy, false);
            var s1 := TrackRead(s, effectId, key, kind);
            var s2 := MutateTarget(s1, key, val);
            s1 == s &&
            effectId !in GetDeps(s1.deps, key) &&
            effectId !in s2.notified
  {
  }

  lemma ApplyMutationsPreservesSnapshotsAndDeps(s: ProxyStore, ms: seq<StoreMutation>)
    ensures var end := ApplyMutations(s, ms);
            end.snapshots == s.snapshots &&
            end.deps == s.deps &&
            s.target.Keys <= end.target.Keys &&
            s.snapshots.Keys <= end.snapshots.Keys
    decreases |ms|
  {
    if |ms| > 0 {
      ApplyMutationsPreservesSnapshotsAndDeps(MutateTarget(s, ms[0].key, ms[0].val), ms[1..]);
    }
  }

  lemma TrackedReaderAlwaysObservesLatest(s: ProxyStore, ms: seq<StoreMutation>, key: nat, kind: BindingKind)
    requires TracksUpdates(kind)
    requires key in s.target && key in s.snapshots
    ensures var end := ApplyMutations(s, ms);
            key in end.target && key in end.snapshots &&
            ReadBinding(end, key, kind) == end.target[key]
  {
    ApplyMutationsPreservesSnapshotsAndDeps(s, ms);
  }

  lemma RawDestructureAlwaysObservesStaleSnapshot(s: ProxyStore, ms: seq<StoreMutation>, key: nat)
    requires key in s.target && key in s.snapshots
    ensures var end := ApplyMutations(s, ms);
            var raw := DestructureBinding(ReactiveProxy, false);
            key in end.target && key in end.snapshots &&
            ReadBinding(end, key, raw) == s.snapshots[key]
  {
    ApplyMutationsPreservesSnapshotsAndDeps(s, ms);
  }

  lemma RawDestructureDivergesAfterUpdate(s: ProxyStore, key: nat, newVal: int, ms: seq<StoreMutation>)
    requires key in s.target && key in s.snapshots
    requires s.target[key] == s.snapshots[key]
    requires newVal != s.snapshots[key]
    ensures var end := MutateTarget(ApplyMutations(s, ms), key, newVal);
            key in end.target && key in end.snapshots &&
            ReadBinding(end, key, DestructureBinding(ReactiveProxy, true)) == newVal &&
            ReadBinding(end, key, DestructureBinding(ReactiveProxy, false)) == s.snapshots[key] &&
            ReadBinding(end, key, DestructureBinding(ReactiveProxy, false)) != end.target[key]
  {
    ApplyMutationsPreservesSnapshotsAndDeps(s, ms);
  }

  lemma ApplyMutationsMonotoneVersions(s: ProxyStore, ms: seq<StoreMutation>, key: nat)
    ensures GetVersion(ApplyMutations(s, ms).versions, key) >= GetVersion(s.versions, key)
    decreases |ms|
  {
    if |ms| > 0 {
      ApplyMutationsMonotoneVersions(MutateTarget(s, ms[0].key, ms[0].val), ms[1..], key);
    }
  }

  lemma MutateTargetFramesOtherKeys(s: ProxyStore, key: nat, other: nat, val: int)
    requires other != key
    ensures var s1 := MutateTarget(s, key, val);
            (other in s1.target <==> other in s.target) &&
            (other in s.target ==> s1.target[other] == s.target[other]) &&
            GetVersion(s1.versions, other) == GetVersion(s.versions, other) &&
            GetDeps(s1.deps, other) == GetDeps(s.deps, other)
  {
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

  // ---- 2. Real Reactive Dependency DAG & Bounded Flush Convergence ----

  datatype WatcherNode = WatcherNode(id: nat, readKeys: set<nat>, writeKeys: set<nat>)

  datatype DepGraph = DepGraph(
    nodes: map<nat, WatcherNode>,
    rank: map<nat, nat>
  )

  datatype FlushState = FlushState(
    pending: set<nat>,
    fired: set<nat>,
    steps: nat
  )

  predicate StrictlyOrderedDag(g: DepGraph)
  {
    (forall u :: u in g.nodes.Keys ==> u in g.rank.Keys) &&
    (forall u :: u in g.nodes.Keys ==> g.nodes[u].writeKeys * g.nodes[u].readKeys == {}) &&
    (forall u, v ::
      (u in g.nodes.Keys && v in g.nodes.Keys && u != v && g.nodes[u].writeKeys * g.nodes[v].readKeys != {}) ==> g.rank[u] < g.rank[v])
  }

  function TriggeredBy(g: DepGraph, u: nat): set<nat>
    requires u in g.nodes.Keys
  {
    set v | v in g.nodes.Keys && g.nodes[u].writeKeys * g.nodes[v].readKeys != {}
  }

  predicate ValidFlushState(g: DepGraph, fs: FlushState)
  {
    StrictlyOrderedDag(g) &&
    fs.fired <= g.nodes.Keys &&
    fs.pending <= g.nodes.Keys &&
    fs.fired * fs.pending == {} &&
    fs.steps == |fs.fired| &&
    (forall f, p :: f in fs.fired && p in fs.pending ==> g.rank[f] <= g.rank[p])
  }

  predicate IsMinRankPending(g: DepGraph, fs: FlushState, u: nat)
  {
    StrictlyOrderedDag(g) &&
    fs.pending <= g.nodes.Keys &&
    u in fs.pending &&
    (forall p :: p in fs.pending ==> g.rank[u] <= g.rank[p])
  }

  function StepDagFlush(g: DepGraph, fs: FlushState, u: nat): FlushState
    requires u in g.nodes.Keys
  {
    FlushState((fs.pending - {u}) + TriggeredBy(g, u), fs.fired + {u}, fs.steps + 1)
  }

  lemma InitFlushValid(g: DepGraph, initialPending: set<nat>)
    requires StrictlyOrderedDag(g)
    requires initialPending <= g.nodes.Keys
    ensures ValidFlushState(g, FlushState(initialPending, {}, 0))
  {
  }

  lemma DagFlushStepPreservesInvariantAndDecreases(g: DepGraph, fs: FlushState, u: nat)
    requires ValidFlushState(g, fs)
    requires IsMinRankPending(g, fs, u)
    ensures var fs1 := StepDagFlush(g, fs, u);
            ValidFlushState(g, fs1) &&
            |g.nodes.Keys - fs1.fired| == |g.nodes.Keys - fs.fired| - 1 &&
            fs1.steps <= |g.nodes.Keys|
  {
    var trig := TriggeredBy(g, u);
    var fs1 := StepDagFlush(g, fs, u);
    assert u !in trig;
    assert u !in fs.fired;
    forall v | v in trig
      ensures g.rank[u] < g.rank[v]
    {
      assert v in g.nodes.Keys;
      assert v != u;
      assert g.nodes[u].writeKeys * g.nodes[v].readKeys != {};
    }
    assert fs.fired * trig == {};
    assert fs1.fired * fs1.pending == {};
    assert fs1.fired == fs.fired + {u};
    assert g.nodes.Keys - fs1.fired == (g.nodes.Keys - fs.fired) - {u};
    assert u in g.nodes.Keys - fs.fired;
    assert |fs1.fired| <= |g.nodes.Keys| by {
      SetSubsetCard(fs1.fired, g.nodes.Keys);
    }
  }

  lemma SetSubsetCard(a: set<nat>, b: set<nat>)
    requires a <= b
    ensures |a| <= |b|
    decreases |b|
  {
    if a != {} {
      var x :| x in a;
      SetSubsetCard(a - {x}, b - {x});
    }
  }

  lemma ExistsMinRankPending(g: DepGraph, fs: FlushState)
    requires ValidFlushState(g, fs)
    requires fs.pending != {}
    ensures exists u :: IsMinRankPending(g, fs, u)
  {
    ExistsMinRankInSet(g, fs.pending);
    var u :| u in fs.pending && (forall p :: p in fs.pending ==> g.rank[u] <= g.rank[p]);
    assert IsMinRankPending(g, fs, u);
  }

  lemma ExistsMinRankInSet(g: DepGraph, s: set<nat>)
    requires StrictlyOrderedDag(g)
    requires s <= g.nodes.Keys && s != {}
    ensures exists u :: u in s && (forall p :: p in s ==> g.rank[u] <= g.rank[p])
    decreases |s|
  {
    var x :| x in s;
    var rest := s - {x};
    if rest == {} {
      assert forall p :: p in s ==> p == x;
    } else {
      ExistsMinRankInSet(g, rest);
      var m :| m in rest && (forall p :: p in rest ==> g.rank[m] <= g.rank[p]);
      if g.rank[x] <= g.rank[m] {
        assert x in s && (forall p :: p in s ==> g.rank[x] <= g.rank[p]);
      } else {
        assert m in s && (forall p :: p in s ==> g.rank[m] <= g.rank[p]);
      }
    }
  }

  lemma DagFlushStepsBounded(g: DepGraph, fs: FlushState)
    requires ValidFlushState(g, fs)
    ensures fs.steps <= |g.nodes.Keys|
    ensures fs.steps + |g.nodes.Keys - fs.fired| == |g.nodes.Keys|
  {
    SetSubsetCard(fs.fired, g.nodes.Keys);
    assert g.nodes.Keys == fs.fired + (g.nodes.Keys - fs.fired);
  }

  // Guarded self-cycle with monotone variant (limit - value >= 0) vs unguarded cycle divergence.
  function StepGuardedSelfCycle(val: int, limit: int, step: int): int
    requires step > 0
  {
    if val < limit then
      if val + step <= limit then val + step else limit
    else
      val
  }

  function RunGuardedSelfCycle(val: int, limit: int, step: int, k: nat): int
    requires step > 0
    decreases k
  {
    if k == 0 then val
    else RunGuardedSelfCycle(StepGuardedSelfCycle(val, limit, step), limit, step, k - 1)
  }

  function StepUnguardedSelfCycle(val: int, step: int): int
    requires step > 0
  {
    val + step
  }

  function RunUnguardedSelfCycle(val: int, step: int, k: nat): int
    requires step > 0
    decreases k
  {
    if k == 0 then val
    else RunUnguardedSelfCycle(StepUnguardedSelfCycle(val, step), step, k - 1)
  }

  lemma GuardedSelfCycleReachesFixedPoint(val: int, limit: int, step: int, k: nat)
    requires step > 0
    requires k >= (if val < limit then limit - val else 0)
    ensures var end := RunGuardedSelfCycle(val, limit, step, k);
            end >= limit &&
            StepGuardedSelfCycle(end, limit, step) == end
    decreases k
  {
    if k == 0 {
      assert val >= limit;
    } else {
      var next := StepGuardedSelfCycle(val, limit, step);
      GuardedSelfCycleReachesFixedPoint(next, limit, step, k - 1);
    }
  }

  lemma GuardedSelfCycleVariantDecreases(val: int, limit: int, step: int)
    requires step > 0 && val < limit
    ensures var next := StepGuardedSelfCycle(val, limit, step);
            0 <= limit - next < limit - val
  {
  }

  lemma UnguardedSelfCycleDiverges(val: int, step: int, k: nat)
    requires step > 0
    ensures RunUnguardedSelfCycle(val, step, k) == val + k * step
    ensures StepUnguardedSelfCycle(RunUnguardedSelfCycle(val, step, k), step) != RunUnguardedSelfCycle(val, step, k)
    decreases k
  {
    if k > 0 {
      UnguardedSelfCycleDiverges(val + step, step, k - 1);
    }
  }

  predicate WatchConverges(inCycle: bool, hasConvergingGuard: bool)
  {
    !inCycle || hasConvergingGuard
  }

  // ---- 3. Real Active-Effect Stack Across await & Multi-Flight onCleanup Cancellation ----

  datatype EffectRuntime = EffectRuntime(
    activeEffectStack: seq<nat>,
    deps: map<nat, set<nat>>,
    untrackedReads: nat,
    hooksRegistered: map<nat, nat>,
    orphanedHooks: nat
  )

  function GetHookCount(hooks: map<nat, nat>, effId: nat): nat
  {
    if effId in hooks then hooks[effId] else 0
  }

  function InitEffectRuntime(): EffectRuntime
  {
    EffectRuntime([], map[], 0, map[], 0)
  }

  function EnterEffect(rt: EffectRuntime, effId: nat): EffectRuntime
  {
    EffectRuntime(rt.activeEffectStack + [effId], rt.deps, rt.untrackedReads, rt.hooksRegistered, rt.orphanedHooks)
  }

  function SuspendAtAwait(rt: EffectRuntime): EffectRuntime
  {
    var nextStack := if |rt.activeEffectStack| > 0 then rt.activeEffectStack[..|rt.activeEffectStack| - 1] else [];
    EffectRuntime(nextStack, rt.deps, rt.untrackedReads, rt.hooksRegistered, rt.orphanedHooks)
  }

  function ReadReactiveInEffect(rt: EffectRuntime, key: nat): EffectRuntime
  {
    if |rt.activeEffectStack| > 0 then
      var top := rt.activeEffectStack[|rt.activeEffectStack| - 1];
      EffectRuntime(rt.activeEffectStack, rt.deps[key := GetDeps(rt.deps, key) + {top}], rt.untrackedReads, rt.hooksRegistered, rt.orphanedHooks)
    else
      EffectRuntime(rt.activeEffectStack, rt.deps, rt.untrackedReads + 1, rt.hooksRegistered, rt.orphanedHooks)
  }

  function RegisterHookInEffect(rt: EffectRuntime): EffectRuntime
  {
    if |rt.activeEffectStack| > 0 then
      var top := rt.activeEffectStack[|rt.activeEffectStack| - 1];
      EffectRuntime(rt.activeEffectStack, rt.deps, rt.untrackedReads, rt.hooksRegistered[top := GetHookCount(rt.hooksRegistered, top) + 1], rt.orphanedHooks)
    else
      EffectRuntime(rt.activeEffectStack, rt.deps, rt.untrackedReads, rt.hooksRegistered, rt.orphanedHooks + 1)
  }

  lemma NestedEffectSubscribesInnermost(rt: EffectRuntime, outer: nat, inner: nat, key: nat)
    requires outer != inner && outer !in GetDeps(rt.deps, key)
    ensures var rt1 := EnterEffect(EnterEffect(rt, outer), inner);
            var rt2 := ReadReactiveInEffect(rt1, key);
            inner in GetDeps(rt2.deps, key) &&
            outer !in GetDeps(rt2.deps, key) &&
            rt2.untrackedReads == rt.untrackedReads
  {
  }

  lemma PostAwaitReadIsUntracked(effId: nat, key: nat)
    ensures var rt1 := EnterEffect(InitEffectRuntime(), effId);
            var rt2 := SuspendAtAwait(rt1);
            var rt3 := ReadReactiveInEffect(rt2, key);
            rt2.activeEffectStack == [] &&
            rt3.deps == rt2.deps &&
            !(key in rt3.deps) &&
            rt3.untrackedReads == 1
  {
  }

  lemma PostAwaitHookIsOrphaned(effId: nat)
    ensures var rt1 := EnterEffect(InitEffectRuntime(), effId);
            var rt2 := SuspendAtAwait(rt1);
            var rt3 := RegisterHookInEffect(rt2);
            rt2.activeEffectStack == [] &&
            rt3.hooksRegistered == rt2.hooksRegistered &&
            rt3.orphanedHooks == 1
  {
  }

  // Multi-flight async onCleanup cancellation over arbitrary out-of-order completions.
  datatype MultiFlightState = MultiFlightState(
    nextEpoch: nat,
    activeEpoch: nat,
    inFlight: map<nat, int>,
    canceledEpochs: set<nat>,
    hasCommit: bool,
    committedEpoch: nat,
    committedValue: int
  )

  datatype FlightEvent =
    | StartFlightWithCleanup(payload: int)
    | CompleteFlight(epoch: nat)

  predicate ValidMultiFlight(s: MultiFlightState)
  {
    s.nextEpoch >= 1 &&
    (forall ep :: ep in s.inFlight.Keys ==> ep < s.nextEpoch) &&
    s.activeEpoch < s.nextEpoch &&
    (forall ep :: ep in s.inFlight.Keys && ep < s.activeEpoch ==> ep in s.canceledEpochs) &&
    (forall ep :: ep in s.canceledEpochs ==> ep < s.activeEpoch) &&
    (s.hasCommit ==> s.committedEpoch <= s.activeEpoch && s.committedEpoch < s.nextEpoch)
  }

  function InitMultiFlight(): MultiFlightState
  {
    MultiFlightState(1, 0, map[], {}, false, 0, 0)
  }

  function StartFlight(s: MultiFlightState, payload: int): MultiFlightState
  {
    var e := s.nextEpoch;
    MultiFlightState(
      e + 1,
      e,
      s.inFlight[e := payload],
      s.canceledEpochs + s.inFlight.Keys,
      s.hasCommit,
      s.committedEpoch,
      s.committedValue
    )
  }

  function CompleteFlightStep(s: MultiFlightState, epoch: nat): MultiFlightState
  {
    if epoch in s.inFlight.Keys then
      var rest := s.inFlight - {epoch};
      if epoch !in s.canceledEpochs && epoch == s.activeEpoch then
        MultiFlightState(s.nextEpoch, s.activeEpoch, rest, s.canceledEpochs, true, epoch, s.inFlight[epoch])
      else
        MultiFlightState(s.nextEpoch, s.activeEpoch, rest, s.canceledEpochs, s.hasCommit, s.committedEpoch, s.committedValue)
    else
      s
  }

  function StepMultiFlight(s: MultiFlightState, ev: FlightEvent): MultiFlightState
  {
    match ev {
      case StartFlightWithCleanup(payload) => StartFlight(s, payload)
      case CompleteFlight(epoch) => CompleteFlightStep(s, epoch)
    }
  }

  function RunMultiFlightTrace(s: MultiFlightState, events: seq<FlightEvent>): MultiFlightState
    decreases |events|
  {
    if |events| == 0 then s
    else RunMultiFlightTrace(StepMultiFlight(s, events[0]), events[1..])
  }

  lemma InitMultiFlightValid()
    ensures ValidMultiFlight(InitMultiFlight())
  {
  }

  lemma StartFlightCancelsAllPrior(s: MultiFlightState, payload: int)
    requires ValidMultiFlight(s)
    ensures var s1 := StartFlight(s, payload);
            ValidMultiFlight(s1) &&
            s1.activeEpoch == s.nextEpoch &&
            s.inFlight.Keys <= s1.canceledEpochs &&
            (forall ep :: ep in s.inFlight.Keys ==> ep < s1.activeEpoch && ep in s1.canceledEpochs)
  {
  }

  lemma StaleOutOfOrderCompletionBlocked(s: MultiFlightState, staleEpoch: nat)
    requires ValidMultiFlight(s)
    requires staleEpoch < s.activeEpoch
    ensures var s1 := CompleteFlightStep(s, staleEpoch);
            ValidMultiFlight(s1) &&
            s1.hasCommit == s.hasCommit &&
            s1.committedEpoch == s.committedEpoch &&
            s1.committedValue == s.committedValue
  {
  }

  lemma MultiFlightStepPreservesValid(s: MultiFlightState, ev: FlightEvent)
    requires ValidMultiFlight(s)
    ensures ValidMultiFlight(StepMultiFlight(s, ev))
  {
  }

  lemma MultiFlightTracePreservesValid(s: MultiFlightState, events: seq<FlightEvent>)
    requires ValidMultiFlight(s)
    ensures var end := RunMultiFlightTrace(s, events);
            ValidMultiFlight(end) &&
            s.activeEpoch <= end.activeEpoch &&
            (s.hasCommit ==> end.hasCommit && s.committedEpoch <= end.committedEpoch)
    decreases |events|
  {
    if |events| > 0 {
      MultiFlightStepPreservesValid(s, events[0]);
      MultiFlightTracePreservesValid(StepMultiFlight(s, events[0]), events[1..]);
    }
  }

  lemma TwoFlightOutOfOrderRaceSafe(p1: int, p2: int)
    ensures var s0 := InitMultiFlight();
            var s1 := StartFlight(s0, p1);
            var s2 := StartFlight(s1, p2);
            var s3 := CompleteFlightStep(s2, s2.activeEpoch);
            var s4 := CompleteFlightStep(s3, s1.activeEpoch);
            s4.hasCommit && s4.committedEpoch == s2.activeEpoch && s4.committedValue == p2
  {
  }

  // ---- 4. Real computed Purity & Dependency-Version Cache Coherence ----

  datatype EvalEffect = PureRead(key: nat) | WriteReactive(key: nat, val: int)

  predicate AllPureReads(trace: seq<EvalEffect>)
    decreases |trace|
  {
    if |trace| == 0 then true
    else trace[0].PureRead? && AllPureReads(trace[1..])
  }

  function CountWrites(trace: seq<EvalEffect>): nat
    decreases |trace|
  {
    if |trace| == 0 then 0
    else (if trace[0].WriteReactive? then 1 else 0) + CountWrites(trace[1..])
  }

  function RunComputedTrace(s: ProxyStore, trace: seq<EvalEffect>): ProxyStore
    decreases |trace|
  {
    if |trace| == 0 then s
    else
      var s1 := match trace[0] {
        case PureRead(_) => s
        case WriteReactive(k, v) => MutateTarget(s, k, v)
      };
      RunComputedTrace(s1, trace[1..])
  }

  lemma PureComputedLeavesStoreUnchanged(s: ProxyStore, trace: seq<EvalEffect>)
    requires AllPureReads(trace)
    ensures CountWrites(trace) == 0
    ensures RunComputedTrace(s, trace) == s
    ensures RunComputedTrace(s, trace).target == s.target
    ensures RunComputedTrace(s, trace).versions == s.versions
    decreases |trace|
  {
    if |trace| > 0 {
      PureComputedLeavesStoreUnchanged(s, trace[1..]);
    }
  }

  lemma WriteInComputedMutatesTargetAndBreaksPurity(s: ProxyStore, k: nat, v: int)
    ensures var s1 := RunComputedTrace(s, [WriteReactive(k, v)]);
            CountWrites([WriteReactive(k, v)]) == 1 &&
            GetVersion(s1.versions, k) == GetVersion(s.versions, k) + 1 &&
            k in s1.target && s1.target[k] == v
  {
  }

  datatype ComputedCache = ComputedCache(
    deps: set<nat>,
    depVersions: map<nat, nat>,
    cachedValue: int,
    dirty: bool
  )

  predicate CacheCoherent(c: ComputedCache, s: ProxyStore)
  {
    !c.dirty ==> (forall k :: k in c.deps ==> k in c.depVersions.Keys && c.depVersions[k] == GetVersion(s.versions, k))
  }

  function SnapshotVersions(deps: set<nat>, versions: map<nat, nat>): map<nat, nat>
  {
    map k | k in deps :: GetVersion(versions, k)
  }

  function RecomputeCache(c: ComputedCache, s: ProxyStore, newValue: int): ComputedCache
  {
    ComputedCache(c.deps, SnapshotVersions(c.deps, s.versions), newValue, false)
  }

  function InvalidateOnMutation(c: ComputedCache, key: nat): ComputedCache
  {
    if key in c.deps then
      ComputedCache(c.deps, c.depVersions, c.cachedValue, true)
    else
      c
  }

  lemma RecomputeEstablishesCoherence(c: ComputedCache, s: ProxyStore, newValue: int)
    ensures CacheCoherent(RecomputeCache(c, s, newValue), s)
  {
  }

  lemma RelevantMutationInvalidatesCache(c: ComputedCache, s: ProxyStore, key: nat, val: int)
    requires key in c.deps
    requires !c.dirty && CacheCoherent(c, s)
    ensures var s1 := MutateTarget(s, key, val);
            InvalidateOnMutation(c, key).dirty &&
            CacheCoherent(InvalidateOnMutation(c, key), s1) &&
            !CacheCoherent(c, s1)
  {
  }

  lemma IrrelevantMutationPreservesCacheCoherence(c: ComputedCache, s: ProxyStore, key: nat, val: int)
    requires key !in c.deps
    requires CacheCoherent(c, s)
    ensures var s1 := MutateTarget(s, key, val);
            var c1 := InvalidateOnMutation(c, key);
            c1 == c && CacheCoherent(c1, s1)
  {
  }
}
