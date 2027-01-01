// React 18/19 render-commit publication, effect phase ordering, and ref lifecycle kernel.
// Contracts:
// - INV-ATOMIC: WIP renders never leak to committed tree; commit swaps atomically.
// - INV-EFFECTS: mutation -> layout cleanup -> layout setup -> optional paint -> passive cleanup -> passive setup.
// - Cleanup-before-setup ordering per fiber generation.
// - INV-REFS: balanced attach/detach pairs and unmounted fibers hold no live ref.
// - Deleted subtree cleanup follows pre-order (parent-before-child) traversal.

module ReactRenderCommit {
  datatype Phase =
    | Mutation
    | LayoutCleanup
    | LayoutSetup
    | YieldPoint
    | PassiveCleanup
    | PassiveSetup

  function PhaseRank(p: Phase): nat
  {
    match p {
      case Mutation => 0
      case LayoutCleanup => 1
      case LayoutSetup => 2
      case YieldPoint => 3
      case PassiveCleanup => 4
      case PassiveSetup => 5
    }
  }

  datatype CommitEntry = CommitEntry(commitId: nat, phase: Phase, fiberId: nat, gen: nat)

  predicate LogOrderedInCommit(log: seq<CommitEntry>, cid: nat)
  {
    forall i, j :: 0 <= i < j < |log| && log[i].commitId == cid && log[j].commitId == cid ==>
      PhaseRank(log[i].phase) <= PhaseRank(log[j].phase)
  }

  predicate LogPhaseIs(entries: seq<CommitEntry>, p: Phase)
  {
    forall i :: 0 <= i < |entries| ==> entries[i].phase == p
  }

  function MakeEntries(cid: nat, p: Phase, fibers: seq<nat>, gen: nat): seq<CommitEntry>
    decreases |fibers|
  {
    if |fibers| == 0 then []
    else [CommitEntry(cid, p, fibers[0], gen)] + MakeEntries(cid, p, fibers[1..], gen)
  }

  lemma MakeEntriesAllHavePhaseAndCommit(cid: nat, p: Phase, fibers: seq<nat>, gen: nat)
    ensures |MakeEntries(cid, p, fibers, gen)| == |fibers|
    ensures forall i :: 0 <= i < |MakeEntries(cid, p, fibers, gen)| ==>
      var e := MakeEntries(cid, p, fibers, gen)[i];
      e.commitId == cid && e.phase == p && e.fiberId == fibers[i] && e.gen == gen
    decreases |fibers|
  {
    if |fibers| > 0 {
      MakeEntriesAllHavePhaseAndCommit(cid, p, fibers[1..], gen);
    }
  }

  // YieldPoint marks the boundary at which the browser may get a paint
  // opportunity. Discrete input and synchronous flushes can run passive
  // effects before the first paint. The commit log orders effects only.
  function BuildCommitLog(
    cid: nat,
    gen: nat,
    mutated: seq<nat>,
    layoutClean: seq<nat>,
    layoutSetup: seq<nat>,
    passiveClean: seq<nat>,
    passiveSetup: seq<nat>
  ): seq<CommitEntry>
  {
    MakeEntries(cid, Mutation, mutated, gen)
    + MakeEntries(cid, LayoutCleanup, layoutClean, if gen > 0 then gen - 1 else 0)
    + MakeEntries(cid, LayoutSetup, layoutSetup, gen)
    + [CommitEntry(cid, YieldPoint, 0, gen)]
    + MakeEntries(cid, PassiveCleanup, passiveClean, if gen > 0 then gen - 1 else 0)
    + MakeEntries(cid, PassiveSetup, passiveSetup, gen)
  }

  // INV-EFFECTS: Every commit strictly orders Mutation <= LayoutCleanup <= LayoutSetup < YieldPoint < PassiveCleanup <= PassiveSetup.
  lemma BuildCommitLogPreservesPhaseOrder(
    cid: nat,
    gen: nat,
    mutated: seq<nat>,
    layoutClean: seq<nat>,
    layoutSetup: seq<nat>,
    passiveClean: seq<nat>,
    passiveSetup: seq<nat>
  )
    ensures LogOrderedInCommit(
      BuildCommitLog(cid, gen, mutated, layoutClean, layoutSetup, passiveClean, passiveSetup),
      cid
    )
  {
    var prevGen := if gen > 0 then gen - 1 else 0;
    MakeEntriesAllHavePhaseAndCommit(cid, Mutation, mutated, gen);
    MakeEntriesAllHavePhaseAndCommit(cid, LayoutCleanup, layoutClean, prevGen);
    MakeEntriesAllHavePhaseAndCommit(cid, LayoutSetup, layoutSetup, gen);
    MakeEntriesAllHavePhaseAndCommit(cid, PassiveCleanup, passiveClean, prevGen);
    MakeEntriesAllHavePhaseAndCommit(cid, PassiveSetup, passiveSetup, gen);
  }

  lemma BuildCommitLogAllInCommit(
    cid: nat,
    gen: nat,
    mutated: seq<nat>,
    layoutClean: seq<nat>,
    layoutSetup: seq<nat>,
    passiveClean: seq<nat>,
    passiveSetup: seq<nat>
  )
    ensures var log := BuildCommitLog(cid, gen, mutated, layoutClean, layoutSetup, passiveClean, passiveSetup);
      forall k :: 0 <= k < |log| ==> log[k].commitId == cid
  {
    var prevGen := if gen > 0 then gen - 1 else 0;
    MakeEntriesAllHavePhaseAndCommit(cid, Mutation, mutated, gen);
    MakeEntriesAllHavePhaseAndCommit(cid, LayoutCleanup, layoutClean, prevGen);
    MakeEntriesAllHavePhaseAndCommit(cid, LayoutSetup, layoutSetup, gen);
    MakeEntriesAllHavePhaseAndCommit(cid, PassiveCleanup, passiveClean, prevGen);
    MakeEntriesAllHavePhaseAndCommit(cid, PassiveSetup, passiveSetup, gen);
  }

  // Cleanup-before-setup: for any fiber appearing in both cleanup and setup, cleanup strictly precedes setup.
  lemma CleanupStrictlyBeforeSetup(
    cid: nat,
    gen: nat,
    mutated: seq<nat>,
    layoutClean: seq<nat>,
    layoutSetup: seq<nat>,
    passiveClean: seq<nat>,
    passiveSetup: seq<nat>,
    i: nat,
    j: nat
  )
    requires var log := BuildCommitLog(cid, gen, mutated, layoutClean, layoutSetup, passiveClean, passiveSetup);
      i < |log| && j < |log| &&
      log[i].fiberId == log[j].fiberId &&
      ((log[i].phase == LayoutSetup && log[j].phase == LayoutCleanup) ||
       (log[i].phase == PassiveSetup && log[j].phase == PassiveCleanup))
    ensures j < i
  {
    BuildCommitLogPreservesPhaseOrder(cid, gen, mutated, layoutClean, layoutSetup, passiveClean, passiveSetup);
    BuildCommitLogAllInCommit(cid, gen, mutated, layoutClean, layoutSetup, passiveClean, passiveSetup);
    var log := BuildCommitLog(cid, gen, mutated, layoutClean, layoutSetup, passiveClean, passiveSetup);
    if i <= j {
      assert log[i].commitId == cid && log[j].commitId == cid;
      assert log[i].phase != log[j].phase;
      assert i < j;
      assert PhaseRank(log[i].phase) <= PhaseRank(log[j].phase);
    }
  }

  // Atomic commit publication (INV-ATOMIC).
  datatype TreeState = TreeState(
    committedVersion: nat,
    published: map<nat, nat>, // nodeId -> version written at commit time
    wipVersion: nat,
    wip: map<nat, nat>,
    rendering: bool
  )

  predicate AllAtVersion(m: map<nat, nat>, v: nat)
  {
    forall k :: k in m ==> m[k] == v
  }

  predicate AtomicTreeInvariant(s: TreeState)
  {
    AllAtVersion(s.published, s.committedVersion) &&
    (s.rendering ==> s.wipVersion == s.committedVersion + 1)
  }

  function BeginRender(s: TreeState): TreeState
  {
    s.(wipVersion := s.committedVersion + 1, wip := s.published, rendering := true)
  }

  function WriteWipNode(s: TreeState, nodeId: nat): TreeState
    requires s.rendering
  {
    s.(wip := s.wip[nodeId := s.wipVersion])
  }

  function AbortRender(s: TreeState): TreeState
  {
    s.(wipVersion := s.committedVersion, wip := s.published, rendering := false)
  }

  function PublishWip(s: TreeState, allNodes: set<nat>): TreeState
    requires s.rendering
    requires forall k :: k in s.wip ==> s.wip[k] == s.wipVersion
    requires allNodes == s.wip.Keys
  {
    TreeState(s.wipVersion, s.wip, s.wipVersion, s.wip, false)
  }

  // INV-ATOMIC: WIP mutations and aborts never modify the committed published tree.
  lemma RenderAndAbortNeverLeakWip(s: TreeState, nodes: seq<nat>)
    requires AtomicTreeInvariant(s)
    ensures var after := ApplyWipWrites(BeginRender(s), nodes);
      after.published == s.published &&
      AbortRender(after).published == s.published &&
      AtomicTreeInvariant(AbortRender(after))
    decreases |nodes|
  {
    var after := ApplyWipWrites(BeginRender(s), nodes);
    ApplyWipWritesPreservesPublished(BeginRender(s), nodes);
    assert after.published == s.published;
  }

  function ApplyWipWrites(s: TreeState, nodes: seq<nat>): TreeState
    requires s.rendering
    decreases |nodes|
  {
    if |nodes| == 0 then s
    else ApplyWipWrites(WriteWipNode(s, nodes[0]), nodes[1..])
  }

  lemma ApplyWipWritesPreservesPublished(s: TreeState, nodes: seq<nat>)
    requires s.rendering
    ensures ApplyWipWrites(s, nodes).published == s.published
    ensures ApplyWipWrites(s, nodes).committedVersion == s.committedVersion
    ensures ApplyWipWrites(s, nodes).wipVersion == s.wipVersion
    ensures ApplyWipWrites(s, nodes).rendering
    decreases |nodes|
  {
    if |nodes| > 0 {
      ApplyWipWritesPreservesPublished(WriteWipNode(s, nodes[0]), nodes[1..]);
    }
  }

  lemma AtomicPublishTransitionsAllNodes(s: TreeState)
    requires AtomicTreeInvariant(s)
    requires s.rendering
    requires AllAtVersion(s.wip, s.wipVersion)
    ensures var next := PublishWip(s, s.wip.Keys);
      AtomicTreeInvariant(next) &&
      next.committedVersion == s.committedVersion + 1 &&
      AllAtVersion(next.published, s.committedVersion + 1)
  {
  }

  // INV-REFS: Paired attach/detach ref lifecycle.
  datatype RefTracker = RefTracker(
    mounted: set<nat>,
    attached: map<nat, nat>, // fiberId -> ref gen
    attachCount: nat,
    detachCount: nat
  )

  predicate RefInvariant(t: RefTracker)
  {
    (forall f :: f in t.attached ==> f in t.mounted) &&
    t.attachCount == t.detachCount + |t.attached|
  }

  function MountAndAttach(t: RefTracker, f: nat, gen: nat): RefTracker
    requires f !in t.mounted
    requires f !in t.attached
  {
    RefTracker(t.mounted + {f}, t.attached[f := gen], t.attachCount + 1, t.detachCount)
  }

  function DetachAndUnmount(t: RefTracker, f: nat): RefTracker
    requires f in t.attached
  {
    RefTracker(t.mounted - {f}, t.attached - {f}, t.attachCount, t.detachCount + 1)
  }

  function SwapRef(t: RefTracker, f: nat, newGen: nat): RefTracker
    requires f in t.mounted
    requires f in t.attached
  {
    // Detach previous ref before attaching new ref keeps pair counts balanced.
    RefTracker(t.mounted, (t.attached - {f})[f := newGen], t.attachCount + 1, t.detachCount + 1)
  }

  lemma RefOperationsPreserveBalance(t: RefTracker, f: nat, g: nat)
    requires RefInvariant(t)
    ensures (f !in t.mounted && f !in t.attached) ==> RefInvariant(MountAndAttach(t, f, g))
    ensures (f in t.attached) ==> RefInvariant(DetachAndUnmount(t, f)) && f !in DetachAndUnmount(t, f).attached
    ensures (f in t.mounted && f in t.attached) ==> RefInvariant(SwapRef(t, f, g))
  {
    if f in t.attached {
      var m := t.attached - {f};
      assert |m| == |t.attached| - 1;
    }
    if f in t.mounted && f in t.attached {
      var m := t.attached - {f};
      assert |m| == |t.attached| - 1;
      assert f !in m;
      assert |m[f := g]| == |m| + 1;
    }
  }

  // Deleted subtree cleanup order: parent-before-child (pre-order) vs live mount setup (post-order).
  datatype FiberNode = FiberNode(id: nat, children: seq<FiberNode>)

  function PreOrder(n: FiberNode): seq<nat>
    decreases n
  {
    [n.id] + PreOrderList(n.children)
  }

  function PreOrderList(cs: seq<FiberNode>): seq<nat>
    decreases cs
  {
    if |cs| == 0 then []
    else PreOrder(cs[0]) + PreOrderList(cs[1..])
  }

  function PostOrder(n: FiberNode): seq<nat>
    decreases n
  {
    PostOrderList(n.children) + [n.id]
  }

  function PostOrderList(cs: seq<FiberNode>): seq<nat>
    decreases cs
  {
    if |cs| == 0 then []
    else PostOrder(cs[0]) + PostOrderList(cs[1..])
  }

  lemma DeletedSubtreeParentCleanedFirst(root: FiberNode)
    ensures |PreOrder(root)| >= 1 && PreOrder(root)[0] == root.id
    ensures |PostOrder(root)| >= 1 && PostOrder(root)[|PostOrder(root)| - 1] == root.id
  {
  }

  lemma PreOrderContainsEveryChildAfterRoot(parent: FiberNode, idx: nat)
    requires idx < |parent.children|
    ensures exists k :: 0 < k < |PreOrder(parent)| && PreOrder(parent)[k] == parent.children[idx].id
  {
    PreOrderListContainsChild(parent.children, idx);
    var k :| 0 <= k < |PreOrderList(parent.children)| && PreOrderList(parent.children)[k] == parent.children[idx].id;
    assert PreOrder(parent)[k + 1] == parent.children[idx].id;
  }

  lemma PreOrderListContainsChild(cs: seq<FiberNode>, idx: nat)
    requires idx < |cs|
    ensures exists k :: 0 <= k < |PreOrderList(cs)| && PreOrderList(cs)[k] == cs[idx].id
    decreases cs
  {
    if idx == 0 {
      assert PreOrder(cs[0])[0] == cs[0].id;
      assert PreOrderList(cs)[0] == cs[0].id;
    } else {
      PreOrderListContainsChild(cs[1..], idx - 1);
      var k :| 0 <= k < |PreOrderList(cs[1..])| && PreOrderList(cs[1..])[k] == cs[idx].id;
      var offset := |PreOrder(cs[0])|;
      assert PreOrderList(cs)[offset + k] == cs[idx].id;
    }
  }

  datatype PaintSchedule = InterveningPaint | SynchronousEffects
  datatype PaintOrder = BeforePassive | AfterPassive
  function FirstPaint(policy: PaintSchedule): PaintOrder
  {
    if policy.InterveningPaint? then BeforePassive else AfterPassive
  }

  // Initial commit. Track one concrete receiver/slot at a time.
  // Ordinals break ties inside the same phase (e.g. descendant layouts).
  datatype Access = Inspect(at: nat) | Publish | Clear
  datatype Cell = Cell(present: bool, sampled: bool, available: bool, rank: nat, ordered: bool)
  function Advance(cell: Cell, target: nat, phaseRank: nat, event: Access): Cell
  {
    var inOrder := cell.ordered && cell.rank <= phaseRank;
    match event {
      case Inspect(at) =>
        if at == target then Cell(cell.present, true, cell.present, phaseRank, inOrder)
        else cell.(rank := phaseRank, ordered := inOrder)
      case Publish => cell.(present := true, rank := phaseRank, ordered := inOrder)
      case Clear => cell.(present := false, rank := phaseRank, ordered := inOrder)
    }
  }

  predicate PublishedByRead(cell: Cell)
  {
    cell.ordered && cell.sampled && cell.available
  }

  predicate ObservedAbsent(cell: Cell)
  {
    cell.ordered && cell.sampled && !cell.available
  }

  lemma PresenceBeforePublication(target: nat, r: nat, w: nat)
    requires r <= w
    ensures var init := Cell(false,false,false,0,true);
      var read := Advance(init,target,r,Inspect(target));
      ObservedAbsent(Advance(read,target,w,Publish))
  {
  }

  lemma LatePublication(target: nat, r: nat, w: nat)
    requires r <= w
    ensures var init := Cell(false,false,false,0,true);
      var read := Advance(init,target,r,Inspect(target));
      !PublishedByRead(Advance(read,target,w,Publish))
  {
  }

  lemma TimelyPublication(target: nat, r: nat, w: nat)
    requires w <= r
    ensures var init := Cell(false,false,false,0,true);
      var published := Advance(init,target,w,Publish);
      PublishedByRead(Advance(published,target,r,Inspect(target)))
  {
  }

  datatype WorkFrame = IdleFrame | Rendering | Committing | EffectCleanup
  predicate FlushAllowed(frame: WorkFrame)
  {
    frame == IdleFrame
  }

  datatype Returned = VoidResult | CallbackResult | ObjectResult | ScalarResult | PromiseResult
  predicate ValidRefReturn(result: Returned)
  {
    result.VoidResult? || result.CallbackResult?
  }

  datatype Completion = Normal | Exceptional | Suspended
  predicate CompletesOnUnmount(exit: Completion)
  {
    exit.Normal?
  }

  // Each generation starts with the object or imperative handle assigned
  // at mount. Only reads of the original address depend on detachment.
  datatype Binding = Binding(address: nat, generation: nat, detached: bool, stable: bool)
  datatype RefEvent = DetachAt(address: nat) | InspectAt(cell: nat, identity: nat)
  function Sample(binding: Binding, event: RefEvent): Binding
  {
    match event {
      case DetachAt(address) =>
        if address == binding.address then binding.(detached := true) else binding
      case InspectAt(cell, identity) =>
        if cell == binding.address && binding.detached && identity != binding.generation
        then binding.(stable := false) else binding
    }
  }

  lemma CapturedReadSurvivesDetach(slot: nat, local: nat, mounted: nat)
    requires local != slot
    ensures var live := Binding(slot,mounted,false,true);
      var detached := Sample(live,DetachAt(slot));
      Sample(detached,InspectAt(local,mounted)).stable
    ensures var live := Binding(slot,mounted,false,true);
      var detached := Sample(live,DetachAt(slot));
      forall v :: v >= 0 && v != mounted ==> !Sample(detached,InspectAt(slot,v)).stable
  {
  }

  datatype Dependencies = AlwaysRun | EqualDependencies | ChangedDependencies
  function NextHandle(previous: nat, replacement: nat, deps: Dependencies): nat
  {
    if deps.EqualDependencies? then previous else replacement
  }

  predicate HandleStable(previous: nat, replacement: nat, deps: Dependencies)
  {
    deps.ChangedDependencies? || previous == NextHandle(previous, replacement, deps)
  }
}
