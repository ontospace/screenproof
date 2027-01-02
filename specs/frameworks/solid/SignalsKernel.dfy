// SolidJS fine-grained reactive owner and tracking graph formal kernel.
// Unbounded inductive proofs over arbitrary owner trees, memo DAGs, batch depths,
// prop update sequences, and dependency graphs.
// Contracts:
// 1. Recursive Owner hierarchy tree disposal & post-await Owner loss leak.
// 2. batch() deferred flush & arbitrary glitch-free diamond memo DAG coherence + memo purity.
// 3. Props proxy vs destructured snapshot over arbitrary updates & untrack() SCC cycle removal.

module SolidSignalsKernel {
  // ---- 1. Recursive Owner hierarchy tree & async Owner loss ----

  datatype OwnerRef = None | Some(id: nat)

  datatype OwnerTree = OwnerNode(
    id: nat,
    cleanups: nat,
    disposed: bool,
    children: seq<OwnerTree>
  )

  predicate UniqueNatSeq(xs: seq<nat>)
  {
    forall i, j :: 0 <= i < j < |xs| ==> xs[i] != xs[j]
  }

  function TotalCleanups(t: OwnerTree): nat
    decreases t
  {
    t.cleanups + TotalCleanupsList(t.children)
  }

  function TotalCleanupsList(cs: seq<OwnerTree>): nat
    decreases cs
  {
    if |cs| == 0 then 0
    else TotalCleanups(cs[0]) + TotalCleanupsList(cs[1..])
  }

  predicate AllDisposed(t: OwnerTree)
    decreases t
  {
    t.disposed && AllDisposedList(t.children)
  }

  predicate AllDisposedList(cs: seq<OwnerTree>)
    decreases cs
  {
    if |cs| == 0 then true
    else AllDisposed(cs[0]) && AllDisposedList(cs[1..])
  }

  function DisposeTree(t: OwnerTree): (OwnerTree, nat)
    decreases t
  {
    var (kids, childRan) := DisposeList(t.children);
    var selfRan := if t.disposed then 0 else t.cleanups;
    (OwnerNode(t.id, 0, true, kids), selfRan + childRan)
  }

  function DisposeList(cs: seq<OwnerTree>): (seq<OwnerTree>, nat)
    decreases cs
  {
    if |cs| == 0 then ([], 0)
    else
      var (h, hRan) := DisposeTree(cs[0]);
      var (rest, rRan) := DisposeList(cs[1..]);
      ([h] + rest, hRan + rRan)
  }

  predicate AllLiveOrClean(t: OwnerTree)
    decreases t
  {
    (!t.disposed || t.cleanups == 0) && AllLiveOrCleanList(t.children)
  }

  predicate AllLiveOrCleanList(cs: seq<OwnerTree>)
    decreases cs
  {
    if |cs| == 0 then true
    else AllLiveOrClean(cs[0]) && AllLiveOrCleanList(cs[1..])
  }

  lemma DisposeTreeFullCascade(t: OwnerTree)
    ensures var (out, ran) := DisposeTree(t);
      AllDisposed(out) && TotalCleanups(out) == 0 && (AllLiveOrClean(t) ==> ran == TotalCleanups(t))
    decreases t
  {
    DisposeListCascades(t.children);
  }

  lemma DisposeListCascades(cs: seq<OwnerTree>)
    ensures var (out, ran) := DisposeList(cs);
      |out| == |cs| && AllDisposedList(out) && TotalCleanupsList(out) == 0 && (AllLiveOrCleanList(cs) ==> ran == TotalCleanupsList(cs))
    decreases cs
  {
    if |cs| > 0 {
      DisposeTreeFullCascade(cs[0]);
      DisposeListCascades(cs[1..]);
    }
  }

  datatype OwnerEnv = OwnerEnv(
    root: OwnerTree,
    currentOwner: OwnerRef,
    leakedCleanups: nat,
    orphanedReads: nat
  )

  function RegisterCleanup(env: OwnerEnv): OwnerEnv
  {
    match env.currentOwner {
      case None =>
        OwnerEnv(env.root, None, env.leakedCleanups + 1, env.orphanedReads)
      case Some(_) =>
        if !env.root.disposed then
          var r := env.root;
          OwnerEnv(OwnerNode(r.id, r.cleanups + 1, false, r.children), env.currentOwner, env.leakedCleanups, env.orphanedReads)
        else
          OwnerEnv(env.root, env.currentOwner, env.leakedCleanups + 1, env.orphanedReads)
    }
  }

  function EnterAwait(env: OwnerEnv): OwnerEnv
  {
    OwnerEnv(env.root, None, env.leakedCleanups, env.orphanedReads)
  }

  function ReadSignalInEnv(env: OwnerEnv): OwnerEnv
  {
    match env.currentOwner {
      case None => OwnerEnv(env.root, None, env.leakedCleanups, env.orphanedReads + 1)
      case Some(_) =>
        if !env.root.disposed then env
        else OwnerEnv(env.root, env.currentOwner, env.leakedCleanups, env.orphanedReads + 1)
    }
  }

  lemma PreAwaitCleanupAttachesWithoutLeak(env: OwnerEnv, id: nat)
    requires env.currentOwner == Some(id)
    requires !env.root.disposed
    requires AllLiveOrClean(env.root)
    requires env.leakedCleanups == 0
    ensures var env1 := RegisterCleanup(env);
      env1.leakedCleanups == 0 &&
      env1.root.cleanups == env.root.cleanups + 1 &&
      DisposeTree(env1.root).1 == TotalCleanups(env1.root)
  {
    var env1 := RegisterCleanup(env);
    DisposeTreeFullCascade(env1.root);
  }

  lemma PostAwaitCleanupAndReadLeak(env: OwnerEnv)
    requires env.leakedCleanups == 0 && env.orphanedReads == 0
    ensures var post := EnterAwait(env);
      post.currentOwner == None &&
      RegisterCleanup(post).leakedCleanups == 1 &&
      RegisterCleanup(post).root == env.root &&
      ReadSignalInEnv(post).orphanedReads == 1
  {
  }

  // ---- 2. Arbitrary glitch-free memo DAG, memo purity & batch() deferred flush ----

  datatype DagOp = SumOp | ProdOp | SubOp

  datatype DagNode =
    | SigNode
    | MemoNode(op: DagOp, deps: seq<nat>)

  function FoldSum(vals: map<nat, int>, deps: seq<nat>): int
    requires forall i :: 0 <= i < |deps| ==> deps[i] in vals
    decreases |deps|
  {
    if |deps| == 0 then 0
    else vals[deps[0]] + FoldSum(vals, deps[1..])
  }

  function FoldProd(vals: map<nat, int>, deps: seq<nat>): int
    requires forall i :: 0 <= i < |deps| ==> deps[i] in vals
    decreases |deps|
  {
    if |deps| == 0 then 1
    else vals[deps[0]] * FoldProd(vals, deps[1..])
  }

  function ApplyDagOp(op: DagOp, vals: map<nat, int>, deps: seq<nat>): int
    requires forall i :: 0 <= i < |deps| ==> deps[i] in vals
  {
    match op {
      case SumOp => FoldSum(vals, deps)
      case ProdOp => FoldProd(vals, deps)
      case SubOp => if |deps| >= 2 then vals[deps[0]] - vals[deps[1]] else if |deps| == 1 then -vals[deps[0]] else 0
    }
  }

  lemma FoldSumFrame(v1: map<nat, int>, v2: map<nat, int>, deps: seq<nat>)
    requires forall i :: 0 <= i < |deps| ==> deps[i] in v1 && deps[i] in v2 && v1[deps[i]] == v2[deps[i]]
    ensures FoldSum(v1, deps) == FoldSum(v2, deps)
    decreases |deps|
  {
    if |deps| > 0 {
      FoldSumFrame(v1, v2, deps[1..]);
    }
  }

  lemma FoldProdFrame(v1: map<nat, int>, v2: map<nat, int>, deps: seq<nat>)
    requires forall i :: 0 <= i < |deps| ==> deps[i] in v1 && deps[i] in v2 && v1[deps[i]] == v2[deps[i]]
    ensures FoldProd(v1, deps) == FoldProd(v2, deps)
    decreases |deps|
  {
    if |deps| > 0 {
      FoldProdFrame(v1, v2, deps[1..]);
    }
  }

  lemma ApplyDagOpFrame(op: DagOp, v1: map<nat, int>, v2: map<nat, int>, deps: seq<nat>)
    requires forall i :: 0 <= i < |deps| ==> deps[i] in v1 && deps[i] in v2 && v1[deps[i]] == v2[deps[i]]
    ensures ApplyDagOp(op, v1, deps) == ApplyDagOp(op, v2, deps)
  {
    match op {
      case SumOp => FoldSumFrame(v1, v2, deps);
      case ProdOp => FoldProdFrame(v1, v2, deps);
      case SubOp =>
    }
  }

  predicate NodesCoherent(nodes: map<nat, DagNode>, sigs: map<nat, int>, vals: map<nat, int>, ids: set<nat>)
  {
    (forall id :: id in ids ==> id in nodes && id in vals) &&
    (forall id :: id in ids && nodes[id].SigNode? ==> id in sigs && vals[id] == sigs[id]) &&
    (forall id :: id in ids && nodes[id].MemoNode? ==>
      (forall i :: 0 <= i < |nodes[id].deps| ==> nodes[id].deps[i] in vals) &&
      vals[id] == ApplyDagOp(nodes[id].op, vals, nodes[id].deps))
  }

  predicate TopoOrderValid(nodes: map<nat, DagNode>, sigs: map<nat, int>, vals: map<nat, int>, order: seq<nat>)
  {
    UniqueNatSeq(order) &&
    (forall i :: 0 <= i < |order| ==>
      var id := order[i];
      id in nodes &&
      (nodes[id].SigNode? ==> id in sigs) &&
      (nodes[id].MemoNode? ==>
        forall k :: 0 <= k < |nodes[id].deps| ==>
          var dep := nodes[id].deps[k];
          dep in vals || exists j :: 0 <= j < i && order[j] == dep))
  }

  function EvalOrder(nodes: map<nat, DagNode>, sigs: map<nat, int>, vals: map<nat, int>, order: seq<nat>): map<nat, int>
    requires TopoOrderValid(nodes, sigs, vals, order)
    decreases |order|
  {
    if |order| == 0 then vals
    else if nodes[order[0]].SigNode? then
      EvalOrder(nodes, sigs, vals[order[0] := sigs[order[0]]], order[1..])
    else
      EvalOrder(nodes, sigs, vals[order[0] := ApplyDagOp(nodes[order[0]].op, vals, nodes[order[0]].deps)], order[1..])
  }

  lemma EvalOrderPreservesCoherence(nodes: map<nat, DagNode>, sigs: map<nat, int>, vals: map<nat, int>, done: set<nat>, order: seq<nat>)
    requires TopoOrderValid(nodes, sigs, vals, order)
    requires NodesCoherent(nodes, sigs, vals, done)
    requires forall i :: 0 <= i < |order| ==> order[i] !in done && order[i] !in vals
    requires forall id, k :: id in done && nodes[id].MemoNode? && 0 <= k < |nodes[id].deps| ==> nodes[id].deps[k] in done || nodes[id].deps[k] in vals
    ensures var out := EvalOrder(nodes, sigs, vals, order);
      var all := done + (set i | 0 <= i < |order| :: order[i]);
      NodesCoherent(nodes, sigs, out, all) &&
      (forall k :: k in done ==> out[k] == vals[k])
    decreases |order|
  {
    if |order| > 0 {
      var id := order[0];
      var nextVal := if nodes[id].SigNode? then sigs[id] else ApplyDagOp(nodes[id].op, vals, nodes[id].deps);
      var vals1 := vals[id := nextVal];
      var done1 := done + {id};

      assert NodesCoherent(nodes, sigs, vals1, done1) by {
        forall d | d in done1 && nodes[d].MemoNode?
          ensures (forall k :: 0 <= k < |nodes[d].deps| ==> nodes[d].deps[k] in vals1) &&
                  vals1[d] == ApplyDagOp(nodes[d].op, vals1, nodes[d].deps)
        {
          if d == id {
            forall k | 0 <= k < |nodes[id].deps|
              ensures nodes[id].deps[k] in vals && nodes[id].deps[k] in vals1 && vals[nodes[id].deps[k]] == vals1[nodes[id].deps[k]]
            {
              assert nodes[id].deps[k] in vals;
              assert nodes[id].deps[k] != id;
            }
            ApplyDagOpFrame(nodes[id].op, vals, vals1, nodes[id].deps);
          } else {
            forall k | 0 <= k < |nodes[d].deps|
              ensures nodes[d].deps[k] in vals && vals[nodes[d].deps[k]] == vals1[nodes[d].deps[k]]
            {
              assert nodes[d].deps[k] != id;
            }
            ApplyDagOpFrame(nodes[d].op, vals, vals1, nodes[d].deps);
          }
        }
      }

      assert TopoOrderValid(nodes, sigs, vals1, order[1..]) by {
        forall i | 0 <= i < |order[1..]|
          ensures order[1..][i] in nodes &&
            (nodes[order[1..][i]].SigNode? ==> order[1..][i] in sigs) &&
            (nodes[order[1..][i]].MemoNode? ==>
              forall k :: 0 <= k < |nodes[order[1..][i]].deps| ==>
                nodes[order[1..][i]].deps[k] in vals1 || exists j :: 0 <= j < i && order[1..][j] == nodes[order[1..][i]].deps[k])
        {
          var orig := i + 1;
          var cur := order[orig];
          if nodes[cur].MemoNode? {
            forall k | 0 <= k < |nodes[cur].deps|
              ensures nodes[cur].deps[k] in vals1 || exists j :: 0 <= j < i && order[1..][j] == nodes[cur].deps[k]
            {
              var dep := nodes[cur].deps[k];
              if dep in vals || dep == id {
                assert dep in vals1;
              } else {
                var j :| 0 <= j < orig && order[j] == dep;
                assert j >= 1;
                assert order[1..][j - 1] == dep;
              }
            }
          }
        }
      }

      EvalOrderPreservesCoherence(nodes, sigs, vals1, done1, order[1..]);
      SeqSetStep(done, order);
    }
  }

  lemma SeqSetStep(done: set<nat>, order: seq<nat>)
    requires |order| > 0
    ensures done + (set i | 0 <= i < |order| :: order[i]) == (done + {order[0]}) + (set i | 0 <= i < |order[1..]| :: order[1..][i])
  {
    var lhs := done + (set i | 0 <= i < |order| :: order[i]);
    var rhs := (done + {order[0]}) + (set i | 0 <= i < |order[1..]| :: order[1..][i]);
    forall x {:trigger x in lhs} | x in lhs
      ensures x in rhs
    {
      if x in done || x == order[0] {
      } else {
        var i :| 0 <= i < |order| && order[i] == x;
        assert i >= 1 && order[1..][i - 1] == x;
      }
    }
    forall x {:trigger x in rhs} | x in rhs
      ensures x in lhs
    {
      if x in done {
      } else if x == order[0] {
        assert order[0] == x;
      } else {
        var i :| 0 <= i < |order[1..]| && order[1..][i] == x;
        assert order[i + 1] == x;
      }
    }
  }

  // batch() deferred flush state.
  datatype BatchState = BatchState(
    depth: nat,
    sigs: map<nat, int>,
    values: map<nat, int>,
    observedLog: seq<map<nat, int>>,
    dirty: bool
  )

  predicate ValidDag(nodes: map<nat, DagNode>, order: seq<nat>)
  {
    UniqueNatSeq(order) &&
    (set i | 0 <= i < |order| :: order[i]) == nodes.Keys &&
    (forall i :: 0 <= i < |order| ==>
      var id := order[i];
      id in nodes &&
      (nodes[id].MemoNode? ==>
        forall k :: 0 <= k < |nodes[id].deps| ==>
          exists j :: 0 <= j < i && order[j] == nodes[id].deps[k]))
  }

  function FlushDag(nodes: map<nat, DagNode>, order: seq<nat>, sigs: map<nat, int>): map<nat, int>
    requires ValidDag(nodes, order)
    requires forall id :: id in nodes && nodes[id].SigNode? ==> id in sigs
  {
    EvalOrder(nodes, sigs, map[], order)
  }

  lemma FlushDagCoherent(nodes: map<nat, DagNode>, order: seq<nat>, sigs: map<nat, int>)
    requires ValidDag(nodes, order)
    requires forall id :: id in nodes && nodes[id].SigNode? ==> id in sigs
    ensures NodesCoherent(nodes, sigs, FlushDag(nodes, order, sigs), nodes.Keys)
  {
    EvalOrderPreservesCoherence(nodes, sigs, map[], {}, order);
  }

  function BeginBatch(s: BatchState): BatchState
  {
    BatchState(s.depth + 1, s.sigs, s.values, s.observedLog, s.dirty)
  }

  function WriteSignalBatched(nodes: map<nat, DagNode>, order: seq<nat>, s: BatchState, sigId: nat, v: int): BatchState
    requires ValidDag(nodes, order)
    requires forall id :: id in nodes && nodes[id].SigNode? ==> id in s.sigs
  {
    var sigs1 := s.sigs[sigId := v];
    if s.depth > 0 then
      BatchState(s.depth, sigs1, s.values, s.observedLog, true)
    else
      var flushed := FlushDag(nodes, order, sigs1);
      BatchState(0, sigs1, flushed, s.observedLog + [flushed], false)
  }

  function EndBatch(nodes: map<nat, DagNode>, order: seq<nat>, s: BatchState): BatchState
    requires ValidDag(nodes, order)
    requires forall id :: id in nodes && nodes[id].SigNode? ==> id in s.sigs
  {
    if s.depth == 0 then s
    else if s.depth > 1 then
      BatchState(s.depth - 1, s.sigs, s.values, s.observedLog, s.dirty)
    else if s.dirty then
      var flushed := FlushDag(nodes, order, s.sigs);
      BatchState(0, s.sigs, flushed, s.observedLog + [flushed], false)
    else
      BatchState(0, s.sigs, s.values, s.observedLog, false)
  }

  datatype SigWrite = SigWrite(sigId: nat, val: int)

  function ApplyBatchWrites(nodes: map<nat, DagNode>, order: seq<nat>, s: BatchState, ws: seq<SigWrite>): BatchState
    requires ValidDag(nodes, order)
    requires forall id :: id in nodes && nodes[id].SigNode? ==> id in s.sigs
    ensures forall id :: id in nodes && nodes[id].SigNode? ==> id in ApplyBatchWrites(nodes, order, s, ws).sigs
    decreases |ws|
  {
    if |ws| == 0 then s
    else ApplyBatchWrites(nodes, order, WriteSignalBatched(nodes, order, s, ws[0].sigId, ws[0].val), ws[1..])
  }

  lemma BatchWritesHideIntermediateStates(nodes: map<nat, DagNode>, order: seq<nat>, s: BatchState, ws: seq<SigWrite>)
    requires ValidDag(nodes, order)
    requires forall id :: id in nodes && nodes[id].SigNode? ==> id in s.sigs
    requires s.depth > 0
    ensures var after := ApplyBatchWrites(nodes, order, s, ws);
      after.depth == s.depth &&
      after.observedLog == s.observedLog &&
      (|ws| > 0 ==> after.dirty) &&
      (forall id :: id in nodes && nodes[id].SigNode? ==> id in after.sigs)
    decreases |ws|
  {
    if |ws| > 0 {
      var s1 := WriteSignalBatched(nodes, order, s, ws[0].sigId, ws[0].val);
      BatchWritesHideIntermediateStates(nodes, order, s1, ws[1..]);
    }
  }

  lemma BatchFlushEmitsSingleCoherentSnapshot(nodes: map<nat, DagNode>, order: seq<nat>, s: BatchState, ws: seq<SigWrite>)
    requires ValidDag(nodes, order)
    requires forall id :: id in nodes && nodes[id].SigNode? ==> id in s.sigs
    requires s.depth == 0 && |ws| > 0
    ensures var b := ApplyBatchWrites(nodes, order, BeginBatch(s), ws);
      var end := EndBatch(nodes, order, b);
      end.depth == 0 &&
      !end.dirty &&
      |end.observedLog| == |s.observedLog| + 1 &&
      end.observedLog[|s.observedLog|] == end.values &&
      NodesCoherent(nodes, end.sigs, end.values, nodes.Keys)
  {
    var s0 := BeginBatch(s);
    BatchWritesHideIntermediateStates(nodes, order, s0, ws);
    var b := ApplyBatchWrites(nodes, order, s0, ws);
    FlushDagCoherent(nodes, order, b.sigs);
  }

  // Memo purity guard (no signal writes during MemoEval).
  datatype EvalPhase = MemoEval | EffectRun | EventHandler
  datatype WriteOp = NoWrite | WriteSignal(sigId: int)

  predicate MemoWriteAllowed(phase: EvalPhase, op: WriteOp)
  {
    op.NoWrite? || phase != MemoEval
  }

  lemma ImpureMemoWriteBlocked(sigId: int)
    ensures !MemoWriteAllowed(MemoEval, WriteSignal(sigId))
    ensures MemoWriteAllowed(MemoEval, NoWrite)
    ensures MemoWriteAllowed(EffectRun, WriteSignal(sigId))
    ensures MemoWriteAllowed(EventHandler, WriteSignal(sigId))
  {
  }

  // ---- 3. Props proxy vs destructure & untrack() dependency edge removal ----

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

  function ApplyPropUpdates(b: LiveBinding, updates: seq<int>): LiveBinding
    decreases |updates|
  {
    if |updates| == 0 then b
    else ApplyPropUpdates(UpdateBinding(b, updates[0]), updates[1..])
  }

  lemma TrackedProxyFollowsArbitraryUpdates(initialVal: int, updates: seq<int>)
    requires |updates| > 0
    ensures ApplyPropUpdates(LiveBinding(initialVal, initialVal, true), updates).observedVal == updates[|updates| - 1]
    ensures ApplyPropUpdates(LiveBinding(initialVal, initialVal, false), updates).observedVal == initialVal
    decreases |updates|
  {
    if |updates| > 1 {
      var nextTracked := UpdateBinding(LiveBinding(initialVal, initialVal, true), updates[0]);
      var nextFrozen := UpdateBinding(LiveBinding(initialVal, initialVal, false), updates[0]);
      TrackedProxyFollowsArbitraryUpdates(updates[0], updates[1..]);
      assert nextTracked.observedVal == updates[0];
      TrackedProxyFollowsArbitraryUpdates(initialVal, updates[1..]);
      assert nextFrozen.observedVal == initialVal;
    }
  }

  lemma DestructureBreaksLiveUpdate(u: PropUpdate)
    requires u.oldVal != u.newVal
    ensures ReadPropSnapshot(u, DestructuredParam, TopLevelBody) != u.newVal
    ensures ReadPropSnapshot(u, TopLevelSignalRead, TopLevelBody) != u.newVal
    ensures ReadPropSnapshot(u, TrackedPropAccess, ReactiveTracking) == u.newVal
    ensures ReadPropSnapshot(u, TrackedSignalRead, ReactiveTracking) == u.newVal
  {
  }

  // Dependency graph with untrack() edge removal.
  datatype DepEdge = DepEdge(from: nat, to: nat, tracked: bool)

  function UntrackEdge(edges: set<DepEdge>, u: nat, v: nat): set<DepEdge>
  {
    edges - {DepEdge(u, v, true)} + {DepEdge(u, v, false)}
  }

  predicate IsActivePath(edges: set<DepEdge>, path: seq<nat>)
  {
    |path| >= 2 &&
    (forall i :: 0 <= i < |path| - 1 ==> DepEdge(path[i], path[i + 1], true) in edges)
  }

  predicate IsActiveCycle(edges: set<DepEdge>, path: seq<nat>)
  {
    IsActivePath(edges, path) && path[0] == path[|path| - 1]
  }

  predicate PathInSet(path: seq<nat>, nodes: set<nat>)
  {
    forall i :: 0 <= i < |path| ==> path[i] in nodes
  }

  lemma UntrackBreaksSelfCycle(edges: set<DepEdge>, a: nat)
    ensures !IsActiveCycle(UntrackEdge(edges, a, a), [a, a])
  {
    assert DepEdge(a, a, true) !in UntrackEdge(edges, a, a);
  }

  lemma UntrackBreaksTwoNodeScc(edges: set<DepEdge>, a: nat, b: nat, path: seq<nat>)
    requires a != b
    requires DepEdge(a, a, true) !in edges
    requires DepEdge(b, b, true) !in edges
    requires PathInSet(path, {a, b})
    ensures !IsActiveCycle(UntrackEdge(edges, a, b), path)
    ensures !IsActiveCycle(UntrackEdge(edges, b, a), path)
  {
    var g1 := UntrackEdge(edges, a, b);
    if IsActiveCycle(g1, path) {
      assert path[0] in {a, b};
      assert DepEdge(path[0], path[1], true) in g1;
      assert DepEdge(path[0], path[1], true) != DepEdge(a, b, true);
      if path[0] == a {
        assert path[1] == a;
        assert DepEdge(a, a, true) in edges;
      } else {
        assert path[0] == b;
        assert path[1] == a;
        FindStepFromAToB(g1, a, b, path, 1);
      }
    }
    var g2 := UntrackEdge(edges, b, a);
    if IsActiveCycle(g2, path) {
      if path[0] == b {
        assert path[1] == b;
        assert DepEdge(b, b, true) in edges;
      } else {
        assert path[0] == a;
        assert path[1] == b;
        FindStepFromBToA(g2, a, b, path, 1);
      }
    }
  }

  lemma FindStepFromAToB(g: set<DepEdge>, a: nat, b: nat, path: seq<nat>, idx: nat)
    requires a != b
    requires PathInSet(path, {a, b})
    requires IsActiveCycle(g, path)
    requires idx < |path|
    requires path[idx] == a
    requires path[|path| - 1] == b
    requires DepEdge(a, a, true) !in g
    requires DepEdge(a, b, true) !in g
    ensures false
    decreases |path| - idx
  {
    assert idx < |path| - 1;
    assert DepEdge(a, path[idx + 1], true) in g;
  }

  lemma FindStepFromBToA(g: set<DepEdge>, a: nat, b: nat, path: seq<nat>, idx: nat)
    requires a != b
    requires PathInSet(path, {a, b})
    requires IsActiveCycle(g, path)
    requires idx < |path|
    requires path[idx] == b
    requires path[|path| - 1] == a
    requires DepEdge(b, b, true) !in g
    requires DepEdge(b, a, true) !in g
    ensures false
    decreases |path| - idx
  {
    assert idx < |path| - 1;
    assert DepEdge(b, path[idx + 1], true) in g;
  }
}
