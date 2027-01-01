// React 18/19 concurrent update queue formal kernel.
// Unbounded inductive proofs over arbitrary queue depths, lanes, and non-commutative ops.
// Contracts: Object.is bailout identity, INV-UPDATES (no lost/duplicated updates),
// fiber rebase preservation, and render-phase state adjustment termination hazard.

module ReactUpdateQueue {
  datatype Lane = Sync | Input | Transition

  predicate IsUrgent(l: Lane)
  {
    l == Sync || l == Input
  }

  // Transition render lane processes every update; urgent lanes skip Transition updates.
  predicate LaneEnabled(renderLane: Lane, updateLane: Lane)
  {
    renderLane == Transition || IsUrgent(updateLane)
  }

  // Value domain capturing JavaScript Object.is semantics where +0 != -0 and NaN == NaN.
  datatype Value = Num(n: int) | PosZero | NegZero | NaN | Ref(id: nat)

  predicate ObjectIs(a: Value, b: Value)
  {
    match (a, b) {
      case (Num(x), Num(y)) => x == y
      case (PosZero, PosZero) => true
      case (NegZero, NegZero) => true
      case (NaN, NaN) => true
      case (Ref(x), Ref(y)) => x == y
      case _ => false
    }
  }

  // Strict JS === disagrees with Object.is on NaN and signed zero.
  predicate JsStrictEq(a: Value, b: Value)
  {
    match (a, b) {
      case (NaN, _) => false
      case (_, NaN) => false
      case (PosZero, NegZero) => true
      case (NegZero, PosZero) => true
      case _ => ObjectIs(a, b)
    }
  }

  predicate ShouldBailout(prev: Value, next: Value)
  {
    ObjectIs(prev, next)
  }

  lemma ObjectIsIsEquivalence(a: Value, b: Value, c: Value)
    ensures ObjectIs(a, a)
    ensures ObjectIs(a, b) ==> ObjectIs(b, a)
    ensures ObjectIs(a, b) && ObjectIs(b, c) ==> ObjectIs(a, c)
  {
  }

  lemma ObjectIsDistinguishesSignedZeroAndIdentifiesNaN()
    ensures !ObjectIs(PosZero, NegZero)
    ensures JsStrictEq(PosZero, NegZero)
    ensures ObjectIs(NaN, NaN)
    ensures !JsStrictEq(NaN, NaN)
  {
  }

  lemma BailoutPreservesObservableValue(prev: Value, next: Value)
    requires ShouldBailout(prev, next)
    ensures prev == next
  {
  }

  // Non-commutative update operations prove order preservation matters (not just addition).
  datatype Op = Add(delta: int) | Mul(factor: int) | Put(val: int)

  datatype Update = Update(id: nat, lane: Lane, op: Op)

  function ApplyOp(state: int, op: Op): int
  {
    match op {
      case Add(d) => state + d
      case Mul(f) => state * f
      case Put(v) => v
    }
  }

  function Replay(base: int, q: seq<Update>): int
    decreases |q|
  {
    if |q| == 0 then base
    else Replay(ApplyOp(base, q[0].op), q[1..])
  }

  lemma ReplayAppend(base: int, xs: seq<Update>, ys: seq<Update>)
    ensures Replay(base, xs + ys) == Replay(Replay(base, xs), ys)
    decreases |xs|
  {
    if |xs| == 0 {
      assert xs + ys == ys;
    } else {
      assert (xs + ys)[0] == xs[0];
      assert (xs + ys)[1..] == xs[1..] + ys;
      ReplayAppend(ApplyOp(base, xs[0].op), xs[1..], ys);
    }
  }

  function IdsOf(q: seq<Update>): seq<nat>
    decreases |q|
  {
    if |q| == 0 then []
    else [q[0].id] + IdsOf(q[1..])
  }

  predicate UniqueIds(ids: seq<nat>)
  {
    forall i, j :: 0 <= i < j < |ids| ==> ids[i] != ids[j]
  }

  lemma IdsOfAppend(xs: seq<Update>, ys: seq<Update>)
    ensures IdsOf(xs + ys) == IdsOf(xs) + IdsOf(ys)
    decreases |xs|
  {
    if |xs| == 0 {
      assert xs + ys == ys;
    } else {
      assert (xs + ys)[0] == xs[0];
      assert (xs + ys)[1..] == xs[1..] + ys;
      IdsOfAppend(xs[1..], ys);
    }
  }

  // Exact React fiber processUpdateQueue rebase split:
  // `prefix` holds contiguous enabled updates applied strictly before the first skipped update.
  // `baseQueue` holds every update starting at the first skipped update (including later urgent updates).
  datatype ProcessResult = ProcessResult(
    appliedPrefix: seq<Update>,
    newBaseState: int,
    newBaseQueue: seq<Update>,
    renderedState: int
  )

  function ProcessQueue(baseState: int, q: seq<Update>, renderLane: Lane): ProcessResult
    decreases |q|
  {
    if |q| == 0 then
      ProcessResult([], baseState, [], baseState)
    else if !LaneEnabled(renderLane, q[0].lane) then
      // First skipped update freezes baseState and retains q[0] and the entire suffix in newBaseQueue.
      ProcessResult([], baseState, q, ReplayUrgentOnly(baseState, q[1..], renderLane))
    else
      var rest := ProcessQueue(ApplyOp(baseState, q[0].op), q[1..], renderLane);
      ProcessResult([q[0]] + rest.appliedPrefix, rest.newBaseState, rest.newBaseQueue, rest.renderedState)
  }

  function ReplayUrgentOnly(base: int, q: seq<Update>, renderLane: Lane): int
    decreases |q|
  {
    if |q| == 0 then base
    else if LaneEnabled(renderLane, q[0].lane) then
      ReplayUrgentOnly(ApplyOp(base, q[0].op), q[1..], renderLane)
    else
      ReplayUrgentOnly(base, q[1..], renderLane)
  }

  lemma ReplayCons(base: int, u: Update, xs: seq<Update>)
    ensures Replay(base, [u] + xs) == Replay(ApplyOp(base, u.op), xs)
  {
    assert ([u] + xs)[0] == u;
    assert ([u] + xs)[1..] == xs;
  }

  predicate AllEnabled(renderLane: Lane, q: seq<Update>)
    decreases |q|
  {
    if |q| == 0 then true
    else LaneEnabled(renderLane, q[0].lane) && AllEnabled(renderLane, q[1..])
  }

  lemma AllEnabledIndex(renderLane: Lane, q: seq<Update>, i: nat)
    requires AllEnabled(renderLane, q)
    requires i < |q|
    ensures LaneEnabled(renderLane, q[i].lane)
    decreases |q|
  {
    if i > 0 {
      AllEnabledIndex(renderLane, q[1..], i - 1);
    }
  }

  lemma ProcessQueuePartitionCore(baseState: int, q: seq<Update>, renderLane: Lane)
    ensures ProcessQueue(baseState, q, renderLane).appliedPrefix + ProcessQueue(baseState, q, renderLane).newBaseQueue == q
    ensures Replay(baseState, ProcessQueue(baseState, q, renderLane).appliedPrefix) == ProcessQueue(baseState, q, renderLane).newBaseState
    ensures AllEnabled(renderLane, ProcessQueue(baseState, q, renderLane).appliedPrefix)
    ensures |ProcessQueue(baseState, q, renderLane).newBaseQueue| > 0 ==> !LaneEnabled(renderLane, ProcessQueue(baseState, q, renderLane).newBaseQueue[0].lane)
    decreases |q|
  {
    if |q| == 0 {
    } else if !LaneEnabled(renderLane, q[0].lane) {
      assert [] + q == q;
    } else {
      var u := q[0];
      var tail := q[1..];
      var nextBase := ApplyOp(baseState, u.op);
      ProcessQueuePartitionCore(nextBase, tail, renderLane);
      var rest := ProcessQueue(nextBase, tail, renderLane);
      assert ([u] + rest.appliedPrefix)[0] == u;
      assert ([u] + rest.appliedPrefix)[1..] == rest.appliedPrefix;
      assert ([u] + rest.appliedPrefix) + rest.newBaseQueue == [u] + (rest.appliedPrefix + rest.newBaseQueue);
      assert [u] + tail == q;
      ReplayCons(baseState, u, rest.appliedPrefix);
    }
  }

  // INV-UPDATES: No lost or duplicated updates across any urgent pass, preserving exact FIFO order.
  lemma ProcessQueuePartition(baseState: int, q: seq<Update>, renderLane: Lane)
    ensures var r := ProcessQueue(baseState, q, renderLane);
      r.appliedPrefix + r.newBaseQueue == q &&
      Replay(baseState, r.appliedPrefix) == r.newBaseState &&
      (forall i :: 0 <= i < |r.appliedPrefix| ==> LaneEnabled(renderLane, r.appliedPrefix[i].lane)) &&
      (|r.newBaseQueue| > 0 ==> !LaneEnabled(renderLane, r.newBaseQueue[0].lane))
  {
    ProcessQueuePartitionCore(baseState, q, renderLane);
    var r := ProcessQueue(baseState, q, renderLane);
    forall i | 0 <= i < |r.appliedPrefix|
      ensures LaneEnabled(renderLane, r.appliedPrefix[i].lane)
    {
      AllEnabledIndex(renderLane, r.appliedPrefix, i);
    }
  }

  // Rebase preservation: running urgent pass then deferred Transition pass equals one full Transition pass
  // even for non-commutative operations (Add, Mul, Put).
  lemma RebasePreservesFinalState(baseState: int, q: seq<Update>, urgentLane: Lane)
    ensures var urgent := ProcessQueue(baseState, q, urgentLane);
      var deferred := ProcessQueue(urgent.newBaseState, urgent.newBaseQueue, Transition);
      deferred.newBaseQueue == [] &&
      deferred.renderedState == Replay(baseState, q) &&
      deferred.newBaseState == Replay(baseState, q)
  {
    ProcessQueuePartition(baseState, q, urgentLane);
    var urgent := ProcessQueue(baseState, q, urgentLane);
    TransitionPassClearsQueue(urgent.newBaseState, urgent.newBaseQueue);
    ReplayAppend(baseState, urgent.appliedPrefix, urgent.newBaseQueue);
  }

  lemma TransitionPassClearsQueue(baseState: int, q: seq<Update>)
    ensures var r := ProcessQueue(baseState, q, Transition);
      r.appliedPrefix == q &&
      r.newBaseQueue == [] &&
      r.newBaseState == Replay(baseState, q) &&
      r.renderedState == Replay(baseState, q)
    decreases |q|
  {
    if |q| == 0 {
    } else {
      TransitionPassClearsQueue(ApplyOp(baseState, q[0].op), q[1..]);
    }
  }

  lemma NoLostOrDuplicatedUpdateIds(baseState: int, q: seq<Update>, renderLane: Lane)
    requires UniqueIds(IdsOf(q))
    ensures var r := ProcessQueue(baseState, q, renderLane);
      IdsOf(r.appliedPrefix) + IdsOf(r.newBaseQueue) == IdsOf(q) &&
      UniqueIds(IdsOf(r.appliedPrefix) + IdsOf(r.newBaseQueue))
  {
    ProcessQueuePartition(baseState, q, renderLane);
    var r := ProcessQueue(baseState, q, renderLane);
    IdsOfAppend(r.appliedPrefix, r.newBaseQueue);
  }

  // Enqueuing a fresh update with an unused ID preserves queue uniqueness and appends strictly at the tail.
  predicate FreshId(q: seq<Update>, id: nat)
  {
    forall i :: 0 <= i < |q| ==> q[i].id != id
  }

  lemma EnqueuePreservesUniqueIds(q: seq<Update>, u: Update)
    requires UniqueIds(IdsOf(q))
    requires FreshId(q, u.id)
    ensures UniqueIds(IdsOf(q + [u]))
    decreases |q|
  {
    IdsOfAppend(q, [u]);
    IdsOfLength(q);
    var ids := IdsOf(q);
    assert IdsOf([u]) == [u.id];
    assert forall i :: 0 <= i < |ids| ==> ids[i] != u.id by {
      forall i | 0 <= i < |ids|
        ensures ids[i] != u.id
      {
        IdsOfIndexMatches(q, i);
      }
    }
  }

  lemma IdsOfIndexMatches(q: seq<Update>, i: nat)
    requires i < |q|
    ensures |IdsOf(q)| == |q| && IdsOf(q)[i] == q[i].id
    decreases |q|
  {
    if i == 0 {
      IdsOfLength(q[1..]);
    } else {
      IdsOfIndexMatches(q[1..], i - 1);
      IdsOfLength(q);
    }
  }

  lemma IdsOfLength(q: seq<Update>)
    ensures |IdsOf(q)| == |q|
    decreases |q|
  {
    if |q| > 0 {
      IdsOfLength(q[1..]);
    }
  }

  // Render-phase adjustment hazard:
  // Guarded adjustment converging toward target terminates at bailout; unguarded increment never bails out.
  function GuardedAdjust(current: int, target: int): int
  {
    if current == target then current
    else if current < target then current + 1
    else current - 1
  }

  function IterGuarded(current: int, target: int, steps: nat): int
    decreases steps
  {
    if steps == 0 then current
    else IterGuarded(GuardedAdjust(current, target), target, steps - 1)
  }

  lemma GuardedRenderAdjustmentTerminates(current: int, target: int)
    ensures var d := if current <= target then (target - current) else (current - target);
      IterGuarded(current, target, d) == target &&
      ShouldBailout(Num(IterGuarded(current, target, d)), Num(GuardedAdjust(IterGuarded(current, target, d), target)))
    decreases if current <= target then target - current else current - target
  {
    if current == target {
    } else {
      GuardedRenderAdjustmentTerminates(GuardedAdjust(current, target), target);
    }
  }

  function UnguardedStep(s0: int, steps: nat): int
    decreases steps
  {
    if steps == 0 then s0
    else UnguardedStep(s0, steps - 1) + 1
  }

  lemma UnguardedRenderAdjustmentNeverBailsOut(s0: int, k: nat)
    ensures !ShouldBailout(Num(UnguardedStep(s0, k)), Num(UnguardedStep(s0, k + 1)))
  {
    assert UnguardedStep(s0, k + 1) == UnguardedStep(s0, k) + 1;
  }

  // A reducer may write through any alias. An address is a receiver and
  // property in the input heap. Absence is different from own undefined.
  datatype HeapEntry = Absent | Own(value: nat)
  datatype Edit = WriteCell(address: nat, content: HeapEntry)

  function EditStep(memory: map<nat, HeapEntry>, e: Edit): map<nat, HeapEntry>
  {
    memory[e.address := e.content]
  }

  function ApplyEdits(memory: map<nat, HeapEntry>, log: seq<Edit>): map<nat, HeapEntry>
    decreases |log|
  {
    if |log| == 0 then memory
    else ApplyEdits(EditStep(memory, log[0]), log[1..])
  }

  predicate StateConsistent(previous: Value, returned: Value, initial: map<nat, HeapEntry>, result: map<nat, HeapEntry>)
  {
    ShouldBailout(previous, returned) ==> result == initial
  }

  predicate BailoutPreservesState(previous: Value, returned: Value, heap: map<nat, HeapEntry>, log: seq<Edit>)
  {
    StateConsistent(previous, returned, heap, ApplyEdits(heap, log))
  }

  // A shape is an ordered traversal of the state graph. Its entries name
  // fields, scalar domains, array slots and alias targets, never scalar values.
  datatype ReducerExit = ReducerExit(
    nextShape: seq<nat>, prior: Value, returned: Value,
    before: map<nat, HeapEntry>, after: map<nat, HeapEntry>)

  predicate InductiveExit(shape: seq<nat>, e: ReducerExit)
  {
    e.nextShape == shape && StateConsistent(e.prior, e.returned, e.before, e.after)
  }

  predicate ConsistentHistory(shape: seq<nat>, path: seq<ReducerExit>)
    decreases |path|
  {
    |path| == 0 ||
      (StateConsistent(path[0].prior, path[0].returned, path[0].before, path[0].after) &&
       path[0].nextShape == shape && ConsistentHistory(path[0].nextShape, path[1..]))
  }

  lemma AllActionPrefixes(shape: seq<nat>, path: seq<ReducerExit>)
    requires forall i :: 0 <= i < |path| ==> InductiveExit(shape, path[i])
    ensures ConsistentHistory(shape, path)
    decreases |path|
  {
    if |path| > 0 {
      assert InductiveExit(shape, path[0]);
      forall i | 0 <= i < |path|-1
        ensures InductiveExit(shape, path[1..][i])
      {
        assert path[1..][i] == path[i+1];
      }
      AllActionPrefixes(shape, path[1..]);
    }
  }

  lemma RestoreInputCell(state: Value, heap: map<nat, HeapEntry>, slot: nat, temp: HeapEntry)
    requires slot in heap
    ensures BailoutPreservesState(state, state, heap, [WriteCell(slot, temp), WriteCell(slot, heap[slot])])
  {
    var updated := heap[slot := temp][slot := heap[slot]];
    assert updated == heap;
    var a := WriteCell(slot, temp);
    var b := WriteCell(slot, heap[slot]);
    var middle := EditStep(heap, a);
    assert EditStep(middle, b) == updated;
    assert ApplyEdits(middle, [b]) == updated;
    assert [a,b][1..] == [b];
    assert ApplyEdits(heap,[a,b]) == ApplyEdits(middle,[b]);
  }

  lemma HiddenWrite(slot: nat, r: nat, prior: HeapEntry, next: HeapEntry)
    requires next != prior
    ensures !BailoutPreservesState(Ref(r), Ref(r), map[slot := prior], [WriteCell(slot, next)])
  {
    var updated := ApplyEdits(map[slot := prior], [WriteCell(slot, next)]);
    assert updated[slot] == next;
  }
}
