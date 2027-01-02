// React 18/19 transitions, useDeferredValue, useOptimistic, Suspense, and ErrorBoundary kernel.
// Contracts:
// - startTransition async scope preservation across await boundaries.
// - useDeferredValue urgent-vs-background ordering and convergence.
// - useOptimistic id-keyed commutativity & rollback isolation vs index-based clobber.
// - Suspense reveal readiness gating (no reveal while any required child is suspended).
// - ErrorBoundary synchronous nearest-ancestor capture.

module ReactTransitionsSuspense {
  // 1. startTransition async scope preservation.
  datatype Priority = Urgent | Transition

  datatype AsyncStep = SyncWrite | AwaitBoundary | RewrapTransitionWrite

  function ClassifyUpdate(inScope: bool): Priority
  {
    if inScope then Transition else Urgent
  }

  // After await, the JS call-stack transition scope is lost unless explicitly re-wrapped.
  function StepScope(inScope: bool, step: AsyncStep): bool
  {
    match step {
      case SyncWrite => inScope
      case AwaitBoundary => false
      case RewrapTransitionWrite => inScope
    }
  }

  function StepPriority(inScope: bool, step: AsyncStep): Priority
  {
    match step {
      case SyncWrite => ClassifyUpdate(inScope)
      case AwaitBoundary => Urgent
      case RewrapTransitionWrite => Transition
    }
  }

  lemma PostAwaitBareUpdateLosesScope()
    ensures StepScope(true, AwaitBoundary) == false
    ensures StepPriority(StepScope(true, AwaitBoundary), SyncWrite) == Urgent
  {
  }

  predicate AllRewrappedStayTransition(steps: seq<AsyncStep>, startScope: bool)
    decreases |steps|
  {
    if |steps| == 0 then true
    else
      (steps[0] == RewrapTransitionWrite ==> StepPriority(startScope, steps[0]) == Transition) &&
      AllRewrappedStayTransition(steps[1..], StepScope(startScope, steps[0]))
  }

  lemma PostAwaitRewrappedAlwaysTransition(steps: seq<AsyncStep>, startScope: bool)
    ensures AllRewrappedStayTransition(steps, startScope)
    decreases |steps|
  {
    if |steps| > 0 {
      PostAwaitRewrappedAlwaysTransition(steps[1..], StepScope(startScope, steps[0]));
    }
  }

  // 2. useDeferredValue urgent-vs-background ordering.
  datatype DeferredState = DeferredState(
    urgentVal: int,
    deferredVal: int,
    urgentGen: nat,
    deferredGen: nat,
    pendingBg: bool
  )

  predicate DeferredInv(s: DeferredState)
  {
    s.deferredGen <= s.urgentGen &&
    (!s.pendingBg ==> s.deferredVal == s.urgentVal && s.deferredGen == s.urgentGen)
  }

  datatype DeferredEvent = UrgentUpdate(val: int) | BgInterrupt | BgCommit

  function ApplyDeferred(s: DeferredState, ev: DeferredEvent): DeferredState
  {
    match ev {
      case UrgentUpdate(v) => DeferredState(v, s.deferredVal, s.urgentGen + 1, s.deferredGen, true)
      case BgInterrupt => s
      case BgCommit => DeferredState(s.urgentVal, s.urgentVal, s.urgentGen, s.urgentGen, false)
    }
  }

  function RunDeferred(s: DeferredState, evs: seq<DeferredEvent>): DeferredState
    decreases |evs|
  {
    if |evs| == 0 then s
    else RunDeferred(ApplyDeferred(s, evs[0]), evs[1..])
  }

  // Unbounded interleaving safety: deferred generation never overtakes urgent generation.
  lemma DeferredNeverAheadOfUrgent(s: DeferredState, evs: seq<DeferredEvent>)
    requires DeferredInv(s)
    ensures DeferredInv(RunDeferred(s, evs))
    ensures RunDeferred(s, evs).urgentGen >= s.urgentGen
    ensures RunDeferred(s, evs).deferredGen >= s.deferredGen
    decreases |evs|
  {
    if |evs| > 0 {
      DeferredNeverAheadOfUrgent(ApplyDeferred(s, evs[0]), evs[1..]);
    }
  }

  lemma CatchUpConverges(s: DeferredState)
    requires DeferredInv(s)
    ensures var done := ApplyDeferred(s, BgCommit);
      DeferredInv(done) && done.deferredVal == done.urgentVal && !done.pendingBg
  {
  }

  // 3. useOptimistic id-keyed commutativity vs index-based rollback clobber.
  datatype Item = Item(id: nat, value: int)

  function UpdateById(items: seq<Item>, targetId: nat, newVal: int): seq<Item>
    decreases |items|
  {
    if |items| == 0 then []
    else if items[0].id == targetId then
      [Item(items[0].id, newVal)] + UpdateById(items[1..], targetId, newVal)
    else
      [items[0]] + UpdateById(items[1..], targetId, newVal)
  }

  function DeleteById(items: seq<Item>, targetId: nat): seq<Item>
    decreases |items|
  {
    if |items| == 0 then []
    else if items[0].id == targetId then
      DeleteById(items[1..], targetId)
    else
      [items[0]] + DeleteById(items[1..], targetId)
  }

  function RemoveAt(items: seq<Item>, idx: nat): seq<Item>
    requires idx < |items|
  {
    items[..idx] + items[idx + 1..]
  }

  lemma IdKeyedUpdatesCommuteOnDistinctIds(items: seq<Item>, id1: nat, v1: int, id2: nat, v2: int)
    requires id1 != id2
    ensures UpdateById(UpdateById(items, id1, v1), id2, v2) == UpdateById(UpdateById(items, id2, v2), id1, v1)
    decreases |items|
  {
    if |items| > 0 {
      IdKeyedUpdatesCommuteOnDistinctIds(items[1..], id1, v1, id2, v2);
    }
  }

  lemma IdKeyedRollbackPreservesOtherIds(items: seq<Item>, failedId: nat, otherId: nat, otherVal: int)
    requires failedId != otherId
    ensures var withBoth := UpdateById(DeleteById(items, failedId), otherId, otherVal);
      var rolledBack := UpdateById(items, otherId, otherVal);
      forall i :: 0 <= i < |rolledBack| && rolledBack[i].id != failedId ==>
        exists j :: 0 <= j < |withBoth| && withBoth[j] == rolledBack[i]
    decreases |items|
  {
    if |items| == 0 {
    } else {
      IdKeyedRollbackPreservesOtherIds(items[1..], failedId, otherId, otherVal);
      var withBoth := UpdateById(DeleteById(items, failedId), otherId, otherVal);
      var rolledBack := UpdateById(items, otherId, otherVal);
      forall i | 0 <= i < |rolledBack| && rolledBack[i].id != failedId
        ensures exists j :: 0 <= j < |withBoth| && withBoth[j] == rolledBack[i]
      {
        if i == 0 {
          assert items[0].id != failedId;
          assert withBoth[0] == rolledBack[0];
        } else {
          var tailRolled := UpdateById(items[1..], otherId, otherVal);
          var tailBoth := UpdateById(DeleteById(items[1..], failedId), otherId, otherVal);
          var j :| 0 <= j < |tailBoth| && tailBoth[j] == tailRolled[i - 1];
          if items[0].id == failedId {
            assert withBoth[j] == rolledBack[i];
          } else {
            assert withBoth[j + 1] == rolledBack[i];
          }
        }
      }
    }
  }

  // Witness: removing index 0 after another item was prepended deletes the wrong item!
  lemma IndexBasedRollbackClobbers()
    ensures var server := [Item(10, 1), Item(20, 2)];
      var withPrepended := [Item(5, 0)] + server;
      RemoveAt(withPrepended, 0) != [Item(5, 0), Item(20, 2)] &&
      RemoveAt(withPrepended, 0)[0].id == 10
  {
    var server := [Item(10, 1), Item(20, 2)];
    var withPrepended := [Item(5, 0)] + server;
    var removed := RemoveAt(withPrepended, 0);
    assert removed == [Item(10, 1), Item(20, 2)];
    assert removed[0].id == 10;
    assert removed[0] != Item(5, 0);
  }

  // 4. Suspense reveal readiness gating.
  datatype ChildStatus = Ready(gen: nat) | Suspended

  datatype SuspenseState = Fallback(fallbackId: nat, lastCommitted: nat) | Revealed(contentGen: nat)

  predicate AllReadyAt(children: seq<ChildStatus>, gen: nat)
  {
    forall i :: 0 <= i < |children| ==> children[i] == Ready(gen)
  }

  predicate SuspenseValid(st: SuspenseState, children: seq<ChildStatus>)
  {
    match st {
      case Fallback(_, _) => true
      case Revealed(g) => AllReadyAt(children, g)
    }
  }

  function ResolveSuspense(prev: SuspenseState, children: seq<ChildStatus>, targetGen: nat, fallbackId: nat): SuspenseState
  {
    if AllReadyAt(children, targetGen) then Revealed(targetGen)
    else match prev {
      case Revealed(g) => Fallback(fallbackId, g)
      case Fallback(_, last) => Fallback(fallbackId, last)
    }
  }

  lemma RevealRequiresAllChildrenReady(prev: SuspenseState, children: seq<ChildStatus>, targetGen: nat, fallbackId: nat)
    ensures var next := ResolveSuspense(prev, children, targetGen, fallbackId);
      SuspenseValid(next, children) &&
      (next.Revealed? ==> AllReadyAt(children, next.contentGen))
  {
  }

  lemma SuspendedChildForcesFallback(prev: SuspenseState, children: seq<ChildStatus>, targetGen: nat, fallbackId: nat, k: nat)
    requires k < |children| && children[k] == Suspended
    ensures ResolveSuspense(prev, children, targetGen, fallbackId).Fallback?
  {
  }

  // 5. ErrorBoundary synchronous nearest-ancestor capture.
  datatype RenderOutcome = RenderOk(val: int) | RenderThrew(errId: nat)

  datatype TreeOutcome = TreeCommitted(val: int) | CaughtBy(boundaryId: nat, errId: nat) | Uncaught(errId: nat)

  // `ancestors` lists enclosing ErrorBoundaries ordered innermost-first.
  function RouteRenderOutcome(outcome: RenderOutcome, ancestors: seq<nat>): TreeOutcome
  {
    match outcome {
      case RenderOk(v) => TreeCommitted(v)
      case RenderThrew(e) =>
        if |ancestors| > 0 then CaughtBy(ancestors[0], e)
        else Uncaught(e)
    }
  }

  lemma NearestBoundaryCapturesSyncError(errId: nat, ancestors: seq<nat>)
    ensures |ancestors| > 0 ==> RouteRenderOutcome(RenderThrew(errId), ancestors) == CaughtBy(ancestors[0], errId)
    ensures |ancestors| == 0 ==> RouteRenderOutcome(RenderThrew(errId), ancestors) == Uncaught(errId)
    ensures RouteRenderOutcome(RenderThrew(errId), ancestors).Uncaught? <==> |ancestors| == 0
  {
  }

  // A promise's JS settlement and React's observed .status are distinct.
  // A previously untracked native promise can suspend even if fulfilled.
  datatype UseEvent = WaitForThenable | UseRejection | UseValue
  datatype Handler = PendingBoundary(id: nat) | RejectionBoundary(id: nat)
  datatype Destination = RenderChild | RenderPlaceholder(atId: nat) | RenderFailure(atId: nat) | Bubble

  function Dispatch(event: UseEvent, stack: seq<Handler>): Destination
    decreases |stack|
  {
    if event == UseValue then RenderChild
    else if |stack| == 0 then Bubble
    else if event == WaitForThenable && stack[0].PendingBoundary? then RenderPlaceholder(stack[0].id)
    else if event == UseRejection && stack[0].RejectionBoundary? then RenderFailure(stack[0].id)
    else Dispatch(event, stack[1..])
  }

  predicate Covered(event: UseEvent, outcomes: seq<UseEvent>, stack: seq<Handler>)
  {
    event !in outcomes || Dispatch(event, stack) != Bubble
  }

  lemma OtherBoundaryDoesNotCatch(event: UseEvent, h: Handler, rest: seq<Handler>)
    requires (event == WaitForThenable && h.RejectionBoundary?) ||
             (event == UseRejection && h.PendingBoundary?)
    ensures Dispatch(event, [h] + rest) == Dispatch(event, rest)
  {
  }

  // React tracks a thenable by its ordinal slot, even across distinct
  // expressions in conditional branches. A fresh input at that slot can
  // be discarded by the retry, which is an identity fault, not divergence.
  datatype Retry = SameThenable | ReplacedThenable(first: nat, second: nat) | MissingSlot
  function RetrySlot(prev: seq<nat>, next: seq<nat>, slot: nat): Retry
  {
    if slot >= |prev| || slot >= |next| then MissingSlot
    else if prev[slot] == next[slot] then SameThenable
    else ReplacedThenable(prev[slot], next[slot])
  }

  lemma ReuseBySlot(prev: seq<nat>, next: seq<nat>, slot: nat)
    requires slot < |prev| && slot < |next|
    ensures (RetrySlot(prev,next,slot) == SameThenable) <==> prev[slot] == next[slot]
  {
  }

  // A retry uses the first thenable recorded at this ordinal. A second
  // pending allocation cannot re-suspend a settled slot in the same task.
  function RetryRead(prev: seq<nat>, offered: seq<nat>, slot: nat, prior: UseEvent, other: UseEvent): UseEvent
    requires slot < |prev| && slot < |offered|
  {
    var chosen := match RetrySlot(prev, offered, slot) {
      case SameThenable => offered[slot]
      case ReplacedThenable(original, _) => original
      case MissingSlot => offered[slot]
    };
    if chosen == prev[slot] then prior else other
  }

  predicate SettledRetryProgress(prev: seq<nat>, offered: seq<nat>, slot: nat)
  {
    slot < |prev| && slot < |offered| &&
    RetryRead(prev, offered, slot, UseValue, WaitForThenable) == UseValue &&
    RetryRead(prev, offered, slot, UseRejection, WaitForThenable) == UseRejection
  }

  // Prefixes come from the two executed renders. Producer identity is
  // unknown, so quantify over both identities at the corresponding slot.
  ghost predicate RetryRegardlessOfIdentity(prev: seq<nat>, offered: seq<nat>, slot: nat)
  {
    slot < |prev| && slot < |offered| &&
    (forall first: nat, replacement: nat
      {:trigger SettledRetryProgress(prev[slot := first], offered[slot := replacement], slot)} ::
      SettledRetryProgress(prev[slot := first], offered[slot := replacement], slot))
  }

  // A write after suspension needs a new synchronous transition scope.
  predicate WritesInScope(steps: seq<AsyncStep>, active: bool)
    decreases |steps|
  {
    |steps| == 0 ||
      ((steps[0] == AwaitBoundary || StepPriority(active, steps[0]) == Transition) &&
       WritesInScope(steps[1..], StepScope(active, steps[0])))
  }

  lemma RejectLostScope(prefix: seq<AsyncStep>, suffix: seq<AsyncStep>, active: bool)
    ensures !WritesInScope(prefix + [AwaitBoundary, SyncWrite] + suffix, active)
    decreases |prefix|
  {
    var steps := prefix + [AwaitBoundary, SyncWrite] + suffix;
    if |prefix| == 0 {
      assert steps[0] == AwaitBoundary;
      assert StepScope(active, steps[0]) == false;
      var later := steps[1..];
      assert |later| > 0 && later[0] == SyncWrite;
      assert StepPriority(false, later[0]) == Urgent;
      assert !WritesInScope(later, false);
    } else {
      assert steps[0] == prefix[0];
      assert steps[1..] == prefix[1..] + [AwaitBoundary, SyncWrite] + suffix;
      RejectLostScope(prefix[1..], suffix, StepScope(active, prefix[0]));
      assert !WritesInScope(steps[1..], StepScope(active, steps[0]));
    }
  }

  // Only failures rethrown during a render use a render error boundary.
  datatype Delivery = ActionHook | TransitionHook | StandaloneTransition | FormAction | EventCallback
  datatype Completion = Completed | SyncFailure | AsyncFailure

  function ReportFailure(route: Delivery, outcome: Completion, stack: seq<Handler>): Destination
  {
    if outcome == Completed then RenderChild
    else if route == EventCallback || route == StandaloneTransition then Bubble
    else Dispatch(UseRejection, stack)
  }

  lemma RenderOnly(stack: seq<Handler>, failure: Completion)
    requires failure != Completed
    ensures ReportFailure(EventCallback, failure, stack) == Bubble
    ensures ReportFailure(StandaloneTransition, failure, stack) == Bubble
    ensures ReportFailure(TransitionHook, failure, stack) == Dispatch(UseRejection, stack)
  {
  }
}
