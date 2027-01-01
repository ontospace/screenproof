module WebNavigationHistoryFormsKernel {
  // A parsed URL contributes its normalized protocol and serialized origin.
  // Each atom denotes one distinct string in the projected program.
  datatype Destination = Destination(protocol: int, origin: int)

  predicate DestinationConforms(destination: Destination, protocols: set<int>, origins: set<int>) {
    destination.protocol in protocols && destination.origin in origins
  }

  datatype HistoryOperation = Back | Forward | Traverse(delta: int) | Push(site: nat, respondsToBack: bool) | Replace(site: nat)
  datatype HistoryState = HistoryState(cursor: nat, end: nat)

  function AdvanceHistory(state: HistoryState, op: HistoryOperation): HistoryState {
    match op
    case Back => HistoryState(if state.cursor == 0 then 0 else state.cursor - 1, state.end)
    case Forward => HistoryState(if state.cursor < state.end then state.cursor + 1 else state.cursor, state.end)
    case Traverse(delta) =>
      if 0 <= state.cursor + delta <= state.end then HistoryState((state.cursor + delta) as nat, state.end) else state
    case Push(_, _) => HistoryState(state.cursor + 1, state.cursor + 1)
    case Replace(_) => state
  }

  function {:fuel 24} FollowHistory(state: HistoryState, operations: seq<HistoryOperation>): HistoryState
    decreases |operations|
  {
    if |operations| == 0 then state else FollowHistory(AdvanceHistory(state, operations[0]), operations[1..])
  }

  predicate {:fuel 24} PushAt(operations: seq<HistoryOperation>, site: nat)
    decreases |operations|
  {
    |operations| > 0 && ((operations[0].Push? && operations[0].site == site) || PushAt(operations[1..], site))
  }

  predicate {:fuel 24} RespondsWithPush(operations: seq<HistoryOperation>, site: nat, matchSite: bool)
    decreases |operations|
  {
    |operations| > 0 &&
      ((operations[0].Push? && operations[0].respondsToBack && (!matchSite || operations[0].site == site)) ||
        RespondsWithPush(operations[1..], site, matchSite))
  }

  // In each lane, Back successfully traverses to the preceding same-document
  // entry before the handler runs. A trap needs two non-progressing traversals.
  predicate BackProgress(start: HistoryState, first: seq<HistoryOperation>, second: seq<HistoryOperation>, checked: nat) {
    var middle := FollowHistory(AdvanceHistory(start, Back), first);
    var after := FollowHistory(AdvanceHistory(middle, Back), second);
    start.cursor == 0 || middle.cursor == 0 ||
      middle.cursor < start.cursor || after.cursor < middle.cursor ||
      !RespondsWithPush(first, checked, false) || !RespondsWithPush(second, checked, false) ||
      !(RespondsWithPush(first, checked, true) || RespondsWithPush(second, checked, true))
  }

  datatype WriteBurst = WriteBurst(stamp: nat, count: nat)

  function {:fuel 36} WritesInWindow(bursts: seq<WriteBurst>, through: nat, window: nat): nat
    decreases |bursts|
  {
    if |bursts| == 0 then 0
    else
      (if bursts[0].stamp <= through < bursts[0].stamp + window then bursts[0].count else 0) +
      WritesInWindow(bursts[1..], through, window)
  }

  predicate WithinWriteBudget(bursts: seq<WriteBurst>, through: nat, window: nat, limit: nat) {
    WritesInWindow(bursts, through, window) <= limit
  }

  // These lists contain the pushes/replacements made by the same executing
  // effect at each successive commit. The renderer decides which effects run.
  predicate EffectHistoryProgress(first: seq<HistoryOperation>, second: seq<HistoryOperation>,
    third: seq<HistoryOperation>, checked: nat) {
    !PushAt(first, checked) || !PushAt(second, checked) || !PushAt(third, checked)
  }

  datatype BlobOperation = Create(token: nat) | Revoke(token: nat) | Dereference(token: nat)
    | Capture(token: nat, handle: nat) | Consume(token: nat, handle: nat)
  datatype BlobState = BlobState(live: set<nat>, released: set<nat>, failed: set<nat>,
    captures: set<(nat, nat)>)

  function AdvanceBlob(state: BlobState, op: BlobOperation): BlobState {
    match op
    case Create(id) => BlobState(state.live + {id}, state.released - {id}, state.failed - {id}, state.captures)
    case Revoke(id) =>
      if id in state.live then BlobState(state.live - {id}, state.released + {id}, state.failed, state.captures) else state
    case Dereference(id) =>
      BlobState(state.live, state.released, if id in state.released then {id} else {}, state.captures)
    case Capture(id, handle) =>
      if id in state.live then BlobState(state.live, state.released, state.failed, state.captures + {(id, handle)}) else state
    case Consume(id, handle) =>
      BlobState(state.live, state.released, if (id, handle) in state.captures then {} else {id}, state.captures)
  }

  function {:fuel 32} FollowBlob(state: BlobState, operations: seq<BlobOperation>): BlobState
    decreases |operations|
  {
    if |operations| == 0 then state else FollowBlob(AdvanceBlob(state, operations[0]), operations[1..])
  }

  predicate BlobUseComesBeforeRelease(operations: seq<BlobOperation>, token: nat) {
    token !in FollowBlob(BlobState({}, {}, {}, {}), operations).failed
  }

  predicate BlobEventuallyReleased(operations: seq<BlobOperation>, token: nat) {
    token !in FollowBlob(BlobState({}, {}, {}, {}), operations).live
  }

  datatype SubmitMode = DirectSubmit | InteractiveSubmit
  datatype SubmitTransition = SubmitTransition(mode: SubmitMode, connected: bool, noValidate: bool,
    valid: bool, cancelled: bool)
  datatype SubmitResult = SubmitResult(validated: bool, dispatched: bool, submitted: bool)

  function Submit(input: SubmitTransition): SubmitResult {
    if !input.connected then SubmitResult(false, false, false)
    else if input.mode == DirectSubmit then SubmitResult(false, false, true)
    else if !input.noValidate && !input.valid then SubmitResult(true, false, false)
    else SubmitResult(!input.noValidate, true, !input.cancelled)
  }

  predicate SubmitUsesFormProtocol(input: SubmitTransition) {
    var result := Submit(input);
    result.submitted ==> (result.dispatched && (input.noValidate || result.validated))
  }

  datatype FormOperation = StartAction(attempt: nat, action: nat) | FinishAction(action: nat)
  datatype Ticket = Ticket(owner: nat, action: nat)
  datatype FormState = FormState(active: seq<Ticket>, overlapped: set<nat>)

  predicate {:fuel 32} HasOtherAttempt(active: seq<Ticket>, attempt: nat)
    decreases |active|
  {
    |active| > 0 && (active[0].owner != attempt || HasOtherAttempt(active[1..], attempt))
  }

  function {:fuel 32} RemoveAction(active: seq<Ticket>, action: nat): seq<Ticket>
    decreases |active|
  {
    if |active| == 0 then []
    else if active[0].action == action then active[1..]
    else [active[0]] + RemoveAction(active[1..], action)
  }

  function AdvanceForm(state: FormState, op: FormOperation): FormState {
    match op
    case StartAction(attempt, action) =>
      FormState([Ticket(attempt, action)] + state.active,
        if HasOtherAttempt(state.active, attempt) then state.overlapped + {action} else state.overlapped)
    case FinishAction(action) => FormState(RemoveAction(state.active, action), state.overlapped)
  }

  function {:fuel 32} FollowForm(state: FormState, operations: seq<FormOperation>): FormState
    decreases |operations|
  {
    if |operations| == 0 then state else FollowForm(AdvanceForm(state, operations[0]), operations[1..])
  }

  predicate SingleSubmissionInFlight(operations: seq<FormOperation>, action: nat) {
    action !in FollowForm(FormState([], {}), operations).overlapped
  }

  lemma BackThenPushPreservesCursor(start: HistoryState, site: nat)
    requires 0 < start.cursor <= start.end
    ensures AdvanceHistory(AdvanceHistory(start, Back), Push(site, true)).cursor == start.cursor
  {}

  lemma CapturedBlobIsUnaffectedByLaterRelease(id: nat)
    ensures BlobUseComesBeforeRelease([Create(id), Dereference(id), Revoke(id)], id)
  {
    var empty := BlobState({}, {}, {}, {});
    var created := BlobState({id}, {}, {}, {});
    var revoked := BlobState({}, {id}, {}, {});
    assert AdvanceBlob(empty, Create(id)) == created;
    assert AdvanceBlob(created, Dereference(id)) == created;
    assert AdvanceBlob(created, Revoke(id)) == revoked;
    assert FollowBlob(created, [Revoke(id)]) == revoked;
    assert FollowBlob(created, [Dereference(id), Revoke(id)]) == revoked;
    assert FollowBlob(empty, [Create(id), Dereference(id), Revoke(id)]) == revoked;
  }

  lemma DirectSubmissionSkipsProtocol()
    ensures !SubmitUsesFormProtocol(SubmitTransition(DirectSubmit, true, false, false, false))
  {}
}
