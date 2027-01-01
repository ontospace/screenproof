module NodeHostStreamsKernel {
  datatype Phase = NextTick | Microtask | Timers | Poll | Check
  datatype Turn = Turn(phase: Phase, before: nat, after: nat, pendingTicks: nat,
    waiting: set<nat>, running: nat)

  // State numbers identify canonical executable states of a single lowered
  // program. Equality preserves live aliases, captures, queues and jobs.
  predicate TickCycle(turns: seq<Turn>, victim: nat) {
    |turns| > 0 && turns[0].before == turns[|turns| - 1].after &&
      (forall i | 0 <= i < |turns| ::
        turns[i].phase == NextTick && turns[i].pendingTicks > 0 && victim in turns[i].waiting) &&
      (forall i | 0 <= i < |turns| - 1 :: turns[i].after == turns[i+1].before)
  }

  predicate QueueProgress(turns: seq<Turn>, at: int, victim: nat) {
    0 <= at < |turns| &&
    (turns[at].phase == Timers || turns[at].phase == Poll || turns[at].phase == Check) &&
    turns[at].running == victim && victim in turns[at].waiting
  }

  predicate SafeInteger(value: int) {
    -9007199254740991 <= value <= 9007199254740991
  }

  predicate RankInput(value: int, initial: int) {
    0 <= value <= initial && SafeInteger(value)
  }

  predicate TickRank(before: int, after: int) {
    0 <= after < before && SafeInteger(before) && SafeInteger(after)
  }

  lemma TickRanksWellFounded(before: nat, after: nat)
    requires TickRank(before, after)
    ensures after < before
  {}

  datatype ListenerOp = Attach(emitter: nat, event: nat, callback: nat, once: bool, prepend: bool, site: nat, ticket: nat)
    | Detach(target: nat, name: nat, handler: nat)
    | Clear(object: nat, which: int)
    | Consume(entry: nat)
  datatype Listener = Listener(owner: nat, topic: nat, fn: nat, single: bool, registration: nat, token: nat)

  function {:fuel 20} DropLatest(ls: seq<Listener>, target: nat, event: nat, fn: nat): seq<Listener>
    decreases |ls|
  {
    if |ls| == 0 then []
    else
      var last := ls[|ls|-1];
      if last.owner == target && last.topic == event && last.fn == fn then ls[..|ls|-1]
      else DropLatest(ls[..|ls|-1], target, event, fn) + [last]
  }

  function {:fuel 20} DropTopic(ls: seq<Listener>, target: nat, event: int): seq<Listener>
    decreases |ls|
  {
    if |ls| == 0 then []
    else ((if ls[0].owner == target && (event == -1 || ls[0].topic == event) then [] else [ls[0]])
      + DropTopic(ls[1..], target, event))
  }

  function {:fuel 20} DropTicket(ls: seq<Listener>, ticket: nat): seq<Listener>
    decreases |ls|
  {
    if |ls| == 0 then []
    else if ls[0].token == ticket then ls[1..]
    else [ls[0]] + DropTicket(ls[1..], ticket)
  }

  function ApplyListener(ls: seq<Listener>, op: ListenerOp): seq<Listener> {
    match op
    case Attach(e, t, f, once, prepend, s, ticket) =>
      var listener := Listener(e, t, f, once, s, ticket);
      if prepend then [listener] + ls else ls + [listener]
    case Detach(e, t, f) => DropLatest(ls, e, t, f)
    case Clear(e, t) => DropTopic(ls, e, t)
    case Consume(ticket) => DropTicket(ls, ticket)
  }

  function {:fuel 20} Listeners(ops: seq<ListenerOp>, ls: seq<Listener>): seq<Listener>
    decreases |ops|
  {
    if |ops| == 0 then ls else Listeners(ops[1..], ApplyListener(ls, ops[0]))
  }

  predicate {:fuel 20} ListenerPresent(ls: seq<Listener>, target: nat, event: nat)
    decreases |ls|
  {
    |ls| > 0 && ((ls[0].owner == target && ls[0].topic == event) || ListenerPresent(ls[1..], target, event))
  }

  predicate HandlesError(ops: seq<ListenerOp>, target: nat, errorEvent: nat, escapes: bool) {
    !escapes || ListenerPresent(Listeners(ops, []), target, errorEvent)
  }

  function {:fuel 20} ListenerCount(ls: seq<Listener>, target: nat, site: nat): nat
    decreases |ls|
  {
    if |ls| == 0 then 0
    else ((if ls[0].owner == target && ls[0].registration == site then 1 else 0)
      + ListenerCount(ls[1..], target, site))
  }

  predicate NoRepeatedListenerGrowth(target: nat, site: nat, base: seq<ListenerOp>, first: seq<ListenerOp>, second: seq<ListenerOp>) {
    var before := Listeners(base, []);
    var afterFirst := Listeners(first, before);
    var afterSecond := Listeners(second, afterFirst);
    ListenerCount(afterFirst, target, site) <= ListenerCount(before, target, site) ||
      ListenerCount(afterSecond, target, site) <= ListenerCount(afterFirst, target, site)
  }

  datatype StoreOp = Enter(storage: nat, value: nat) | Leave(storageId: nat, restored: nat)
  function {:fuel 20} StoreAt(context: seq<StoreOp>, target: nat): nat
    decreases |context|
  {
    if |context| == 0 then 0 else
      var last := context[|context|-1];
      match last
      case Enter(key, value) => if key == target then value else StoreAt(context[..|context|-1], target)
      case Leave(key, value) => if key == target then value else StoreAt(context[..|context|-1], target)
  }

  predicate ContextPreserved(target: nat, registered: seq<StoreOp>, running: seq<StoreOp>) {
    StoreAt(registered, target) == StoreAt(running, target)
  }

  datatype FlowOp = Enqueue(bytes: nat) | Complete(bytesDone: nat) | WriteResult | Drain | Close
  datatype Flow = Flow(buffered: nat, pressured: bool)

  function AdvanceFlow(flow: Flow, op: FlowOp, waterMark: nat): Flow {
    match op
    case Enqueue(size) => Flow(flow.buffered + size, flow.pressured)
    case Complete(size) => Flow(if size <= flow.buffered then flow.buffered - size else 0, flow.pressured)
    case WriteResult => Flow(flow.buffered, flow.pressured || (flow.buffered > 0 && flow.buffered >= waterMark))
    case Drain => Flow(flow.buffered, if flow.buffered == 0 then false else flow.pressured)
    case Close => Flow(0, false)
  }

  function {:fuel 20} StreamFlow(ops: seq<FlowOp>, waterMark: nat, flow: Flow): Flow
    decreases |ops|
  {
    if |ops| == 0 then flow else StreamFlow(ops[1..], waterMark, AdvanceFlow(flow, ops[0], waterMark))
  }

  predicate CanWrite(ops: seq<FlowOp>, waterMark: nat) {
    !StreamFlow(ops, waterMark, Flow(0, false)).pressured
  }

  datatype PipeOp = PipeFailure(endpoint: nat, reason: nat) | DestinationDestroyed(destination: nat, error: nat)
    | PipelineCompleted(completion: nat, failure: nat)
  predicate {:fuel 20} ForwardedFailure(ops: seq<PipeOp>, destination: nat, reason: nat)
    decreases |ops|
  {
    |ops| > 0 &&
      ((match ops[0]
        case PipeFailure(_, _) => false
        case DestinationDestroyed(dest, error) => dest == destination && error == reason
        case PipelineCompleted(dest, error) => dest == destination && error == reason)
        || ForwardedFailure(ops[1..], destination, reason))
  }

  predicate FailureConnected(ops: seq<PipeOp>, source: nat, destination: nat) {
    |ops| > 0 && ops[0].PipeFailure? && ops[0].endpoint == source &&
      ForwardedFailure(ops[1..], destination, ops[0].reason)
  }

  datatype FileOp = Observation(path: nat, present: bool)
    | Change(pathId: nat, nowPresent: bool)
  function {:fuel 20} LastExistence(ops: seq<FileOp>, target: nat, initial: bool): bool
    decreases |ops|
  {
    if |ops| == 0 then initial else
      var before := LastExistence(ops[..|ops|-1], target, initial);
      match ops[|ops|-1]
      case Observation(_, _) => before
      case Change(path, present) => if path == target then present else before
  }

  datatype Check = Observed(presentAtCheck: bool) | Unobserved
  function {:fuel 20} LastCheck(ops: seq<FileOp>, target: nat): Check
    decreases |ops|
  {
    if |ops| == 0 then Unobserved
    else
      var last := ops[|ops|-1];
      if last.Observation? && last.path == target then Observed(last.present)
      else LastCheck(ops[..|ops|-1], target)
  }

  predicate FileOutcomeStable(ops: seq<FileOp>, target: nat, initial: bool, caught: bool) {
    var checked := LastCheck(ops, target);
    checked.Observed? && (caught || checked.presentAtCheck == LastExistence(ops, target, initial))
  }

  datatype Argument = Word(units: seq<int>, active: bool)
  datatype Unit = Blank(code: int) | SingleQuote | DoubleQuote | Literal(codes: seq<int>)
  datatype Invocation = Direct(argv: seq<seq<int>>) | Shell(units: seq<Unit>)

  function Finish(word: Argument): seq<seq<int>> {
    if word.active then [word.units] else []
  }

  // Simple POSIX words over resolved characters. Expansion and redirection
  // are outside this projection. Quoted contains one escaped literal.
  function {:fuel 40} Arguments(units: seq<Unit>, word: Argument, quote: nat): seq<seq<int>>
    decreases |units|
  {
    if |units| == 0 then Finish(word) else
      match units[0]
      case Blank(code) =>
        if quote == 0 then Finish(word) + Arguments(units[1..], Word([], false), 0)
        else Arguments(units[1..], Word(word.units + [code], true), quote)
      case SingleQuote =>
        if quote == 2 then Arguments(units[1..], Word(word.units + [39], true), quote)
        else Arguments(units[1..], Word(word.units, true), if quote == 1 then 0 else 1)
      case DoubleQuote =>
        if quote == 1 then Arguments(units[1..], Word(word.units + [34], true), quote)
        else Arguments(units[1..], Word(word.units, true), if quote == 2 then 0 else 2)
      case Literal(codes) => Arguments(units[1..], Word(word.units + codes, true), quote)
  }

  predicate {:fuel 40} ClosedQuotes(units: seq<Unit>, quote: nat)
    decreases |units|
  {
    if |units| == 0 then quote == 0
    else ClosedQuotes(units[1..],
      if units[0].SingleQuote? && quote != 2 then (if quote == 1 then 0 else 1)
      else if units[0].DoubleQuote? && quote != 1 then (if quote == 2 then 0 else 2)
      else quote)
  }

  predicate ArgumentFidelity(invocation: Invocation, intended: seq<seq<int>>) {
    match invocation
    case Direct(argv) => argv == intended
    case Shell(units) => ClosedQuotes(units, 0) && Arguments(units, Word([], false), 0) == intended
  }
}
