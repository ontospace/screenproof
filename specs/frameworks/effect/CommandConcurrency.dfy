// Effect Command.Service concurrency contracts:
// switch (cancel prior in-flight; no stale overwrite),
// queue (strict FIFO commit order), and drop/exhaust (at most one active flight).
module EffectCommandConcurrency {
  datatype ConcurrencyMode = Switch | Queue | Drop

  datatype Flight = Flight(
    id: int,
    seqNum: int,
    value: int
  )

  datatype CommandState = CommandState(
    mode: ConcurrencyMode,
    nextSeq: int,
    active: seq<Flight>,
    waitQueue: seq<Flight>,
    committed: seq<Flight>,
    canceledIds: set<int>,
    lastCommittedSeq: int
  )

  predicate StrictlyIncreasingSeq(fs: seq<Flight>)
  {
    forall i, j :: 0 <= i < j < |fs| ==> fs[i].seqNum < fs[j].seqNum
  }

  predicate ValidSwitchState(s: CommandState)
  {
    s.mode == Switch &&
    s.nextSeq >= 0 &&
    |s.active| <= 1 &&
    |s.waitQueue| == 0 &&
    StrictlyIncreasingSeq(s.committed) &&
    (forall i :: 0 <= i < |s.committed| ==> s.committed[i].seqNum <= s.lastCommittedSeq && s.committed[i].seqNum < s.nextSeq) &&
    (|s.committed| == 0 ==> s.lastCommittedSeq == -1) &&
    (|s.committed| > 0 ==> s.lastCommittedSeq == s.committed[|s.committed| - 1].seqNum) &&
    (forall cid :: cid in s.canceledIds ==> cid < s.nextSeq) &&
    (forall i :: 0 <= i < |s.active| ==> s.lastCommittedSeq < s.active[i].seqNum < s.nextSeq && s.active[i].id == s.active[i].seqNum && s.active[i].id !in s.canceledIds)
  }

  predicate ValidQueueState(s: CommandState)
  {
    s.mode == Queue &&
    s.nextSeq >= 0 &&
    |s.active| <= 1 &&
    (|s.active| == 0 ==> |s.waitQueue| == 0) &&
    StrictlyIncreasingSeq(s.committed) &&
    StrictlyIncreasingSeq(s.waitQueue) &&
    (|s.committed| == 0 ==> s.lastCommittedSeq == -1) &&
    (|s.committed| > 0 ==> s.lastCommittedSeq == s.committed[|s.committed| - 1].seqNum) &&
    (forall i :: 0 <= i < |s.committed| ==> s.committed[i].seqNum <= s.lastCommittedSeq && s.committed[i].seqNum < s.nextSeq) &&
    (forall i :: 0 <= i < |s.active| ==> s.lastCommittedSeq < s.active[i].seqNum < s.nextSeq) &&
    (forall i :: 0 <= i < |s.waitQueue| ==> s.waitQueue[i].seqNum < s.nextSeq) &&
    (|s.active| == 1 && |s.waitQueue| > 0 ==> s.active[0].seqNum < s.waitQueue[0].seqNum)
  }

  predicate ValidDropState(s: CommandState)
  {
    s.mode == Drop &&
    s.nextSeq >= 0 &&
    |s.active| <= 1 &&
    |s.waitQueue| == 0 &&
    StrictlyIncreasingSeq(s.committed) &&
    (|s.committed| == 0 ==> s.lastCommittedSeq == -1) &&
    (|s.committed| > 0 ==> s.lastCommittedSeq == s.committed[|s.committed| - 1].seqNum) &&
    (forall i :: 0 <= i < |s.committed| ==> s.committed[i].seqNum <= s.lastCommittedSeq && s.committed[i].seqNum < s.nextSeq) &&
    (forall i :: 0 <= i < |s.active| ==> s.lastCommittedSeq < s.active[i].seqNum < s.nextSeq)
  }

  function InitCommand(mode: ConcurrencyMode): CommandState
  {
    CommandState(mode, 0, [], [], [], {}, -1)
  }

  function FlightIds(fs: seq<Flight>): set<int>
  {
    set i | 0 <= i < |fs| :: fs[i].id
  }

  // ---- SWITCH mode ----

  function StartSwitch(s: CommandState, value: int): CommandState
    requires ValidSwitchState(s)
  {
    var f := Flight(s.nextSeq, s.nextSeq, value);
    var canceled := s.canceledIds + FlightIds(s.active);
    CommandState(Switch, s.nextSeq + 1, [f], [], s.committed, canceled, s.lastCommittedSeq)
  }

  function CompleteSwitch(s: CommandState, flightId: int): CommandState
    requires ValidSwitchState(s)
  {
    if |s.active| == 1 && s.active[0].id == flightId &&
       flightId !in s.canceledIds && s.active[0].seqNum > s.lastCommittedSeq then
      var f := s.active[0];
      CommandState(Switch, s.nextSeq, [], [], s.committed + [f], s.canceledIds, f.seqNum)
    else
      s
  }

  lemma SwitchStartCancelsPriorFlights(s: CommandState, value: int)
    requires ValidSwitchState(s)
    ensures ValidSwitchState(StartSwitch(s, value))
    ensures |StartSwitch(s, value).active| == 1
    ensures forall i :: 0 <= i < |s.active| ==>
            s.active[i].id in StartSwitch(s, value).canceledIds &&
            s.active[i].seqNum < StartSwitch(s, value).active[0].seqNum
  {
  }

  lemma SwitchNoStaleOverwrite(s: CommandState, staleId: int)
    requires ValidSwitchState(s)
    requires staleId in s.canceledIds || |s.active| == 0 || s.active[0].id != staleId
    ensures CompleteSwitch(s, staleId) == s
    ensures CompleteSwitch(s, staleId).committed == s.committed
    ensures CompleteSwitch(s, staleId).lastCommittedSeq == s.lastCommittedSeq
  {
  }

  datatype SwitchEvent = SwitchStart(value: int) | SwitchComplete(flightId: int)

  function StepSwitch(s: CommandState, e: SwitchEvent): CommandState
    requires ValidSwitchState(s)
  {
    match e {
      case SwitchStart(v) => StartSwitch(s, v)
      case SwitchComplete(fid) => CompleteSwitch(s, fid)
    }
  }

  function RunSwitchTrace(s: CommandState, events: seq<SwitchEvent>): CommandState
    requires ValidSwitchState(s)
    ensures ValidSwitchState(RunSwitchTrace(s, events))
    decreases |events|
  {
    if |events| == 0 then s
    else RunSwitchTrace(StepSwitch(s, events[0]), events[1..])
  }

  lemma SwitchTracePreservesInvariant(events: seq<SwitchEvent>)
    ensures ValidSwitchState(RunSwitchTrace(InitCommand(Switch), events))
    ensures |RunSwitchTrace(InitCommand(Switch), events).active| <= 1
    ensures StrictlyIncreasingSeq(RunSwitchTrace(InitCommand(Switch), events).committed)
  {
  }

  // ---- QUEUE mode ----

  function EnqueueCmd(s: CommandState, value: int): CommandState
    requires ValidQueueState(s)
  {
    var f := Flight(s.nextSeq, s.nextSeq, value);
    if |s.active| == 0 then
      CommandState(Queue, s.nextSeq + 1, [f], [], s.committed, s.canceledIds, s.lastCommittedSeq)
    else
      CommandState(Queue, s.nextSeq + 1, s.active, s.waitQueue + [f], s.committed, s.canceledIds, s.lastCommittedSeq)
  }

  function CompleteQueueHead(s: CommandState): CommandState
    requires ValidQueueState(s)
  {
    if |s.active| == 0 then s
    else
      var f := s.active[0];
      var nextCommitted := s.committed + [f];
      if |s.waitQueue| == 0 then
        CommandState(Queue, s.nextSeq, [], [], nextCommitted, s.canceledIds, f.seqNum)
      else
        CommandState(Queue, s.nextSeq, [s.waitQueue[0]], s.waitQueue[1..], nextCommitted, s.canceledIds, f.seqNum)
  }

  lemma QueueEnqueuePreservesInvariant(s: CommandState, value: int)
    requires ValidQueueState(s)
    ensures ValidQueueState(EnqueueCmd(s, value))
    ensures |EnqueueCmd(s, value).active| <= 1
  {
  }

  lemma QueueCompletePreservesFifo(s: CommandState)
    requires ValidQueueState(s)
    ensures ValidQueueState(CompleteQueueHead(s))
    ensures |s.active| == 1 ==>
            CompleteQueueHead(s).committed == s.committed + [s.active[0]] &&
            StrictlyIncreasingSeq(CompleteQueueHead(s).committed)
  {
  }

  datatype QueueEvent = QueueSubmit(value: int) | QueueComplete

  function StepQueue(s: CommandState, e: QueueEvent): CommandState
    requires ValidQueueState(s)
  {
    match e {
      case QueueSubmit(v) => EnqueueCmd(s, v)
      case QueueComplete => CompleteQueueHead(s)
    }
  }

  function RunQueueTrace(s: CommandState, events: seq<QueueEvent>): CommandState
    requires ValidQueueState(s)
    ensures ValidQueueState(RunQueueTrace(s, events))
    decreases |events|
  {
    if |events| == 0 then s
    else RunQueueTrace(StepQueue(s, events[0]), events[1..])
  }

  lemma QueueTracePreservesInvariant(events: seq<QueueEvent>)
    ensures ValidQueueState(RunQueueTrace(InitCommand(Queue), events))
    ensures StrictlyIncreasingSeq(RunQueueTrace(InitCommand(Queue), events).committed)
    ensures |RunQueueTrace(InitCommand(Queue), events).active| <= 1
  {
  }

  // ---- DROP / EXHAUST mode ----

  function StartDrop(s: CommandState, value: int): CommandState
    requires ValidDropState(s)
  {
    if |s.active| == 1 then s
    else
      var f := Flight(s.nextSeq, s.nextSeq, value);
      CommandState(Drop, s.nextSeq + 1, [f], [], s.committed, s.canceledIds, s.lastCommittedSeq)
  }

  function CompleteDrop(s: CommandState): CommandState
    requires ValidDropState(s)
  {
    if |s.active| == 0 then s
    else
      var f := s.active[0];
      CommandState(Drop, s.nextSeq, [], [], s.committed + [f], s.canceledIds, f.seqNum)
  }

  lemma DropIgnoresWhileActive(s: CommandState, value: int)
    requires ValidDropState(s)
    requires |s.active| == 1
    ensures StartDrop(s, value) == s
    ensures |StartDrop(s, value).active| == 1
  {
  }

  datatype DropEvent = DropStart(value: int) | DropComplete

  function StepDrop(s: CommandState, e: DropEvent): CommandState
    requires ValidDropState(s)
  {
    match e {
      case DropStart(v) => StartDrop(s, v)
      case DropComplete => CompleteDrop(s)
    }
  }

  function RunDropTrace(s: CommandState, events: seq<DropEvent>): CommandState
    requires ValidDropState(s)
    ensures ValidDropState(RunDropTrace(s, events))
    decreases |events|
  {
    if |events| == 0 then s
    else RunDropTrace(StepDrop(s, events[0]), events[1..])
  }

  lemma DropTracePreservesInvariant(events: seq<DropEvent>)
    ensures ValidDropState(RunDropTrace(InitCommand(Drop), events))
    ensures |RunDropTrace(InitCommand(Drop), events).active| <= 1
    ensures StrictlyIncreasingSeq(RunDropTrace(InitCommand(Drop), events).committed)
  {
  }
  // Result of one sequential Effect region. Environments are lexical inputs, so a
  // provider can neither discharge an earlier run nor leak its service to a sibling.
  datatype EffectExit = Continue | Returned | Interrupted | Failed(errorTag: int) | Missing(serviceTag: int)

  function EffectRequire(available: set<int>, service: int): EffectExit
  {
    if service in available then Continue else Missing(service)
  }

  function EffectReturn(exit: EffectExit): EffectExit
  {
    if exit == Returned then Continue else exit
  }

  predicate EffectHandled(exit: EffectExit)
  {
    !exit.Failed?
  }

  predicate EffectProvided(exit: EffectExit)
  {
    !exit.Missing?
  }

  // Effect UI retains a stopping fiber in its dispatch group until cleanup exits.
  datatype UICommandMode = UIQueue | UISwitch | UIConcurrent
  datatype UIFlightStatus = UIRunning | UIStopping | UIAwaiting | UIQueued | UIDelivered
  datatype UICommandDecision = UICommandDecision(startNext: bool, stopPrevious: bool)

  function DecideUISubmit(mode: UICommandMode, sameGroup: bool, previous: UIFlightStatus): UICommandDecision
  {
    var holds := sameGroup && (previous == UIRunning || previous == UIStopping);
    var cancel := sameGroup && mode == UISwitch &&
      (previous == UIRunning || previous == UIQueued || previous == UIAwaiting);
    UICommandDecision(mode == UIConcurrent || !holds, cancel)
  }

}
