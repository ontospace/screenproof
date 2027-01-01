module WebEventLoopCausalityKernel {
  datatype TaskSource = Script | Timer | Network | UserInteraction | DomManipulation | Render | Port | Microtask
  datatype ClockOrder = Less | LessEqual | Equal | NotEqual | GreaterEqual | Greater
  datatype TimerWindow = TimerWindow(requested: int, nesting: int)
  datatype Cause = Cause(registrar: int, settler: int)

  function TimerDelay(timer: TimerWindow): int {
    if timer.nesting > 5 && timer.requested < 4 then 4
    else if timer.requested < 0 then 0
    else timer.requested
  }

  predicate TimerHeld(older: TimerWindow, newer: TimerWindow) {
    TimerDelay(older) <= TimerDelay(newer)
  }

  predicate TimerReady(timer: TimerWindow, elapsed: int) {
    TimerDelay(timer) <= elapsed
  }

  predicate ClockCheck(op: ClockOrder, elapsedTicks: int, numerator: int, denominator: int) {
    var scaled := elapsedTicks * denominator;
    match op
    case Less => scaled < numerator
    case LessEqual => scaled <= numerator
    case Equal => scaled == numerator
    case NotEqual => scaled != numerator
    case GreaterEqual => scaled >= numerator
    case Greater => scaled > numerator
  }

  predicate TimerStableAt(timer: TimerWindow, op: ClockOrder, elapsedTicks: int, resolution: int, numerator: int, denominator: int) {
    0 < resolution && 0 < denominator &&
    TimerDelay(timer) * resolution <= elapsedTicks &&
    (ClockCheck(op, elapsedTicks, numerator, denominator) ==
     ClockCheck(op, (if timer.requested < 0 then 0 else timer.requested) * resolution, numerator, denominator))
  }

  ghost predicate TimerStableAtAll(timer: TimerWindow, op: ClockOrder, earliest: int, latest: int,
                                    resolution: int, numerator: int, denominator: int) {
    earliest <= latest &&
    forall elapsedTicks: int | earliest <= elapsedTicks <= latest ::
      TimerStableAt(timer, op, elapsedTicks, resolution, numerator, denominator)
  }

  predicate {:fuel 24} ReadStable(observations: seq<string>, baseline: string)
    decreases |observations|
  {
    |observations| == 0 ||
    (observations[0] == baseline && ReadStable(observations[1..], baseline))
  }

  predicate ReadStableAcrossSwap(firstWrite: int, firstRead: int, secondRead: int, secondWrite: int,
                                 writerQueue: string, readerQueue: string, firstValue: string, secondValue: string) {
    (writerQueue != readerQueue && firstWrite < firstRead && secondRead < secondWrite) ==> firstValue == secondValue
  }

  predicate ClickDelivered(target: int, deliveries: seq<int>) {
    target in deliveries
  }

  predicate {:fuel 24} CausedBy(graph: seq<Cause>, origin: int, current: int)
    decreases if current < 0 then 0 else current + 1
  {
    0 <= current < |graph| &&
    (origin == current ||
      (0 <= graph[current].registrar < current && CausedBy(graph, origin, graph[current].registrar)) ||
      (0 <= graph[current].settler < current && CausedBy(graph, origin, graph[current].settler)))
  }

  predicate {:fuel 24} NoCausalEffects(graph: seq<Cause>, origin: int, effects: seq<int>)
    decreases |effects|
  {
    0 <= origin < |graph| &&
    (|effects| == 0 ||
    (!CausedBy(graph, origin, effects[0]) && NoCausalEffects(graph, origin, effects[1..])))
  }

  predicate RejectionSafe(rejected: int, checkpoint: int, dispatched: int, handled: int) {
    rejected < 0 ||
    (0 <= handled && (if dispatched >= 0 then handled < dispatched else checkpoint < 0 || handled < checkpoint))
  }

  predicate RejectionReportPossible(rejected: int, checkpoint: int, dispatched: int, handled: int) {
    0 <= rejected < checkpoint < dispatched &&
    (handled < 0 || dispatched < handled)
  }

  predicate {:fuel 24} OnlyMicrotasks(jobs: seq<TaskSource>)
    decreases |jobs|
  {
    |jobs| == 0 || (jobs[0] == Microtask && OnlyMicrotasks(jobs[1..]))
  }

  predicate MicrotasksTerminate(before: string, after: string, jobs: seq<TaskSource>, queued: int) {
    queued == 0 || |jobs| == 0 || !OnlyMicrotasks(jobs) || before != after
  }

  predicate ResizeDeliverySafe(shallowest: int, depth: int, before: string, after: string) {
    shallowest < depth || before == after
  }

  lemma TimerClampIsLowerBound(requested: int, nesting: int, elapsed: int)
    requires nesting > 5 && requested < 4
    requires TimerReady(TimerWindow(requested, nesting), elapsed)
    ensures 4 <= elapsed
  {}

  lemma EarlierHandlingStopsRejectionReport(rejected: int, checkpoint: int, dispatched: int, handled: int)
    requires 0 <= rejected < checkpoint < dispatched
    requires 0 <= handled < dispatched
    ensures !RejectionReportPossible(rejected, checkpoint, dispatched, handled)
  {}
}
