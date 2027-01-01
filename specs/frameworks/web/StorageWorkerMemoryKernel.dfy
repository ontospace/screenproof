// Browser agents, memory, transferable lifetime and storage ordering.
// The caller instantiates these relations with the transitions of lowered scripts.
module WebStorageWorkerMemoryKernel {
  datatype MemoryMode = Read | Write | Rmw
  datatype MemoryOrder = SeqCst | Unordered | Init
  datatype SharedDataBlockEvent = MemoryEvent(
    id: int, agent: int, tick: int, block: int, byteIndex: int, width: int,
    mode: MemoryMode, order: MemoryOrder, noTear: bool, clock: map<int, int>, readsFrom: seq<int>)

  predicate EqualRanges(a: SharedDataBlockEvent, b: SharedDataBlockEvent) {
    a.block == b.block && a.byteIndex == b.byteIndex && a.width == b.width
  }

  predicate Intersects(a: SharedDataBlockEvent, b: SharedDataBlockEvent) {
    a.block == b.block && a.width > 0 && b.width > 0 &&
    a.byteIndex < b.byteIndex + b.width && b.byteIndex < a.byteIndex + a.width
  }

  predicate OverlappingRanges(a: SharedDataBlockEvent, b: SharedDataBlockEvent) {
    Intersects(a, b) && !EqualRanges(a, b)
  }

  predicate SynchronizesWith(w: SharedDataBlockEvent, r: SharedDataBlockEvent) {
    w.id in r.readsFrom && w.mode != Read && r.mode != Write &&
    w.order == SeqCst && r.order == SeqCst && EqualRanges(w, r)
  }

  predicate HappensBefore(a: SharedDataBlockEvent, b: SharedDataBlockEvent) {
    a.agent in b.clock && a.tick <= b.clock[a.agent]
  }

  predicate DataRace(a: SharedDataBlockEvent, b: SharedDataBlockEvent) {
    a.agent != b.agent && Intersects(a, b) &&
    ((a.mode != Read && b.mode != Read) || a.id in b.readsFrom || b.id in a.readsFrom) &&
    (a.order != SeqCst || b.order != SeqCst || OverlappingRanges(a, b)) &&
    !HappensBefore(a, b) && !HappensBefore(b, a)
  }

  predicate RaceFree(access: SharedDataBlockEvent, others: seq<SharedDataBlockEvent>)
    decreases |others|
  {
    |others| == 0 || (!DataRace(access, others[0]) && RaceFree(access, others[1..]))
  }

  predicate NoTearAgainst(a: SharedDataBlockEvent, b: SharedDataBlockEvent) {
    !Intersects(a, b) || (EqualRanges(a, b) && a.noTear && b.noTear)
  }

  lemma SameRangeAtomicPair(a: SharedDataBlockEvent, b: SharedDataBlockEvent)
    requires EqualRanges(a, b) && a.order == SeqCst && b.order == SeqCst
    ensures !DataRace(a, b)
  {}

  datatype AgentKind = WindowAgent | WorkerAgent
  datatype WaitState = Refused | Mismatch | Pending | Awoken | TimedOut
  datatype WaitObservation = NoRead | WaitRead(value: int)
  datatype Wait = WaitEvent(
    agent: AgentKind, async: bool, id: int, stamp: int, block: int, byteIndex: int,
    expected: int, observed: WaitObservation, finite: bool, state: WaitState, observedByCaller: bool)
  datatype Notify = NotifyEvent(block: int, byteIndex: int, stamp: int, count: int, awakened: seq<int>)

  predicate BeforeRegistration(wait: Wait, notify: Notify) {
    wait.block == notify.block && wait.byteIndex == notify.byteIndex &&
    notify.stamp < wait.stamp && notify.count != 0 && |notify.awakened| == 0
  }

  predicate NoEarlierNotify(wait: Wait, signals: seq<Notify>)
    decreases |signals|
  {
    |signals| == 0 || (!BeforeRegistration(wait, signals[0]) && NoEarlierNotify(wait, signals[1..]))
  }

  predicate WaitSafe(wait: Wait, signals: seq<Notify>) {
    (wait.async || wait.agent == WorkerAgent) &&
    (wait.observed != WaitRead(wait.expected) || wait.finite || wait.state != Pending ||
      !wait.observedByCaller || NoEarlierNotify(wait, signals))
  }

  datatype Transfer = Moved(sender: int)

  predicate AttachedFor(sender: int, history: seq<Transfer>)
    decreases |history|
  {
    |history| == 0 || (history[0].sender != sender && AttachedFor(sender, history[1..]))
  }

  datatype TxMode = ReadonlyMode | ReadwriteMode | UpgradeMode
  datatype TxPhase = OpenTx | CommittingTx | FinishedTx | AbortedTx
  datatype TxOperation = StoreHandle | RequestOp | CommitOp
  datatype Transaction = TxSchedule(id: int, database: int, mode: TxMode, phase: TxPhase, stores: seq<int>)

  predicate TransactionAllows(operation: TxOperation, phase: TxPhase, owner: int, active: int, agent: int, turn: int) {
    if operation == StoreHandle then phase != FinishedTx && phase != AbortedTx
    else phase == OpenTx && owner == agent && active > 0 && active == turn
  }

  predicate ScopeOverlaps(a: seq<int>, b: seq<int>)
    decreases |a|
  {
    |a| > 0 && (a[0] in b || ScopeOverlaps(a[1..], b))
  }

  predicate EarlierConflictingTransaction(tx: Transaction, other: Transaction) {
    tx.database == other.database && other.id < tx.id &&
    other.phase != FinishedTx && other.phase != AbortedTx &&
    (tx.mode == UpgradeMode || other.mode == UpgradeMode ||
      ((tx.mode != ReadonlyMode || other.mode != ReadonlyMode) && ScopeOverlaps(tx.stores, other.stores)))
  }

  predicate MayStart(tx: Transaction, others: seq<Transaction>)
    decreases |others|
  {
    |others| == 0 || (!EarlierConflictingTransaction(tx, others[0]) && MayStart(tx, others[1..]))
  }

  lemma ReadwriteScopeOrder(tx: Transaction, other: Transaction)
    requires EarlierConflictingTransaction(tx, other)
    ensures !EarlierConflictingTransaction(other, tx)
  {}

  datatype Connection = UpgradeConnection(id: int, database: int, closing: bool, closed: bool)

  predicate ConnectionsClosed(database: int, connections: seq<Connection>)
    decreases |connections|
  {
    |connections| == 0 ||
      ((connections[0].database != database || connections[0].closed) && ConnectionsClosed(database, connections[1..]))
  }

  predicate UpgradeCanProceed(database: int, oldVersion: int, version: int, deleting: bool, notifications: int, connections: seq<Connection>) {
    (!deleting && version <= oldVersion) || (notifications == 0 && ConnectionsClosed(database, connections))
  }

  datatype LockMode = Exclusive | Shared
  datatype LockState = Queued | Granted | Unavailable
  datatype Request = LockRequest(id: int, name: int, mode: LockMode, state: LockState, queuePosition: int)
  datatype PromiseEdge = PromiseWait(holding: int, awaiting: int)

  predicate WaitsOnResource(a: Request, b: Request) {
    a.id != b.id && a.name == b.name && a.state == Queued &&
    ((b.state == Granted && (a.mode == Exclusive || b.mode == Exclusive)) ||
     (b.state == Queued && 0 <= b.queuePosition < a.queuePosition))
  }

  predicate DirectWait(a: Request, b: Request, promises: seq<PromiseEdge>) {
    WaitsOnResource(a, b) ||
    ((a.state == Granted || a.state == Unavailable) && PromiseWait(a.id, b.id) in promises)
  }

  predicate {:fuel 12, 13} Reaches(a: Request, target: int, requests: seq<Request>, promises: seq<PromiseEdge>, fuel: nat)
    decreases fuel, |requests| + 1
  {
    fuel > 0 && Visits(a, target, requests, requests, promises, fuel)
  }

  predicate {:fuel 32, 33} Visits(
    a: Request, target: int, requests: seq<Request>, choices: seq<Request>, promises: seq<PromiseEdge>, fuel: nat)
    requires 0 < fuel
    requires |choices| <= |requests|
    decreases fuel, |choices|
  {
    |choices| > 0 &&
    ((DirectWait(a, choices[0], promises) &&
      (choices[0].id == target || Reaches(choices[0], target, requests, promises, fuel - 1))) ||
      Visits(a, target, requests, choices[1..], promises, fuel))
  }

  predicate {:fuel 20, 21} AcyclicFor(id: int, requests: seq<Request>, origins: seq<Request>, promises: seq<PromiseEdge>)
    decreases |origins|
  {
    |origins| == 0 ||
    ((origins[0].id != id || !Reaches(origins[0], id, requests, promises, |requests|)) &&
      AcyclicFor(id, requests, origins[1..], promises))
  }

  predicate RequestDoesNotDeadlock(id: int, requests: seq<Request>, promises: seq<PromiseEdge>) {
    AcyclicFor(id, requests, requests, promises)
  }

  datatype Version = StorageVersion(cell: int, context: int, revision: int, value: int)

  predicate NoForeignChange(snapshot: Version, output: Version, between: seq<Version>)
    decreases |between|
  {
    |between| == 0 ||
      ((between[0].cell != snapshot.cell || between[0].context == snapshot.context ||
        between[0].revision <= snapshot.revision || between[0].revision >= output.revision) &&
        NoForeignChange(snapshot, output, between[1..]))
  }

  predicate SnapshotFresh(snapshot: Version, output: Version, currentValue: int, between: seq<Version>) {
    snapshot.cell != output.cell || snapshot.context != output.context ||
    snapshot.value == currentValue || output.value == currentValue ||
    NoForeignChange(snapshot, output, between)
  }
}
