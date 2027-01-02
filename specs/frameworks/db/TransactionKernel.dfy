// Database transaction, concurrency, fencing-token lock, and idempotency ledger kernel.
// Unbounded inductive proofs (zero assume, zero {:axiom}):
// 1. 2-worker interleaved schedules across ReadCommitted, RowLocked, AtomicConditional,
//    and OptimisticCas (safety for all schedules vs concrete ReadCommitted double-spend).
// 2. Connection pool & nested savepoint lifecycle (try/catch(rollback)/finally(release)
//    preserves leaked == {} and terminalQueries == 0; savepoint rollback keeps outer InTx).
// 3. Fencing-token distributed lock & TTL lease expiry (monotonic fencing tokens reject
//    stale-holder writes/releases after GC pause; unfenced writes or missing finally corrupt/leak).
// 4. Transactional webhook/job idempotency ledger (processed: set<string> + effectLog: seq<(string, int)>
//    executes every unique eventId at most once under arbitrary duplicate/reordered deliveries).
module DbTransactionKernel {
  datatype Option<T> = None | Some(value: T)

  // ---- 1. Real 2-worker concurrent schedule interleaving for TOCTOU & isolation ----

  datatype WorkerId = W1 | W2

  datatype Isolation =
    | ReadCommitted
    | RowLocked
    | AtomicConditional
    | OptimisticCas

  datatype WorkerPc = WIdle | WRead | WChecked | WDone | WAborted

  datatype WorkerState = WorkerState(
    pc: WorkerPc,
    amount: int,
    snapshotBalance: int,
    snapshotVersion: nat,
    hasLock: bool
  )

  datatype BankState = BankState(
    isolation: Isolation,
    balance: int,
    version: nat,
    lockHolder: Option<WorkerId>,
    w1: WorkerState,
    w2: WorkerState
  )

  function GetWorker(s: BankState, w: WorkerId): WorkerState
  {
    match w {
      case W1 => s.w1
      case W2 => s.w2
    }
  }

  function SetWorker(s: BankState, w: WorkerId, ws: WorkerState): BankState
  {
    match w {
      case W1 => BankState(s.isolation, s.balance, s.version, s.lockHolder, ws, s.w2)
      case W2 => BankState(s.isolation, s.balance, s.version, s.lockHolder, s.w1, ws)
    }
  }

  function InitBank(iso: Isolation, b0: int, amt1: int, amt2: int): BankState
  {
    BankState(
      iso,
      b0,
      0,
      None,
      WorkerState(WIdle, amt1, 0, 0, false),
      WorkerState(WIdle, amt2, 0, 0, false)
    )
  }

  function StepWorker(s: BankState, w: WorkerId): BankState
  {
    var ws := GetWorker(s, w);
    match ws.pc {
      case WIdle =>
        match s.isolation {
          case ReadCommitted =>
            SetWorker(s, w, WorkerState(WRead, ws.amount, s.balance, s.version, false))
          case RowLocked =>
            if s.lockHolder.None? then
              var locked := BankState(s.isolation, s.balance, s.version, Some(w), s.w1, s.w2);
              SetWorker(locked, w, WorkerState(WRead, ws.amount, s.balance, s.version, true))
            else
              s
          case AtomicConditional =>
            if s.balance >= ws.amount then
              var next := BankState(s.isolation, s.balance - ws.amount, s.version + 1, s.lockHolder, s.w1, s.w2);
              SetWorker(next, w, WorkerState(WDone, ws.amount, s.balance, s.version, ws.hasLock))
            else
              SetWorker(s, w, WorkerState(WAborted, ws.amount, s.balance, s.version, ws.hasLock))
          case OptimisticCas =>
            SetWorker(s, w, WorkerState(WRead, ws.amount, s.balance, s.version, false))
        }
      case WRead =>
        if ws.snapshotBalance >= ws.amount then
          SetWorker(s, w, WorkerState(WChecked, ws.amount, ws.snapshotBalance, ws.snapshotVersion, ws.hasLock))
        else
          var released := if ws.hasLock && s.lockHolder == Some(w) then None else s.lockHolder;
          var next := BankState(s.isolation, s.balance, s.version, released, s.w1, s.w2);
          SetWorker(next, w, WorkerState(WAborted, ws.amount, ws.snapshotBalance, ws.snapshotVersion, false))
      case WChecked =>
        match s.isolation {
          case ReadCommitted =>
            var next := BankState(s.isolation, s.balance - ws.amount, s.version + 1, s.lockHolder, s.w1, s.w2);
            SetWorker(next, w, WorkerState(WDone, ws.amount, ws.snapshotBalance, ws.snapshotVersion, ws.hasLock))
          case RowLocked =>
            if s.lockHolder == Some(w) && ws.hasLock then
              var next := BankState(s.isolation, s.balance - ws.amount, s.version + 1, None, s.w1, s.w2);
              SetWorker(next, w, WorkerState(WDone, ws.amount, ws.snapshotBalance, ws.snapshotVersion, false))
            else
              SetWorker(s, w, WorkerState(WAborted, ws.amount, ws.snapshotBalance, ws.snapshotVersion, false))
          case AtomicConditional =>
            if s.balance >= ws.amount then
              var next := BankState(s.isolation, s.balance - ws.amount, s.version + 1, s.lockHolder, s.w1, s.w2);
              SetWorker(next, w, WorkerState(WDone, ws.amount, ws.snapshotBalance, ws.snapshotVersion, ws.hasLock))
            else
              SetWorker(s, w, WorkerState(WAborted, ws.amount, ws.snapshotBalance, ws.snapshotVersion, ws.hasLock))
          case OptimisticCas =>
            if s.version == ws.snapshotVersion then
              var next := BankState(s.isolation, s.balance - ws.amount, s.version + 1, s.lockHolder, s.w1, s.w2);
              SetWorker(next, w, WorkerState(WDone, ws.amount, ws.snapshotBalance, ws.snapshotVersion, ws.hasLock))
            else
              SetWorker(s, w, WorkerState(WAborted, ws.amount, ws.snapshotBalance, ws.snapshotVersion, ws.hasLock))
        }
      case WDone => s
      case WAborted => s
    }
  }

  function RunSchedule(s: BankState, sched: seq<WorkerId>): BankState
    decreases |sched|
  {
    if |sched| == 0 then s
    else RunSchedule(StepWorker(s, sched[0]), sched[1..])
  }

  lemma RunScheduleCons(s: BankState, w: WorkerId, rest: seq<WorkerId>)
    ensures RunSchedule(s, [w] + rest) == RunSchedule(StepWorker(s, w), rest)
  {
    assert ([w] + rest)[0] == w;
    assert ([w] + rest)[1..] == rest;
  }

  predicate WorkerInv(s: BankState, w: WorkerId)
  {
    var ws := GetWorker(s, w);
    ws.amount > 0 &&
    (ws.hasLock <==> s.lockHolder == Some(w)) &&
    (ws.pc == WChecked ==> ws.snapshotBalance >= ws.amount) &&
    (s.isolation == RowLocked ==>
      ((ws.pc == WRead || ws.pc == WChecked) ==> ws.hasLock && s.lockHolder == Some(w)) &&
      (s.lockHolder == Some(w) ==> ws.snapshotBalance == s.balance && ws.snapshotVersion == s.version)) &&
    (s.isolation == OptimisticCas ==>
      ((ws.pc == WRead || ws.pc == WChecked) ==>
        ws.snapshotVersion <= s.version &&
        (s.version == ws.snapshotVersion ==> ws.snapshotBalance == s.balance)))
  }

  predicate BankInv(s: BankState)
  {
    s.balance >= 0 &&
    (s.isolation != RowLocked ==> s.lockHolder.None?) &&
    WorkerInv(s, W1) &&
    WorkerInv(s, W2)
  }

  lemma InitBankSafe(iso: Isolation, b0: int, amt1: int, amt2: int)
    requires iso != ReadCommitted
    requires b0 >= 0 && amt1 > 0 && amt2 > 0
    ensures BankInv(InitBank(iso, b0, amt1, amt2))
  {
  }

  lemma StepWorkerPreservesBankInv(s: BankState, w: WorkerId)
    requires BankInv(s)
    requires s.isolation != ReadCommitted
    ensures BankInv(StepWorker(s, w))
  {
  }

  lemma SchedulePreservesBankInv(s: BankState, sched: seq<WorkerId>)
    requires BankInv(s)
    requires s.isolation != ReadCommitted
    ensures var end := RunSchedule(s, sched);
            BankInv(end) && end.balance >= 0
    decreases |sched|
  {
    if |sched| > 0 {
      StepWorkerPreservesBankInv(s, sched[0]);
      SchedulePreservesBankInv(StepWorker(s, sched[0]), sched[1..]);
    }
  }

  lemma SafeIsolationMaintainsNonNegativeBalance(iso: Isolation, b0: int, amt1: int, amt2: int, sched: seq<WorkerId>)
    requires iso != ReadCommitted
    requires b0 >= 0 && amt1 > 0 && amt2 > 0
    ensures RunSchedule(InitBank(iso, b0, amt1, amt2), sched).balance >= 0
    ensures BankInv(RunSchedule(InitBank(iso, b0, amt1, amt2), sched))
  {
    InitBankSafe(iso, b0, amt1, amt2);
    SchedulePreservesBankInv(InitBank(iso, b0, amt1, amt2), sched);
  }

  lemma RowLockedMutualExclusion(s: BankState)
    requires BankInv(s)
    ensures !(s.w1.hasLock && s.w2.hasLock)
  {
  }

  // Concrete interleaved schedule under ReadCommitted that double-spends whenever
  // b0 >= amt1, b0 >= amt2, and b0 < amt1 + amt2.
  lemma ReadCommittedInterleavingDoubleSpends(b0: int, amt1: int, amt2: int)
    requires amt1 > 0 && amt2 > 0
    requires b0 >= amt1 && b0 >= amt2 && b0 < amt1 + amt2
    ensures var sched := [W1, W2, W1, W2, W1, W2];
            var end := RunSchedule(InitBank(ReadCommitted, b0, amt1, amt2), sched);
            end.balance == b0 - amt1 - amt2 && end.balance < 0 &&
            end.w1.pc == WDone && end.w2.pc == WDone
  {
    var s0 := InitBank(ReadCommitted, b0, amt1, amt2);
    var s1 := StepWorker(s0, W1);
    var s2 := StepWorker(s1, W2);
    var s3 := StepWorker(s2, W1);
    var s4 := StepWorker(s3, W2);
    var s5 := StepWorker(s4, W1);
    var s6 := StepWorker(s5, W2);
    assert [W1, W2, W1, W2, W1, W2] == [W1] + [W2, W1, W2, W1, W2];
    RunScheduleCons(s0, W1, [W2, W1, W2, W1, W2]);
    assert [W2, W1, W2, W1, W2] == [W2] + [W1, W2, W1, W2];
    RunScheduleCons(s1, W2, [W1, W2, W1, W2]);
    assert [W1, W2, W1, W2] == [W1] + [W2, W1, W2];
    RunScheduleCons(s2, W1, [W2, W1, W2]);
    assert [W2, W1, W2] == [W2] + [W1, W2];
    RunScheduleCons(s3, W2, [W1, W2]);
    assert [W1, W2] == [W1] + [W2];
    RunScheduleCons(s4, W1, [W2]);
    assert [W2] == [W2] + [];
    RunScheduleCons(s5, W2, []);
    assert s6.balance == b0 - amt1 - amt2;
    assert s6.w1.pc == WDone && s6.w2.pc == WDone;
  }

  // ---- 2. Real connection pool & nested savepoint lifecycle ----

  datatype TxPhase = Idle | InTx | Committed | RolledBack

  datatype PoolState = PoolState(
    checkedOut: map<nat, TxPhase>,
    savepointDepth: map<nat, nat>,
    leaked: set<nat>,
    terminalQueries: nat
  )

  datatype PoolOp =
    | Checkout(conn: nat)
    | BeginTx(conn: nat)
    | QueryTx(conn: nat)
    | QueryClient(conn: nat)
    | Savepoint(conn: nat)
    | ReleaseSavepoint(conn: nat)
    | RollbackSavepoint(conn: nat)
    | CommitTx(conn: nat)
    | RollbackTx(conn: nat)
    | ThrowInTx(conn: nat, hasRollbackHandler: bool)
    | ReleaseConn(conn: nat, hasFinallyRelease: bool)

  function InitPool(): PoolState
  {
    PoolState(map[], map[], {}, 0)
  }

  function DepthOf(p: PoolState, conn: nat): nat
  {
    if conn in p.savepointDepth then p.savepointDepth[conn] else 0
  }

  predicate IsTerminalPhase(ph: TxPhase)
  {
    ph.Committed? || ph.RolledBack?
  }

  function StepPool(p: PoolState, op: PoolOp): PoolState
  {
    match op {
      case Checkout(c) =>
        if c in p.checkedOut then p
        else PoolState(p.checkedOut[c := Idle], p.savepointDepth[c := 0], p.leaked, p.terminalQueries)
      case BeginTx(c) =>
        if c in p.checkedOut && p.checkedOut[c] != InTx then
          PoolState(p.checkedOut[c := InTx], p.savepointDepth[c := 0], p.leaked, p.terminalQueries)
        else
          p
      // A statement on a live connection can start an implicit transaction
      // after COMMIT. The client lease itself ends only on release.
      case QueryClient(c) =>
        if c in p.checkedOut then p
        else PoolState(p.checkedOut, p.savepointDepth, p.leaked, p.terminalQueries + 1)
      case QueryTx(c) =>
        if c in p.checkedOut && IsTerminalPhase(p.checkedOut[c]) then
          PoolState(p.checkedOut, p.savepointDepth, p.leaked, p.terminalQueries + 1)
        else
          p
      case Savepoint(c) =>
        if c in p.checkedOut && p.checkedOut[c] == InTx then
          PoolState(p.checkedOut, p.savepointDepth[c := DepthOf(p, c) + 1], p.leaked, p.terminalQueries)
        else
          p
      case ReleaseSavepoint(c) =>
        if c in p.checkedOut && p.checkedOut[c] == InTx && DepthOf(p, c) > 0 then
          PoolState(p.checkedOut, p.savepointDepth[c := DepthOf(p, c) - 1], p.leaked, p.terminalQueries)
        else
          p
      case RollbackSavepoint(c) =>
        if c in p.checkedOut && p.checkedOut[c] == InTx && DepthOf(p, c) > 0 then
          PoolState(p.checkedOut, p.savepointDepth[c := DepthOf(p, c) - 1], p.leaked, p.terminalQueries)
        else
          p
      case CommitTx(c) =>
        if c in p.checkedOut && p.checkedOut[c] == InTx then
          PoolState(p.checkedOut[c := Committed], p.savepointDepth[c := 0], p.leaked, p.terminalQueries)
        else
          p
      case RollbackTx(c) =>
        if c in p.checkedOut && p.checkedOut[c] == InTx then
          PoolState(p.checkedOut[c := RolledBack], p.savepointDepth[c := 0], p.leaked, p.terminalQueries)
        else
          p
      case ThrowInTx(c, hasRollbackHandler) =>
        if c in p.checkedOut && p.checkedOut[c] == InTx then
          if hasRollbackHandler then
            PoolState(p.checkedOut[c := RolledBack], p.savepointDepth[c := 0], p.leaked, p.terminalQueries)
          else
            PoolState(p.checkedOut, p.savepointDepth, p.leaked + {c}, p.terminalQueries)
        else
          p
      case ReleaseConn(c, hasFinallyRelease) =>
        if c !in p.checkedOut then p
        else if p.checkedOut[c] == InTx || !hasFinallyRelease then
          PoolState(p.checkedOut - {c}, p.savepointDepth - {c}, p.leaked + {c}, p.terminalQueries)
        else
          PoolState(p.checkedOut - {c}, p.savepointDepth - {c}, p.leaked, p.terminalQueries)
    }
  }

  function RunPoolTrace(p: PoolState, ops: seq<PoolOp>): PoolState
    decreases |ops|
  {
    if |ops| == 0 then p
    else RunPoolTrace(StepPool(p, ops[0]), ops[1..])
  }

  lemma RunPoolTraceCons(p: PoolState, op: PoolOp, rest: seq<PoolOp>)
    ensures RunPoolTrace(p, [op] + rest) == RunPoolTrace(StepPool(p, op), rest)
  {
    assert ([op] + rest)[0] == op;
    assert ([op] + rest)[1..] == rest;
  }

  predicate PoolInv(p: PoolState)
  {
    p.leaked == {} &&
    p.terminalQueries == 0 &&
    p.savepointDepth.Keys <= p.checkedOut.Keys &&
    (forall c :: c in p.checkedOut && p.checkedOut[c] != InTx ==> DepthOf(p, c) == 0)
  }

  // Structured try/catch(rollback)/finally(release) guard on a single pool operation.
  predicate IsSafePoolOp(p: PoolState, op: PoolOp)
  {
    match op {
      case QueryClient(c) => c in p.checkedOut
      case QueryTx(c) => !(c in p.checkedOut && IsTerminalPhase(p.checkedOut[c]))
      case ThrowInTx(_, hasRollbackHandler) => hasRollbackHandler
      case ReleaseConn(c, hasFinallyRelease) =>
        hasFinallyRelease && (c !in p.checkedOut || p.checkedOut[c] != InTx)
      case _ => true
    }
  }

  predicate IsSafePoolTrace(p: PoolState, ops: seq<PoolOp>)
    decreases |ops|
  {
    if |ops| == 0 then true
    else IsSafePoolOp(p, ops[0]) && IsSafePoolTrace(StepPool(p, ops[0]), ops[1..])
  }

  lemma StepPoolPreservesPoolInv(p: PoolState, op: PoolOp)
    requires PoolInv(p)
    requires IsSafePoolOp(p, op)
    ensures PoolInv(StepPool(p, op))
  {
  }

  lemma SafePoolTracePreservesInv(p: PoolState, ops: seq<PoolOp>)
    requires PoolInv(p)
    requires IsSafePoolTrace(p, ops)
    ensures var end := RunPoolTrace(p, ops);
            PoolInv(end) && end.leaked == {} && end.terminalQueries == 0
    decreases |ops|
  {
    if |ops| > 0 {
      StepPoolPreservesPoolInv(p, ops[0]);
      SafePoolTracePreservesInv(StepPool(p, ops[0]), ops[1..]);
    }
  }

  lemma TryCatchFinallyUnitOfWorkIsSafe(p: PoolState, conn: nat, throws: bool)
    requires PoolInv(p)
    requires conn !in p.checkedOut
    ensures throws ==>
      (var end := RunPoolTrace(p, [Checkout(conn), BeginTx(conn), QueryTx(conn), ThrowInTx(conn, true), ReleaseConn(conn, true)]);
       PoolInv(end) && end.leaked == {} && end.terminalQueries == 0 && conn !in end.checkedOut)
    ensures !throws ==>
      (var end := RunPoolTrace(p, [Checkout(conn), BeginTx(conn), QueryTx(conn), CommitTx(conn), ReleaseConn(conn, true)]);
       PoolInv(end) && end.leaked == {} && end.terminalQueries == 0 && conn !in end.checkedOut)
  {
    var p1 := StepPool(p, Checkout(conn));
    var p2 := StepPool(p1, BeginTx(conn));
    var p3 := StepPool(p2, QueryTx(conn));
    assert PoolInv(p1) && conn in p1.checkedOut && p1.checkedOut[conn] == Idle;
    assert PoolInv(p2) && conn in p2.checkedOut && p2.checkedOut[conn] == InTx;
    assert PoolInv(p3) && p3 == p2;
    if throws {
      var endOp := ThrowInTx(conn, true);
      var p4 := StepPool(p3, endOp);
      var p5 := StepPool(p4, ReleaseConn(conn, true));
      assert PoolInv(p4) && conn in p4.checkedOut && IsTerminalPhase(p4.checkedOut[conn]);
      assert PoolInv(p5) && conn !in p5.checkedOut;
      assert [Checkout(conn), BeginTx(conn), QueryTx(conn), endOp, ReleaseConn(conn, true)] == [Checkout(conn)] + [BeginTx(conn), QueryTx(conn), endOp, ReleaseConn(conn, true)];
      RunPoolTraceCons(p, Checkout(conn), [BeginTx(conn), QueryTx(conn), endOp, ReleaseConn(conn, true)]);
      assert [BeginTx(conn), QueryTx(conn), endOp, ReleaseConn(conn, true)] == [BeginTx(conn)] + [QueryTx(conn), endOp, ReleaseConn(conn, true)];
      RunPoolTraceCons(p1, BeginTx(conn), [QueryTx(conn), endOp, ReleaseConn(conn, true)]);
      assert [QueryTx(conn), endOp, ReleaseConn(conn, true)] == [QueryTx(conn)] + [endOp, ReleaseConn(conn, true)];
      RunPoolTraceCons(p2, QueryTx(conn), [endOp, ReleaseConn(conn, true)]);
      assert [endOp, ReleaseConn(conn, true)] == [endOp] + [ReleaseConn(conn, true)];
      RunPoolTraceCons(p3, endOp, [ReleaseConn(conn, true)]);
      assert [ReleaseConn(conn, true)] == [ReleaseConn(conn, true)] + [];
      RunPoolTraceCons(p4, ReleaseConn(conn, true), []);
    } else {
      var endOp := CommitTx(conn);
      var p4 := StepPool(p3, endOp);
      var p5 := StepPool(p4, ReleaseConn(conn, true));
      assert PoolInv(p4) && conn in p4.checkedOut && IsTerminalPhase(p4.checkedOut[conn]);
      assert PoolInv(p5) && conn !in p5.checkedOut;
      assert [Checkout(conn), BeginTx(conn), QueryTx(conn), endOp, ReleaseConn(conn, true)] == [Checkout(conn)] + [BeginTx(conn), QueryTx(conn), endOp, ReleaseConn(conn, true)];
      RunPoolTraceCons(p, Checkout(conn), [BeginTx(conn), QueryTx(conn), endOp, ReleaseConn(conn, true)]);
      assert [BeginTx(conn), QueryTx(conn), endOp, ReleaseConn(conn, true)] == [BeginTx(conn)] + [QueryTx(conn), endOp, ReleaseConn(conn, true)];
      RunPoolTraceCons(p1, BeginTx(conn), [QueryTx(conn), endOp, ReleaseConn(conn, true)]);
      assert [QueryTx(conn), endOp, ReleaseConn(conn, true)] == [QueryTx(conn)] + [endOp, ReleaseConn(conn, true)];
      RunPoolTraceCons(p2, QueryTx(conn), [endOp, ReleaseConn(conn, true)]);
      assert [endOp, ReleaseConn(conn, true)] == [endOp] + [ReleaseConn(conn, true)];
      RunPoolTraceCons(p3, endOp, [ReleaseConn(conn, true)]);
      assert [ReleaseConn(conn, true)] == [ReleaseConn(conn, true)] + [];
      RunPoolTraceCons(p4, ReleaseConn(conn, true), []);
    }
  }

  lemma NestedSavepointRollbackKeepsOuterTxOpen(p: PoolState, conn: nat)
    requires PoolInv(p)
    requires conn in p.checkedOut && p.checkedOut[conn] == InTx
    ensures var startDepth := DepthOf(p, conn);
            var end := RunPoolTrace(p, [Savepoint(conn), Savepoint(conn), RollbackSavepoint(conn), RollbackSavepoint(conn)]);
            PoolInv(end) &&
            conn in end.checkedOut &&
            end.checkedOut[conn] == InTx &&
            DepthOf(end, conn) == startDepth &&
            end.leaked == {}
  {
    var startDepth := DepthOf(p, conn);
    var p1 := StepPool(p, Savepoint(conn));
    assert conn in p1.checkedOut && p1.checkedOut[conn] == InTx && DepthOf(p1, conn) == startDepth + 1;
    var p2 := StepPool(p1, Savepoint(conn));
    assert conn in p2.checkedOut && p2.checkedOut[conn] == InTx && DepthOf(p2, conn) == startDepth + 2;
    var p3 := StepPool(p2, RollbackSavepoint(conn));
    assert conn in p3.checkedOut && p3.checkedOut[conn] == InTx && DepthOf(p3, conn) == startDepth + 1;
    var p4 := StepPool(p3, RollbackSavepoint(conn));
    assert conn in p4.checkedOut && p4.checkedOut[conn] == InTx && DepthOf(p4, conn) == startDepth;
    assert [Savepoint(conn), Savepoint(conn), RollbackSavepoint(conn), RollbackSavepoint(conn)] == [Savepoint(conn)] + [Savepoint(conn), RollbackSavepoint(conn), RollbackSavepoint(conn)];
    RunPoolTraceCons(p, Savepoint(conn), [Savepoint(conn), RollbackSavepoint(conn), RollbackSavepoint(conn)]);
    assert [Savepoint(conn), RollbackSavepoint(conn), RollbackSavepoint(conn)] == [Savepoint(conn)] + [RollbackSavepoint(conn), RollbackSavepoint(conn)];
    RunPoolTraceCons(p1, Savepoint(conn), [RollbackSavepoint(conn), RollbackSavepoint(conn)]);
    assert [RollbackSavepoint(conn), RollbackSavepoint(conn)] == [RollbackSavepoint(conn)] + [RollbackSavepoint(conn)];
    RunPoolTraceCons(p2, RollbackSavepoint(conn), [RollbackSavepoint(conn)]);
    assert [RollbackSavepoint(conn)] == [RollbackSavepoint(conn)] + [];
    RunPoolTraceCons(p3, RollbackSavepoint(conn), []);
  }

  // Value-stack semantics proving nested savepoint rollback restores the exact prior state.
  datatype SavepointStack = SavepointStack(current: int, stack: seq<int>)

  function PushSavepoint(s: SavepointStack): SavepointStack
  {
    SavepointStack(s.current, s.stack + [s.current])
  }

  function WriteInSavepoint(s: SavepointStack, nextVal: int): SavepointStack
  {
    SavepointStack(nextVal, s.stack)
  }

  function PopRollbackSavepoint(s: SavepointStack): SavepointStack
  {
    if |s.stack| == 0 then s
    else SavepointStack(s.stack[|s.stack| - 1], s.stack[..|s.stack| - 1])
  }

  lemma SavepointRollbackRestoresExactValue(s: SavepointStack, innerVal: int)
    ensures var saved := PushSavepoint(s);
            var mutated := WriteInSavepoint(saved, innerVal);
            PopRollbackSavepoint(mutated) == s
  {
    var saved := PushSavepoint(s);
    assert saved.stack == s.stack + [s.current];
    assert saved.stack[|saved.stack| - 1] == s.current;
    assert saved.stack[..|saved.stack| - 1] == s.stack;
  }

  lemma MissingRollbackOnThrowLeaksConn(conn: nat)
    ensures var end := RunPoolTrace(InitPool(), [Checkout(conn), BeginTx(conn), ThrowInTx(conn, false)]);
            conn in end.leaked && !PoolInv(end)
  {
    var p0 := InitPool();
    var p1 := StepPool(p0, Checkout(conn));
    var p2 := StepPool(p1, BeginTx(conn));
    var p3 := StepPool(p2, ThrowInTx(conn, false));
    assert [Checkout(conn), BeginTx(conn), ThrowInTx(conn, false)] == [Checkout(conn)] + [BeginTx(conn), ThrowInTx(conn, false)];
    RunPoolTraceCons(p0, Checkout(conn), [BeginTx(conn), ThrowInTx(conn, false)]);
    assert [BeginTx(conn), ThrowInTx(conn, false)] == [BeginTx(conn)] + [ThrowInTx(conn, false)];
    RunPoolTraceCons(p1, BeginTx(conn), [ThrowInTx(conn, false)]);
    assert [ThrowInTx(conn, false)] == [ThrowInTx(conn, false)] + [];
    RunPoolTraceCons(p2, ThrowInTx(conn, false), []);
    assert conn in p3.leaked;
  }

  lemma QueryAfterCommitViolatesPoolInv(conn: nat)
    ensures var end := RunPoolTrace(InitPool(), [Checkout(conn), BeginTx(conn), CommitTx(conn), QueryTx(conn)]);
            end.terminalQueries == 1 && !PoolInv(end)
  {
    var p0 := InitPool();
    var p1 := StepPool(p0, Checkout(conn));
    var p2 := StepPool(p1, BeginTx(conn));
    var p3 := StepPool(p2, CommitTx(conn));
    var p4 := StepPool(p3, QueryTx(conn));
    assert [Checkout(conn), BeginTx(conn), CommitTx(conn), QueryTx(conn)] == [Checkout(conn)] + [BeginTx(conn), CommitTx(conn), QueryTx(conn)];
    RunPoolTraceCons(p0, Checkout(conn), [BeginTx(conn), CommitTx(conn), QueryTx(conn)]);
    assert [BeginTx(conn), CommitTx(conn), QueryTx(conn)] == [BeginTx(conn)] + [CommitTx(conn), QueryTx(conn)];
    RunPoolTraceCons(p1, BeginTx(conn), [CommitTx(conn), QueryTx(conn)]);
    assert [CommitTx(conn), QueryTx(conn)] == [CommitTx(conn)] + [QueryTx(conn)];
    RunPoolTraceCons(p2, CommitTx(conn), [QueryTx(conn)]);
    assert [QueryTx(conn)] == [QueryTx(conn)] + [];
    RunPoolTraceCons(p3, QueryTx(conn), []);
    assert p4.terminalQueries == 1;
  }

  lemma QueryAfterRollbackViolatesPoolInv(conn: nat)
    ensures var end := RunPoolTrace(InitPool(), [Checkout(conn), BeginTx(conn), RollbackTx(conn), QueryTx(conn)]);
            end.terminalQueries == 1 && !PoolInv(end)
  {
    var p0 := InitPool();
    var p1 := StepPool(p0, Checkout(conn));
    var p2 := StepPool(p1, BeginTx(conn));
    var p3 := StepPool(p2, RollbackTx(conn));
    var p4 := StepPool(p3, QueryTx(conn));
    assert [Checkout(conn), BeginTx(conn), RollbackTx(conn), QueryTx(conn)] == [Checkout(conn)] + [BeginTx(conn), RollbackTx(conn), QueryTx(conn)];
    RunPoolTraceCons(p0, Checkout(conn), [BeginTx(conn), RollbackTx(conn), QueryTx(conn)]);
    assert [BeginTx(conn), RollbackTx(conn), QueryTx(conn)] == [BeginTx(conn)] + [RollbackTx(conn), QueryTx(conn)];
    RunPoolTraceCons(p1, BeginTx(conn), [RollbackTx(conn), QueryTx(conn)]);
    assert [RollbackTx(conn), QueryTx(conn)] == [RollbackTx(conn)] + [QueryTx(conn)];
    RunPoolTraceCons(p2, RollbackTx(conn), [QueryTx(conn)]);
    assert [QueryTx(conn)] == [QueryTx(conn)] + [];
    RunPoolTraceCons(p3, QueryTx(conn), []);
    assert p4.terminalQueries == 1;
  }

  lemma ReleasingOpenTxLeaksConn(conn: nat)
    ensures var end := RunPoolTrace(InitPool(), [Checkout(conn), BeginTx(conn), ReleaseConn(conn, true)]);
            conn in end.leaked && !PoolInv(end)
  {
    var p0 := InitPool();
    var p1 := StepPool(p0, Checkout(conn));
    var p2 := StepPool(p1, BeginTx(conn));
    var p3 := StepPool(p2, ReleaseConn(conn, true));
    assert [Checkout(conn), BeginTx(conn), ReleaseConn(conn, true)] == [Checkout(conn)] + [BeginTx(conn), ReleaseConn(conn, true)];
    RunPoolTraceCons(p0, Checkout(conn), [BeginTx(conn), ReleaseConn(conn, true)]);
    assert [BeginTx(conn), ReleaseConn(conn, true)] == [BeginTx(conn)] + [ReleaseConn(conn, true)];
    RunPoolTraceCons(p1, BeginTx(conn), [ReleaseConn(conn, true)]);
    assert [ReleaseConn(conn, true)] == [ReleaseConn(conn, true)] + [];
    RunPoolTraceCons(p2, ReleaseConn(conn, true), []);
    assert conn in p3.leaked;
  }

  // ---- 3. Real fencing-token distributed lock & TTL lease expiry ----

  datatype LockService = LockService(
    holder: Option<nat>,
    currentToken: nat,
    storageMaxToken: nat,
    staleWrites: nat
  )

  datatype LockEvent =
    | Acquire(client: nat)
    | ExpireLease
    | WriteFenced(client: nat, token: nat)
    | WriteUnfenced(client: nat, token: nat)
    | ReleaseFinally(client: nat, token: nat)
    | ThrowWithoutFinally(client: nat)

  function InitLockService(): LockService
  {
    LockService(None, 0, 0, 0)
  }

  function StepLock(ls: LockService, ev: LockEvent): LockService
  {
    match ev {
      case Acquire(client) =>
        if ls.holder.None? then
          LockService(Some(client), ls.currentToken + 1, ls.storageMaxToken, ls.staleWrites)
        else
          ls
      case ExpireLease =>
        LockService(None, ls.currentToken, ls.storageMaxToken, ls.staleWrites)
      case WriteFenced(_, token) =>
        if token <= ls.storageMaxToken || token > ls.currentToken then
          ls
        else
          LockService(ls.holder, ls.currentToken, token, ls.staleWrites)
      case WriteUnfenced(_, token) =>
        if token < ls.storageMaxToken then
          LockService(ls.holder, ls.currentToken, ls.storageMaxToken, ls.staleWrites + 1)
        else
          LockService(ls.holder, ls.currentToken, if token > ls.storageMaxToken then token else ls.storageMaxToken, ls.staleWrites)
      case ReleaseFinally(client, token) =>
        if ls.holder == Some(client) && ls.currentToken == token then
          LockService(None, ls.currentToken, ls.storageMaxToken, ls.staleWrites)
        else
          ls
      case ThrowWithoutFinally(_) =>
        ls
    }
  }

  function RunLockTrace(ls: LockService, events: seq<LockEvent>): LockService
    decreases |events|
  {
    if |events| == 0 then ls
    else RunLockTrace(StepLock(ls, events[0]), events[1..])
  }

  lemma RunLockTraceCons(ls: LockService, ev: LockEvent, rest: seq<LockEvent>)
    ensures RunLockTrace(ls, [ev] + rest) == RunLockTrace(StepLock(ls, ev), rest)
  {
    assert ([ev] + rest)[0] == ev;
    assert ([ev] + rest)[1..] == rest;
  }

  predicate LockInv(ls: LockService)
  {
    ls.storageMaxToken <= ls.currentToken &&
    ls.staleWrites == 0
  }

  predicate IsFencedEvent(ls: LockService, ev: LockEvent)
  {
    match ev {
      case WriteUnfenced(_, _) => false
      case ThrowWithoutFinally(_) => false
      case WriteFenced(_, token) => token <= ls.currentToken
      case _ => true
    }
  }

  predicate IsFencedTrace(ls: LockService, events: seq<LockEvent>)
    decreases |events|
  {
    if |events| == 0 then true
    else IsFencedEvent(ls, events[0]) && IsFencedTrace(StepLock(ls, events[0]), events[1..])
  }

  lemma FencedStepPreservesInv(ls: LockService, ev: LockEvent)
    requires LockInv(ls)
    requires IsFencedEvent(ls, ev)
    ensures var next := StepLock(ls, ev);
            LockInv(next) && next.currentToken >= ls.currentToken
  {
  }

  lemma FencedTracePreventsStaleWrites(ls: LockService, events: seq<LockEvent>)
    requires LockInv(ls)
    requires IsFencedTrace(ls, events)
    ensures var end := RunLockTrace(ls, events);
            LockInv(end) && end.staleWrites == 0 && end.currentToken >= ls.currentToken
    decreases |events|
  {
    if |events| > 0 {
      FencedStepPreservesInv(ls, events[0]);
      FencedTracePreventsStaleWrites(StepLock(ls, events[0]), events[1..]);
    }
  }

  lemma GcPauseFencingRejectsStaleHolder(c1: nat, c2: nat)
    ensures var trace := [
              Acquire(c1),
              ExpireLease,
              Acquire(c2),
              WriteFenced(c2, 2),
              WriteFenced(c1, 1),
              ReleaseFinally(c1, 1)
            ];
            var end := RunLockTrace(InitLockService(), trace);
            end.staleWrites == 0 &&
            end.storageMaxToken == 2 &&
            end.currentToken == 2 &&
            end.holder == Some(c2) &&
            LockInv(end)
  {
    var s0 := InitLockService();
    var s1 := StepLock(s0, Acquire(c1));
    var s2 := StepLock(s1, ExpireLease);
    var s3 := StepLock(s2, Acquire(c2));
    var s4 := StepLock(s3, WriteFenced(c2, 2));
    var s5 := StepLock(s4, WriteFenced(c1, 1));
    var s6 := StepLock(s5, ReleaseFinally(c1, 1));
    assert [Acquire(c1), ExpireLease, Acquire(c2), WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)] ==
           [Acquire(c1)] + [ExpireLease, Acquire(c2), WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)];
    RunLockTraceCons(s0, Acquire(c1), [ExpireLease, Acquire(c2), WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)]);
    assert [ExpireLease, Acquire(c2), WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)] ==
           [ExpireLease] + [Acquire(c2), WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)];
    RunLockTraceCons(s1, ExpireLease, [Acquire(c2), WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)]);
    assert [Acquire(c2), WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)] ==
           [Acquire(c2)] + [WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)];
    RunLockTraceCons(s2, Acquire(c2), [WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)]);
    assert [WriteFenced(c2, 2), WriteFenced(c1, 1), ReleaseFinally(c1, 1)] ==
           [WriteFenced(c2, 2)] + [WriteFenced(c1, 1), ReleaseFinally(c1, 1)];
    RunLockTraceCons(s3, WriteFenced(c2, 2), [WriteFenced(c1, 1), ReleaseFinally(c1, 1)]);
    assert [WriteFenced(c1, 1), ReleaseFinally(c1, 1)] == [WriteFenced(c1, 1)] + [ReleaseFinally(c1, 1)];
    RunLockTraceCons(s4, WriteFenced(c1, 1), [ReleaseFinally(c1, 1)]);
    assert [ReleaseFinally(c1, 1)] == [ReleaseFinally(c1, 1)] + [];
    RunLockTraceCons(s5, ReleaseFinally(c1, 1), []);
    assert s6.staleWrites == 0 && s6.storageMaxToken == 2 && s6.currentToken == 2 && s6.holder == Some(c2);
  }

  lemma UnfencedWriteCorruptsAfterGcPause(c1: nat, c2: nat)
    ensures var trace := [
              Acquire(c1),
              ExpireLease,
              Acquire(c2),
              WriteFenced(c2, 2),
              WriteUnfenced(c1, 1)
            ];
            var end := RunLockTrace(InitLockService(), trace);
            end.staleWrites == 1 && !LockInv(end)
  {
    var s0 := InitLockService();
    var s1 := StepLock(s0, Acquire(c1));
    var s2 := StepLock(s1, ExpireLease);
    var s3 := StepLock(s2, Acquire(c2));
    var s4 := StepLock(s3, WriteFenced(c2, 2));
    var s5 := StepLock(s4, WriteUnfenced(c1, 1));
    assert [Acquire(c1), ExpireLease, Acquire(c2), WriteFenced(c2, 2), WriteUnfenced(c1, 1)] ==
           [Acquire(c1)] + [ExpireLease, Acquire(c2), WriteFenced(c2, 2), WriteUnfenced(c1, 1)];
    RunLockTraceCons(s0, Acquire(c1), [ExpireLease, Acquire(c2), WriteFenced(c2, 2), WriteUnfenced(c1, 1)]);
    assert [ExpireLease, Acquire(c2), WriteFenced(c2, 2), WriteUnfenced(c1, 1)] ==
           [ExpireLease] + [Acquire(c2), WriteFenced(c2, 2), WriteUnfenced(c1, 1)];
    RunLockTraceCons(s1, ExpireLease, [Acquire(c2), WriteFenced(c2, 2), WriteUnfenced(c1, 1)]);
    assert [Acquire(c2), WriteFenced(c2, 2), WriteUnfenced(c1, 1)] ==
           [Acquire(c2)] + [WriteFenced(c2, 2), WriteUnfenced(c1, 1)];
    RunLockTraceCons(s2, Acquire(c2), [WriteFenced(c2, 2), WriteUnfenced(c1, 1)]);
    assert [WriteFenced(c2, 2), WriteUnfenced(c1, 1)] == [WriteFenced(c2, 2)] + [WriteUnfenced(c1, 1)];
    RunLockTraceCons(s3, WriteFenced(c2, 2), [WriteUnfenced(c1, 1)]);
    assert [WriteUnfenced(c1, 1)] == [WriteUnfenced(c1, 1)] + [];
    RunLockTraceCons(s4, WriteUnfenced(c1, 1), []);
    assert s5.staleWrites == 1;
  }

  lemma MissingFinallyLeaksLease(c: nat)
    ensures var end := RunLockTrace(InitLockService(), [Acquire(c), ThrowWithoutFinally(c)]);
            end.holder == Some(c)
  {
    var s0 := InitLockService();
    var s1 := StepLock(s0, Acquire(c));
    var s2 := StepLock(s1, ThrowWithoutFinally(c));
    assert [Acquire(c), ThrowWithoutFinally(c)] == [Acquire(c)] + [ThrowWithoutFinally(c)];
    RunLockTraceCons(s0, Acquire(c), [ThrowWithoutFinally(c)]);
    assert [ThrowWithoutFinally(c)] == [ThrowWithoutFinally(c)] + [];
    RunLockTraceCons(s1, ThrowWithoutFinally(c), []);
    assert s2.holder == Some(c);
  }

  lemma FinallyReleaseFreesLease(c: nat)
    ensures var end := RunLockTrace(InitLockService(), [Acquire(c), ReleaseFinally(c, 1)]);
            end.holder.None? && end.currentToken == 1 && LockInv(end)
  {
    var s0 := InitLockService();
    var s1 := StepLock(s0, Acquire(c));
    var s2 := StepLock(s1, ReleaseFinally(c, 1));
    assert [Acquire(c), ReleaseFinally(c, 1)] == [Acquire(c)] + [ReleaseFinally(c, 1)];
    RunLockTraceCons(s0, Acquire(c), [ReleaseFinally(c, 1)]);
    assert [ReleaseFinally(c, 1)] == [ReleaseFinally(c, 1)] + [];
    RunLockTraceCons(s1, ReleaseFinally(c, 1), []);
    assert s2.holder.None? && s2.currentToken == 1;
  }

  // ---- 4. Real webhook/job idempotency ledger ----

  datatype Delivery = Delivery(eventId: string, payload: int)

  datatype LedgerState = LedgerState(
    processed: set<string>,
    effectLog: seq<(string, int)>
  )

  function InitLedger(): LedgerState
  {
    LedgerState({}, [])
  }

  function CountEventId(log: seq<(string, int)>, target: string): nat
    decreases |log|
  {
    if |log| == 0 then 0
    else (if log[0].0 == target then 1 else 0) + CountEventId(log[1..], target)
  }

  ghost predicate LedgerInv(s: LedgerState)
  {
    (forall eid :: eid in s.processed <==> CountEventId(s.effectLog, eid) == 1) &&
    (forall eid :: eid !in s.processed ==> CountEventId(s.effectLog, eid) == 0)
  }

  function DeliverWithLedger(s: LedgerState, d: Delivery): LedgerState
  {
    if d.eventId in s.processed then s
    else LedgerState(s.processed + {d.eventId}, s.effectLog + [(d.eventId, d.payload)])
  }

  function DeliverWithoutLedger(s: LedgerState, d: Delivery): LedgerState
  {
    LedgerState(s.processed, s.effectLog + [(d.eventId, d.payload)])
  }

  function RunDeliveriesWithLedger(s: LedgerState, ds: seq<Delivery>): LedgerState
    decreases |ds|
  {
    if |ds| == 0 then s
    else RunDeliveriesWithLedger(DeliverWithLedger(s, ds[0]), ds[1..])
  }

  function RunDeliveriesWithoutLedger(s: LedgerState, ds: seq<Delivery>): LedgerState
    decreases |ds|
  {
    if |ds| == 0 then s
    else RunDeliveriesWithoutLedger(DeliverWithoutLedger(s, ds[0]), ds[1..])
  }

  lemma RunDeliveriesWithLedgerCons(s: LedgerState, d: Delivery, rest: seq<Delivery>)
    ensures RunDeliveriesWithLedger(s, [d] + rest) == RunDeliveriesWithLedger(DeliverWithLedger(s, d), rest)
  {
    assert ([d] + rest)[0] == d;
    assert ([d] + rest)[1..] == rest;
  }

  lemma RunDeliveriesWithoutLedgerCons(s: LedgerState, d: Delivery, rest: seq<Delivery>)
    ensures RunDeliveriesWithoutLedger(s, [d] + rest) == RunDeliveriesWithoutLedger(DeliverWithoutLedger(s, d), rest)
  {
    assert ([d] + rest)[0] == d;
    assert ([d] + rest)[1..] == rest;
  }

  lemma CountEventIdAppend(log: seq<(string, int)>, entry: (string, int), target: string)
    ensures CountEventId(log + [entry], target) ==
            CountEventId(log, target) + (if entry.0 == target then 1 else 0)
    decreases |log|
  {
    if |log| == 0 {
      assert log + [entry] == [entry];
    } else {
      assert (log + [entry])[0] == log[0];
      assert (log + [entry])[1..] == log[1..] + [entry];
      CountEventIdAppend(log[1..], entry, target);
    }
  }

  lemma DeliverWithLedgerPreservesInv(s: LedgerState, d: Delivery)
    requires LedgerInv(s)
    ensures var next := DeliverWithLedger(s, d);
            LedgerInv(next) &&
            d.eventId in next.processed &&
            s.processed <= next.processed
  {
    if d.eventId !in s.processed {
      var next := DeliverWithLedger(s, d);
      forall eid
        ensures (eid in next.processed <==> CountEventId(next.effectLog, eid) == 1)
        ensures (eid !in next.processed ==> CountEventId(next.effectLog, eid) == 0)
      {
        CountEventIdAppend(s.effectLog, (d.eventId, d.payload), eid);
      }
    }
  }

  lemma TransactionalLedgerAtMostOnce(s: LedgerState, ds: seq<Delivery>, eid: string)
    requires LedgerInv(s)
    ensures var end := RunDeliveriesWithLedger(s, ds);
            LedgerInv(end) &&
            CountEventId(end.effectLog, eid) <= 1 &&
            s.processed <= end.processed
    decreases |ds|
  {
    if |ds| > 0 {
      DeliverWithLedgerPreservesInv(s, ds[0]);
      TransactionalLedgerAtMostOnce(DeliverWithLedger(s, ds[0]), ds[1..], eid);
    }
  }

  lemma TransactionalLedgerExecutesDeliveredOnce(s: LedgerState, ds: seq<Delivery>, i: nat)
    requires LedgerInv(s)
    requires i < |ds|
    ensures var end := RunDeliveriesWithLedger(s, ds);
            ds[i].eventId in end.processed &&
            CountEventId(end.effectLog, ds[i].eventId) == 1
    decreases |ds|
  {
    DeliverWithLedgerPreservesInv(s, ds[0]);
    if i == 0 {
      TransactionalLedgerAtMostOnce(DeliverWithLedger(s, ds[0]), ds[1..], ds[0].eventId);
    } else {
      TransactionalLedgerExecutesDeliveredOnce(DeliverWithLedger(s, ds[0]), ds[1..], i - 1);
    }
  }

  lemma DeliverCount(s: LedgerState, d: Delivery, target: string)
    ensures CountEventId(DeliverWithLedger(s, d).effectLog, target) ==
            CountEventId(s.effectLog, target) + (if d.eventId !in s.processed && d.eventId == target then 1 else 0)
  {
    if d.eventId !in s.processed {
      CountEventIdAppend(s.effectLog, (d.eventId, d.payload), target);
    }
  }

  lemma Run4Ledger(s0: LedgerState, d1: Delivery, d2: Delivery, d3: Delivery, d4: Delivery)
    ensures RunDeliveriesWithLedger(s0, [d1, d2, d3, d4]) ==
            DeliverWithLedger(DeliverWithLedger(DeliverWithLedger(DeliverWithLedger(s0, d1), d2), d3), d4)
  {
    var s1 := DeliverWithLedger(s0, d1);
    var s2 := DeliverWithLedger(s1, d2);
    var s3 := DeliverWithLedger(s2, d3);
    assert [d1, d2, d3, d4] == [d1] + [d2, d3, d4];
    RunDeliveriesWithLedgerCons(s0, d1, [d2, d3, d4]);
    assert [d2, d3, d4] == [d2] + [d3, d4];
    RunDeliveriesWithLedgerCons(s1, d2, [d3, d4]);
    assert [d3, d4] == [d3] + [d4];
    RunDeliveriesWithLedgerCons(s2, d3, [d4]);
    assert [d4] == [d4] + [];
    RunDeliveriesWithLedgerCons(s3, d4, []);
  }

  lemma DeliverTwoCount(e1: string, p1: int, e2: string, p2: int)
    requires e1 != e2
    ensures var d1 := Delivery(e1, p1);
            var d2 := Delivery(e2, p2);
            var r := DeliverWithLedger(DeliverWithLedger(DeliverWithLedger(DeliverWithLedger(InitLedger(), d1), d2), d1), d2);
            r.processed == {e1, e2} &&
            CountEventId(r.effectLog, e1) == 1 &&
            CountEventId(r.effectLog, e2) == 1
  {
    var d1 := Delivery(e1, p1);
    var d2 := Delivery(e2, p2);
    var s0 := InitLedger();
    var s1 := DeliverWithLedger(s0, d1);
    var s2 := DeliverWithLedger(s1, d2);
    var s3 := DeliverWithLedger(s2, d1);
    DeliverCount(s0, d1, e1);
    DeliverCount(s0, d1, e2);
    DeliverCount(s1, d2, e1);
    DeliverCount(s1, d2, e2);
    DeliverCount(s2, d1, e1);
    DeliverCount(s2, d1, e2);
    DeliverCount(s3, d2, e1);
    DeliverCount(s3, d2, e2);
  }

  lemma DeliverReorderedTwoCount(e1: string, p1: int, e2: string, p2: int)
    requires e1 != e2
    ensures var d1 := Delivery(e1, p1);
            var d2 := Delivery(e2, p2);
            var r := DeliverWithLedger(DeliverWithLedger(DeliverWithLedger(DeliverWithLedger(InitLedger(), d2), d1), d1), d2);
            r.processed == {e1, e2} &&
            CountEventId(r.effectLog, e1) == 1 &&
            CountEventId(r.effectLog, e2) == 1
  {
    var d1 := Delivery(e1, p1);
    var d2 := Delivery(e2, p2);
    var s0 := InitLedger();
    var s1 := DeliverWithLedger(s0, d2);
    var s2 := DeliverWithLedger(s1, d1);
    var s3 := DeliverWithLedger(s2, d1);
    DeliverCount(s0, d2, e1);
    DeliverCount(s0, d2, e2);
    DeliverCount(s1, d1, e1);
    DeliverCount(s1, d1, e2);
    DeliverCount(s2, d1, e1);
    DeliverCount(s2, d1, e2);
    DeliverCount(s3, d2, e1);
    DeliverCount(s3, d2, e2);
  }

  lemma LedgerIdempotentUnderRedeliveryAndReorder(e1: string, p1: int, e2: string, p2: int)
    requires e1 != e2
    ensures var d1 := Delivery(e1, p1);
            var d2 := Delivery(e2, p2);
            var r1 := RunDeliveriesWithLedger(InitLedger(), [d1, d2, d1, d2]);
            var r2 := RunDeliveriesWithLedger(InitLedger(), [d2, d1, d1, d2]);
            r1.processed == r2.processed &&
            r1.processed == {e1, e2} &&
            CountEventId(r1.effectLog, e1) == 1 &&
            CountEventId(r1.effectLog, e2) == 1 &&
            CountEventId(r2.effectLog, e1) == 1 &&
            CountEventId(r2.effectLog, e2) == 1
  {
    var d1 := Delivery(e1, p1);
    var d2 := Delivery(e2, p2);
    Run4Ledger(InitLedger(), d1, d2, d1, d2);
    Run4Ledger(InitLedger(), d2, d1, d1, d2);
    DeliverTwoCount(e1, p1, e2, p2);
    DeliverReorderedTwoCount(e1, p1, e2, p2);
  }

  lemma NoLedgerDuplicatesOnRedelivery(s: LedgerState, d: Delivery)
    ensures var end := RunDeliveriesWithoutLedger(s, [d, d]);
            CountEventId(end.effectLog, d.eventId) == CountEventId(s.effectLog, d.eventId) + 2
  {
    var s1 := DeliverWithoutLedger(s, d);
    var s2 := DeliverWithoutLedger(s1, d);
    assert [d, d] == [d] + [d];
    RunDeliveriesWithoutLedgerCons(s, d, [d]);
    assert [d] == [d] + [];
    RunDeliveriesWithoutLedgerCons(s1, d, []);
    CountEventIdAppend(s.effectLog, (d.eventId, d.payload), d.eventId);
    CountEventIdAppend(s1.effectLog, (d.eventId, d.payload), d.eventId);
  }
}
