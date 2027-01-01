// Prisma ORM correctness, isolation, concurrency, and field-projection kernel.
// Unbounded inductive proofs (zero assume, zero {:axiom}):
// 1. Relational table + shadow tx overlay buffer (outerDb, txOverlay, txDeleted):
//    TxScoped-only ops leave outerDb byte-for-byte unchanged on Rollback and merge
//    atomically on Commit; OuterClient writes mutate outerDb and survive Rollback.
// 2. Multi-tenant relational table & WhereClause semantics: TenantScoped(callerTenant)
//    and CompositeUnique(callerTenant, key) leave every foreign row unchanged; Unscoped
//    mutates foreign rows whenever present.
// 3. 2-worker interleaved findUnique + create vs Upsert / CreateWithP2002Retry against
//    uniqueKeys: map<int, nat>; [W1_Find, W2_Find, W1_Create, W2_Create] collides.
// 4. Schema field-projection set algebra (Full | Select(s) | Omit(o)) characterizing
//    exact sensitive-field non-exposure iff conditions.
module PrismaKernel {
  // ---- 1. Real relational table + shadow tx overlay buffer ----

  datatype Row = Row(id: nat, val: int, active: bool)

  datatype TxClientKind = TxScoped | OuterClient

  datatype TxOp =
    | TxWrite(client: TxClientKind, row: Row)
    | TxDelete(client: TxClientKind, id: nat)

  datatype TxOverlayState = TxOverlayState(
    outerDb: map<nat, Row>,
    txOverlay: map<nat, Row>,
    txDeleted: set<nat>
  )

  function InitTxOverlay(outerDb: map<nat, Row>): TxOverlayState
  {
    TxOverlayState(outerDb, map[], {})
  }

  function ApplyTxOp(s: TxOverlayState, op: TxOp): TxOverlayState
  {
    match op {
      case TxWrite(TxScoped, r) =>
        TxOverlayState(s.outerDb, s.txOverlay[r.id := r], s.txDeleted - {r.id})
      case TxDelete(TxScoped, id) =>
        TxOverlayState(s.outerDb, s.txOverlay - {id}, s.txDeleted + {id})
      case TxWrite(OuterClient, r) =>
        TxOverlayState(s.outerDb[r.id := r], s.txOverlay, s.txDeleted)
      case TxDelete(OuterClient, id) =>
        TxOverlayState(s.outerDb - {id}, s.txOverlay, s.txDeleted)
    }
  }

  function RunTxOps(s: TxOverlayState, ops: seq<TxOp>): TxOverlayState
    decreases |ops|
  {
    if |ops| == 0 then s
    else RunTxOps(ApplyTxOp(s, ops[0]), ops[1..])
  }

  function ApplyDirect(db: map<nat, Row>, op: TxOp): map<nat, Row>
  {
    match op {
      case TxWrite(_, r) => db[r.id := r]
      case TxDelete(_, id) => db - {id}
    }
  }

  function RunDirect(db: map<nat, Row>, ops: seq<TxOp>): map<nat, Row>
    decreases |ops|
  {
    if |ops| == 0 then db
    else RunDirect(ApplyDirect(db, ops[0]), ops[1..])
  }

  function MergeOverlay(base: map<nat, Row>, overlay: map<nat, Row>, deleted: set<nat>): map<nat, Row>
  {
    map k | k in (base.Keys + overlay.Keys) - deleted ::
      if k in overlay then overlay[k] else base[k]
  }

  function RollbackTx(s: TxOverlayState): TxOverlayState
  {
    TxOverlayState(s.outerDb, map[], {})
  }

  function CommitTx(s: TxOverlayState): TxOverlayState
  {
    TxOverlayState(MergeOverlay(s.outerDb, s.txOverlay, s.txDeleted), map[], {})
  }

  predicate AllTxScoped(ops: seq<TxOp>)
    decreases |ops|
  {
    if |ops| == 0 then true
    else ops[0].client == TxScoped && AllTxScoped(ops[1..])
  }

  datatype TxSourceOp = ReadThrough(origin: TxClientKind) | WriteThrough(op: TxOp)

  function SourceClient(op: TxSourceOp): TxClientKind
  {
    match op {
      case ReadThrough(client) => client
      case WriteThrough(write) => write.client
    }
  }

  predicate AllSourceOpsScoped(ops: seq<TxSourceOp>)
    decreases |ops|
  {
    |ops| == 0 || (SourceClient(ops[0]) == TxScoped && AllSourceOpsScoped(ops[1..]))
  }

  lemma MergeOverlayWrite(base: map<nat, Row>, overlay: map<nat, Row>, deleted: set<nat>, r: Row)
    ensures MergeOverlay(base, overlay[r.id := r], deleted - {r.id}) ==
            MergeOverlay(base, overlay, deleted)[r.id := r]
  {
  }

  lemma MergeOverlayDelete(base: map<nat, Row>, overlay: map<nat, Row>, deleted: set<nat>, id: nat)
    ensures MergeOverlay(base, overlay - {id}, deleted + {id}) ==
            MergeOverlay(base, overlay, deleted) - {id}
  {
  }

  lemma TxScopedOpsLeaveOuterDbUnchanged(s: TxOverlayState, ops: seq<TxOp>)
    requires AllTxScoped(ops)
    ensures var end := RunTxOps(s, ops);
            end.outerDb == s.outerDb &&
            RollbackTx(end).outerDb == s.outerDb &&
            RollbackTx(end).txOverlay == map[] &&
            RollbackTx(end).txDeleted == {}
    decreases |ops|
  {
    if |ops| > 0 {
      TxScopedOpsLeaveOuterDbUnchanged(ApplyTxOp(s, ops[0]), ops[1..]);
    }
  }

  lemma TxScopedOpsCommitAtomically(s: TxOverlayState, ops: seq<TxOp>)
    requires AllTxScoped(ops)
    ensures var end := RunTxOps(s, ops);
            CommitTx(end).outerDb == RunDirect(MergeOverlay(s.outerDb, s.txOverlay, s.txDeleted), ops) &&
            CommitTx(end).txOverlay == map[] &&
            CommitTx(end).txDeleted == {}
    decreases |ops|
  {
    if |ops| > 0 {
      match ops[0] {
        case TxWrite(TxScoped, r) =>
          MergeOverlayWrite(s.outerDb, s.txOverlay, s.txDeleted, r);
        case TxDelete(TxScoped, id) =>
          MergeOverlayDelete(s.outerDb, s.txOverlay, s.txDeleted, id);
      }
      TxScopedOpsCommitAtomically(ApplyTxOp(s, ops[0]), ops[1..]);
    }
  }

  lemma TxScopedFromCleanDbCommitsExactDirect(outerDb: map<nat, Row>, ops: seq<TxOp>)
    requires AllTxScoped(ops)
    ensures CommitTx(RunTxOps(InitTxOverlay(outerDb), ops)).outerDb == RunDirect(outerDb, ops)
    ensures RollbackTx(RunTxOps(InitTxOverlay(outerDb), ops)).outerDb == outerDb
  {
    assert MergeOverlay(outerDb, map[], {}) == outerDb;
    TxScopedOpsCommitAtomically(InitTxOverlay(outerDb), ops);
    TxScopedOpsLeaveOuterDbUnchanged(InitTxOverlay(outerDb), ops);
  }

  lemma OuterWriteSurvivesRollback(s: TxOverlayState, r: Row)
    ensures var rb := RollbackTx(ApplyTxOp(s, TxWrite(OuterClient, r)));
            r.id in rb.outerDb && rb.outerDb[r.id] == r &&
            ((r.id !in s.outerDb || s.outerDb[r.id] != r) ==> rb.outerDb != s.outerDb)
  {
  }

  lemma OuterDeleteSurvivesRollback(s: TxOverlayState, id: nat)
    ensures var rb := RollbackTx(ApplyTxOp(s, TxDelete(OuterClient, id)));
            id !in rb.outerDb &&
            (id in s.outerDb ==> rb.outerDb != s.outerDb)
  {
  }

  lemma EscapedWriteInSequenceSurvivesRollback(outerDb: map<nat, Row>, prefix: seq<TxOp>, r: Row, suffix: seq<TxOp>)
    requires AllTxScoped(prefix)
    requires AllTxScoped(suffix)
    ensures var s1 := RunTxOps(InitTxOverlay(outerDb), prefix);
            var s2 := ApplyTxOp(s1, TxWrite(OuterClient, r));
            var rb := RollbackTx(RunTxOps(s2, suffix));
            r.id in rb.outerDb && rb.outerDb[r.id] == r
  {
    var s1 := RunTxOps(InitTxOverlay(outerDb), prefix);
    var s2 := ApplyTxOp(s1, TxWrite(OuterClient, r));
    TxScopedOpsLeaveOuterDbUnchanged(s2, suffix);
  }

  // ---- 2. Real multi-tenant relational table & WhereClause semantics ----

  datatype TenantRow = TenantRow(
    id: nat,
    tenantId: nat,
    uniqueKey: int,
    val: int
  )

  datatype WhereClause =
    | Unscoped
    | TenantScoped(callerTenant: nat)
    | CompositeUnique(callerTenant: nat, key: int)

  predicate MatchesWhere(r: TenantRow, w: WhereClause)
  {
    match w {
      case Unscoped => true
      case TenantScoped(t) => r.tenantId == t
      case CompositeUnique(t, k) => r.tenantId == t && r.uniqueKey == k
    }
  }

  function ApplyMutation(table: map<nat, TenantRow>, w: WhereClause, newVal: int): map<nat, TenantRow>
  {
    map id | id in table ::
      if MatchesWhere(table[id], w) then
        TenantRow(table[id].id, table[id].tenantId, table[id].uniqueKey, newVal)
      else
        table[id]
  }

  function ApplyDelete(table: map<nat, TenantRow>, w: WhereClause): map<nat, TenantRow>
  {
    map id | id in table && !MatchesWhere(table[id], w) :: table[id]
  }

  lemma ScopedMutationProtectsAllForeignRows(table: map<nat, TenantRow>, w: WhereClause, newVal: int, id: nat)
    requires !w.Unscoped?
    requires id in table
    requires table[id].tenantId != w.callerTenant
    ensures id in ApplyMutation(table, w, newVal)
    ensures ApplyMutation(table, w, newVal)[id] == table[id]
    ensures id in ApplyDelete(table, w)
    ensures ApplyDelete(table, w)[id] == table[id]
  {
  }

  lemma ScopedMutationUpdatesMatchingRow(table: map<nat, TenantRow>, w: WhereClause, newVal: int, id: nat)
    requires id in table
    requires MatchesWhere(table[id], w)
    ensures ApplyMutation(table, w, newVal)[id].val == newVal
    ensures id !in ApplyDelete(table, w)
  {
  }

  lemma UnscopedMutationCorruptsForeignRow(table: map<nat, TenantRow>, callerTenant: nat, foreignId: nat, newVal: int)
    requires foreignId in table
    requires table[foreignId].tenantId != callerTenant
    requires table[foreignId].val != newVal
    ensures ApplyMutation(table, Unscoped, newVal)[foreignId].val == newVal
    ensures ApplyMutation(table, Unscoped, newVal)[foreignId] != table[foreignId]
    ensures foreignId !in ApplyDelete(table, Unscoped)
  {
  }

  // Three outcomes distinguish an omitted Prisma selector from false.
  datatype WhereResult = Omitted | Rejected | Matched
  datatype SourceWhere =
    | FieldEquals(column: nat, value: int)
    | WhereAnd(parts: seq<SourceWhere>)
    | WhereOr(parts: seq<SourceWhere>)
    | WhereNot(inner: SourceWhere)

  function PrismaWhere(row: map<nat, int>, filter: SourceWhere): WhereResult
    decreases filter, 0
  {
    match filter {
      case FieldEquals(c, v) =>
        if v == -1 then Omitted else if c in row && row[c] == v then Matched else Rejected
      case WhereAnd(parts) => PrismaWhereGroup(row, parts, false)
      case WhereOr(parts) => OrWhereResult(PrismaWhereGroup(row, parts, true))
      case WhereNot(inner) => NotWhereResult(PrismaWhere(row, inner))
    }
  }

  function PrismaWhereGroup(row: map<nat, int>, parts: seq<SourceWhere>, disjoin: bool): WhereResult
    decreases parts, 1
  {
    if |parts| == 0 then Omitted
    else CombineWhereResult(PrismaWhere(row, parts[0]), PrismaWhereGroup(row, parts[1..], disjoin), disjoin)
  }

  function OrWhereResult(r: WhereResult): WhereResult
  {
    if r.Omitted? then Rejected else r
  }

  function NotWhereResult(r: WhereResult): WhereResult
  {
    match r {
      case Omitted => Omitted
      case Rejected => Matched
      case Matched => Rejected
    }
  }

  function CombineWhereResult(head: WhereResult, tail: WhereResult, disjoin: bool): WhereResult
  {
    if head.Omitted? then tail
    else if tail.Omitted? then head
    else if disjoin then (if head.Matched? || tail.Matched? then Matched else Rejected)
    else if head.Rejected? || tail.Rejected? then Rejected else Matched
  }

  // ---- 3. Real 2-worker interleaved findUnique + create vs upsert / P2002 retry ----

  datatype CreateStrategy =
    | FindThenCreate
    | Upsert
    | CreateWithP2002Retry

  datatype RaceStep = W1_Find | W2_Find | W1_Create | W2_Create

  datatype CreateWorkerPc = CIdle | CFoundNull | CFoundRow | CDone | CConflictP2002

  datatype CreateWorkerState = CreateWorkerState(
    pc: CreateWorkerPc,
    resultRowId: int,
    unhandledP2002: bool
  )

  datatype UniqueIndexState = UniqueIndexState(
    strategy: CreateStrategy,
    targetKey: int,
    uniqueKeys: map<int, nat>,
    nextRowId: nat,
    insertCount: nat,
    duplicateCount: nat,
    unhandledP2002Count: nat,
    w1: CreateWorkerState,
    w2: CreateWorkerState
  )

  function InitUniqueIndex(strategy: CreateStrategy, targetKey: int, initialKeys: map<int, nat>, nextRowId: nat): UniqueIndexState
  {
    UniqueIndexState(
      strategy,
      targetKey,
      initialKeys,
      nextRowId,
      0,
      0,
      0,
      CreateWorkerState(CIdle, -1, false),
      CreateWorkerState(CIdle, -1, false)
    )
  }

  function SetCreateWorker(s: UniqueIndexState, isW1: bool, nws: CreateWorkerState): UniqueIndexState
  {
    if isW1 then
      UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys, s.nextRowId, s.insertCount, s.duplicateCount, s.unhandledP2002Count, nws, s.w2)
    else
      UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys, s.nextRowId, s.insertCount, s.duplicateCount, s.unhandledP2002Count, s.w1, nws)
  }

  function ApplyCreateAction(s: UniqueIndexState, ws: CreateWorkerState, isW1: bool): UniqueIndexState
  {
    match s.strategy {
      case FindThenCreate =>
        if ws.pc != CFoundNull then s
        else if s.targetKey in s.uniqueKeys then
          var cws := CreateWorkerState(CConflictP2002, -1, true);
          if isW1 then
            UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys, s.nextRowId, s.insertCount, s.duplicateCount + 1, s.unhandledP2002Count + 1, cws, s.w2)
          else
            UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys, s.nextRowId, s.insertCount, s.duplicateCount + 1, s.unhandledP2002Count + 1, s.w1, cws)
        else
          var rowId := s.nextRowId;
          var nws := CreateWorkerState(CDone, rowId, false);
          if isW1 then
            UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys[s.targetKey := rowId], rowId + 1, s.insertCount + 1, s.duplicateCount, s.unhandledP2002Count, nws, s.w2)
          else
            UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys[s.targetKey := rowId], rowId + 1, s.insertCount + 1, s.duplicateCount, s.unhandledP2002Count, s.w1, nws)
      case Upsert =>
        if ws.pc != CIdle && ws.pc != CFoundNull then s
        else if s.targetKey in s.uniqueKeys then
          SetCreateWorker(s, isW1, CreateWorkerState(CDone, s.uniqueKeys[s.targetKey], false))
        else
          var rowId := s.nextRowId;
          var nws := CreateWorkerState(CDone, rowId, false);
          if isW1 then
            UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys[s.targetKey := rowId], rowId + 1, s.insertCount + 1, s.duplicateCount, s.unhandledP2002Count, nws, s.w2)
          else
            UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys[s.targetKey := rowId], rowId + 1, s.insertCount + 1, s.duplicateCount, s.unhandledP2002Count, s.w1, nws)
      case CreateWithP2002Retry =>
        if ws.pc != CFoundNull then s
        else if s.targetKey in s.uniqueKeys then
          // P2002 caught and retried by reading the winning row.
          SetCreateWorker(s, isW1, CreateWorkerState(CDone, s.uniqueKeys[s.targetKey], false))
        else
          var rowId := s.nextRowId;
          var nws := CreateWorkerState(CDone, rowId, false);
          if isW1 then
            UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys[s.targetKey := rowId], rowId + 1, s.insertCount + 1, s.duplicateCount, s.unhandledP2002Count, nws, s.w2)
          else
            UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys[s.targetKey := rowId], rowId + 1, s.insertCount + 1, s.duplicateCount, s.unhandledP2002Count, s.w1, nws)
    }
  }

  function ApplyFindAction(s: UniqueIndexState, ws: CreateWorkerState, isW1: bool): UniqueIndexState
  {
    if ws.pc != CIdle then s
    else
      var nws := if s.targetKey in s.uniqueKeys then
                   CreateWorkerState(CFoundRow, s.uniqueKeys[s.targetKey], false)
                 else
                   CreateWorkerState(CFoundNull, -1, false);
      if isW1 then
        UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys, s.nextRowId, s.insertCount, s.duplicateCount, s.unhandledP2002Count, nws, s.w2)
      else
        UniqueIndexState(s.strategy, s.targetKey, s.uniqueKeys, s.nextRowId, s.insertCount, s.duplicateCount, s.unhandledP2002Count, s.w1, nws)
  }

  function StepUniqueRace(s: UniqueIndexState, step: RaceStep): UniqueIndexState
  {
    match step {
      case W1_Find => ApplyFindAction(s, s.w1, true)
      case W2_Find => ApplyFindAction(s, s.w2, false)
      case W1_Create => ApplyCreateAction(s, s.w1, true)
      case W2_Create => ApplyCreateAction(s, s.w2, false)
    }
  }

  function RunUniqueRace(s: UniqueIndexState, sched: seq<RaceStep>): UniqueIndexState
    decreases |sched|
  {
    if |sched| == 0 then s
    else RunUniqueRace(StepUniqueRace(s, sched[0]), sched[1..])
  }

  predicate UniqueIndexInv(s: UniqueIndexState)
  {
    s.duplicateCount == 0 &&
    s.unhandledP2002Count == 0 &&
    !s.w1.unhandledP2002 &&
    !s.w2.unhandledP2002 &&
    s.insertCount <= 1 &&
    (s.insertCount >= 1 ==> s.targetKey in s.uniqueKeys) &&
    (s.w1.pc == CDone ==> s.targetKey in s.uniqueKeys && s.w1.resultRowId == s.uniqueKeys[s.targetKey]) &&
    (s.w2.pc == CDone ==> s.targetKey in s.uniqueKeys && s.w2.resultRowId == s.uniqueKeys[s.targetKey]) &&
    (s.w1.pc == CFoundRow ==> s.targetKey in s.uniqueKeys && s.w1.resultRowId == s.uniqueKeys[s.targetKey]) &&
    (s.w2.pc == CFoundRow ==> s.targetKey in s.uniqueKeys && s.w2.resultRowId == s.uniqueKeys[s.targetKey])
  }

  lemma SafeCreateStepPreservesInv(s: UniqueIndexState, step: RaceStep)
    requires UniqueIndexInv(s)
    requires s.strategy != FindThenCreate
    ensures UniqueIndexInv(StepUniqueRace(s, step))
  {
  }

  lemma SafeCreateScheduleNeverDuplicatesOrThrows(s: UniqueIndexState, sched: seq<RaceStep>)
    requires UniqueIndexInv(s)
    requires s.strategy != FindThenCreate
    ensures var end := RunUniqueRace(s, sched);
            UniqueIndexInv(end) &&
            end.duplicateCount == 0 &&
            end.unhandledP2002Count == 0 &&
            end.insertCount <= 1 &&
            ((end.w1.pc == CDone && end.w2.pc == CDone) ==> end.w1.resultRowId == end.w2.resultRowId)
    decreases |sched|
  {
    if |sched| > 0 {
      SafeCreateStepPreservesInv(s, sched[0]);
      SafeCreateScheduleNeverDuplicatesOrThrows(StepUniqueRace(s, sched[0]), sched[1..]);
    }
  }

  lemma SafeStrategiesHandleAnyInterleaving(strategy: CreateStrategy, key: int, initialKeys: map<int, nat>, nextRowId: nat, sched: seq<RaceStep>)
    requires strategy != FindThenCreate
    ensures var end := RunUniqueRace(InitUniqueIndex(strategy, key, initialKeys, nextRowId), sched);
            end.duplicateCount == 0 &&
            end.unhandledP2002Count == 0 &&
            end.insertCount <= 1
  {
    SafeCreateScheduleNeverDuplicatesOrThrows(InitUniqueIndex(strategy, key, initialKeys, nextRowId), sched);
  }

  lemma FindThenCreateInterleavingCollides(key: int, initialKeys: map<int, nat>, nextRowId: nat)
    requires key !in initialKeys
    ensures var end := RunUniqueRace(InitUniqueIndex(FindThenCreate, key, initialKeys, nextRowId), [W1_Find, W2_Find, W1_Create, W2_Create]);
            end.duplicateCount == 1 &&
            end.unhandledP2002Count == 1 &&
            end.w1.pc == CDone &&
            end.w2.pc == CConflictP2002 &&
            end.w2.unhandledP2002 &&
            !UniqueIndexInv(end)
  {
    var s0 := InitUniqueIndex(FindThenCreate, key, initialKeys, nextRowId);
    var s1 := StepUniqueRace(s0, W1_Find);
    assert s1.w1.pc == CFoundNull;
    var s2 := StepUniqueRace(s1, W2_Find);
    assert s2.w2.pc == CFoundNull;
    var s3 := StepUniqueRace(s2, W1_Create);
    assert s3.w1.pc == CDone && key in s3.uniqueKeys && s3.insertCount == 1;
    var s4 := StepUniqueRace(s3, W2_Create);
    assert s4.w2.pc == CConflictP2002 && s4.unhandledP2002Count == 1 && s4.duplicateCount == 1;
    assert RunUniqueRace(s0, [W1_Find, W2_Find, W1_Create, W2_Create]) == s4;
  }

  // ---- 4. Real schema field-projection set algebra ----

  datatype Projection =
    | Full
    | Select(selected: set<nat>)
    | Omit(omitted: set<nat>)

  function ExposedFields(modelFields: set<nat>, p: Projection): set<nat>
  {
    match p {
      case Full => modelFields
      case Select(s) => modelFields * s
      case Omit(o) => modelFields - o
    }
  }

  predicate ExcludesSensitive(modelFields: set<nat>, sensitiveFields: set<nat>, p: Projection)
  {
    ExposedFields(modelFields, p) * sensitiveFields == {}
  }

  lemma ProjectionSafeIff(modelFields: set<nat>, sensitiveFields: set<nat>, p: Projection)
    ensures ExcludesSensitive(modelFields, sensitiveFields, p) <==>
            match p {
              case Full => modelFields * sensitiveFields == {}
              case Select(s) => s * (modelFields * sensitiveFields) == {}
              case Omit(o) => modelFields * sensitiveFields <= o
            }
  {
    match p {
      case Full =>
      case Select(s) =>
        assert (modelFields * s) * sensitiveFields == s * (modelFields * sensitiveFields);
      case Omit(o) =>
        if modelFields * sensitiveFields <= o {
          assert (modelFields - o) * sensitiveFields == {};
        }
        if (modelFields - o) * sensitiveFields == {} {
          forall f | f in modelFields * sensitiveFields
            ensures f in o
          {
            if f !in o {
              assert f in (modelFields - o) * sensitiveFields;
            }
          }
        }
    }
  }

  lemma ProjectionSafeForSensitiveModel(modelFields: set<nat>, sensitiveFields: set<nat>, p: Projection)
    requires sensitiveFields <= modelFields
    requires sensitiveFields != {}
    ensures ExcludesSensitive(modelFields, sensitiveFields, p) <==>
            match p {
              case Full => false
              case Select(s) => s * sensitiveFields == {}
              case Omit(o) => sensitiveFields <= o
            }
  {
    ProjectionSafeIff(modelFields, sensitiveFields, p);
    assert modelFields * sensitiveFields == sensitiveFields;
  }

  lemma FullProjectionLeaksWhenSensitivePresent(modelFields: set<nat>, sensitiveFields: set<nat>)
    requires sensitiveFields * modelFields != {}
    ensures ExposedFields(modelFields, Full) * sensitiveFields == sensitiveFields * modelFields
    ensures !ExcludesSensitive(modelFields, sensitiveFields, Full)
  {
  }

  lemma SelectExcludesAllSensitive(modelFields: set<nat>, sensitiveFields: set<nat>, selected: set<nat>)
    requires selected * (sensitiveFields * modelFields) == {}
    ensures ExcludesSensitive(modelFields, sensitiveFields, Select(selected))
  {
    ProjectionSafeIff(modelFields, sensitiveFields, Select(selected));
  }

  lemma OmitCoversAllSensitive(modelFields: set<nat>, sensitiveFields: set<nat>, omitted: set<nat>)
    requires sensitiveFields * modelFields <= omitted
    ensures ExcludesSensitive(modelFields, sensitiveFields, Omit(omitted))
  {
    ProjectionSafeIff(modelFields, sensitiveFields, Omit(omitted));
  }

  lemma PartialOmitStillLeaks(modelFields: set<nat>, sensitiveFields: set<nat>, omitted: set<nat>, leakedField: nat)
    requires leakedField in modelFields && leakedField in sensitiveFields && leakedField !in omitted
    ensures leakedField in ExposedFields(modelFields, Omit(omitted)) * sensitiveFields
    ensures !ExcludesSensitive(modelFields, sensitiveFields, Omit(omitted))
  {
  }

  lemma BadSelectStillLeaks(modelFields: set<nat>, sensitiveFields: set<nat>, selected: set<nat>, leakedField: nat)
    requires leakedField in modelFields && leakedField in sensitiveFields && leakedField in selected
    ensures leakedField in ExposedFields(modelFields, Select(selected)) * sensitiveFields
    ensures !ExcludesSensitive(modelFields, sensitiveFields, Select(selected))
  {
  }
}
