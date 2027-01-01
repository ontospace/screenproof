// Expo offline mutation queue FIFO persistence, idempotency key stability
// across retries, and per-id optimistic rollback safety vs wholesale rollback.
module ExpoOfflineSync {
  datatype Mutation = Mutation(
    id: int,
    idempotencyKey: int,
    entityKey: int,
    value: int,
    attempts: int
  )

  datatype SyncState = SyncState(
    queue: seq<Mutation>,
    persistedLog: seq<Mutation>,
    committed: seq<Mutation>,
    appliedKeys: set<int>,
    baseCache: map<int, int>,
    cache: map<int, int>
  )

  function ApplySeq(base: map<int, int>, ms: seq<Mutation>): map<int, int>
    decreases |ms|
  {
    if |ms| == 0 then base
    else ApplySeq(base[ms[0].entityKey := ms[0].value], ms[1..])
  }

  function RecomputeCache(base: map<int, int>, committed: seq<Mutation>, queue: seq<Mutation>): map<int, int>
  {
    ApplySeq(ApplySeq(base, committed), queue)
  }

  function KeysOf(ms: seq<Mutation>): set<int>
  {
    set i | 0 <= i < |ms| :: ms[i].idempotencyKey
  }

  predicate UniqueIds(ms: seq<Mutation>)
  {
    forall i, j :: 0 <= i < j < |ms| ==> ms[i].id != ms[j].id
  }

  predicate ValidSync(s: SyncState)
  {
    s.persistedLog == s.queue &&
    s.cache == RecomputeCache(s.baseCache, s.committed, s.queue) &&
    KeysOf(s.committed) == s.appliedKeys &&
    UniqueIds(s.queue) &&
    (forall i :: 0 <= i < |s.queue| ==> s.queue[i].attempts >= 0)
  }

  function InitSync(baseCache: map<int, int>): SyncState
  {
    SyncState([], [], [], {}, baseCache, baseCache)
  }

  lemma InitSyncValid(baseCache: map<int, int>)
    ensures ValidSync(InitSync(baseCache))
  {
  }

  function Enqueue(s: SyncState, m: Mutation): SyncState
  {
    if m.attempts < 0 || exists i :: 0 <= i < |s.queue| && s.queue[i].id == m.id then
      s
    else
      var nextQueue := s.queue + [m];
      SyncState(
        nextQueue,
        nextQueue,
        s.committed,
        s.appliedKeys,
        s.baseCache,
        RecomputeCache(s.baseCache, s.committed, nextQueue)
      )
  }

  function RetryHead(s: SyncState): SyncState
  {
    if |s.queue| == 0 then s
    else
      var h := s.queue[0];
      var retried := Mutation(h.id, h.idempotencyKey, h.entityKey, h.value, h.attempts + 1);
      var nextQueue := s.queue[0 := retried];
      SyncState(
        nextQueue,
        nextQueue,
        s.committed,
        s.appliedKeys,
        s.baseCache,
        RecomputeCache(s.baseCache, s.committed, nextQueue)
      )
  }

  function CommitHead(s: SyncState): SyncState
  {
    if |s.queue| == 0 then s
    else
      var h := s.queue[0];
      var rest := s.queue[1..];
      if h.idempotencyKey in s.appliedKeys then
        SyncState(
          rest,
          rest,
          s.committed,
          s.appliedKeys,
          s.baseCache,
          RecomputeCache(s.baseCache, s.committed, rest)
        )
      else
        var nextCommitted := s.committed + [h];
        SyncState(
          rest,
          rest,
          nextCommitted,
          s.appliedKeys + {h.idempotencyKey},
          s.baseCache,
          RecomputeCache(s.baseCache, nextCommitted, rest)
        )
  }

  function RemoveById(ms: seq<Mutation>, targetId: int): seq<Mutation>
    decreases |ms|
  {
    if |ms| == 0 then []
    else if ms[0].id == targetId then RemoveById(ms[1..], targetId)
    else [ms[0]] + RemoveById(ms[1..], targetId)
  }

  function RevertById(s: SyncState, targetId: int): SyncState
  {
    var nextQueue := RemoveById(s.queue, targetId);
    SyncState(
      nextQueue,
      nextQueue,
      s.committed,
      s.appliedKeys,
      s.baseCache,
      RecomputeCache(s.baseCache, s.committed, nextQueue)
    )
  }

  // Wholesale ctx.prev rollback restores an old cache snapshot and drops concurrent commits.
  function WholesaleRollback(s: SyncState, snapshot: map<int, int>): SyncState
  {
    SyncState([], [], [], {}, snapshot, snapshot)
  }

  function RehydrateFromLog(baseCache: map<int, int>, committed: seq<Mutation>, persistedLog: seq<Mutation>): SyncState
  {
    SyncState(
      persistedLog,
      persistedLog,
      committed,
      KeysOf(committed),
      baseCache,
      RecomputeCache(baseCache, committed, persistedLog)
    )
  }

  lemma RemoveByIdPreservesUnique(ms: seq<Mutation>, targetId: int)
    requires UniqueIds(ms)
    ensures UniqueIds(RemoveById(ms, targetId))
    ensures forall x :: x in RemoveById(ms, targetId) ==> x in ms
    decreases |ms|
  {
    if |ms| > 0 {
      RemoveByIdPreservesUnique(ms[1..], targetId);
      if ms[0].id != targetId {
        var rest := RemoveById(ms[1..], targetId);
        forall i | 0 <= i < |rest|
          ensures ms[0].id != rest[i].id
        {
          assert rest[i] in ms[1..];
          var k :| 0 <= k < |ms[1..]| && ms[1..][k] == rest[i];
          assert ms[k + 1] == rest[i];
          assert ms[0].id != ms[k + 1].id;
        }
      }
    }
  }

  lemma EnqueuePreservesFifoAndPersistence(s: SyncState, m: Mutation)
    requires ValidSync(s)
    requires m.attempts >= 0
    requires forall i :: 0 <= i < |s.queue| ==> s.queue[i].id != m.id
    ensures ValidSync(Enqueue(s, m))
    ensures Enqueue(s, m).queue == s.queue + [m]
    ensures Enqueue(s, m).persistedLog == Enqueue(s, m).queue
  {
  }

  lemma RetryPreservesIdempotencyKey(s: SyncState)
    requires ValidSync(s)
    requires |s.queue| > 0
    ensures ValidSync(RetryHead(s))
    ensures RetryHead(s).queue[0].idempotencyKey == s.queue[0].idempotencyKey
    ensures RetryHead(s).queue[0].id == s.queue[0].id
    ensures RetryHead(s).queue[0].entityKey == s.queue[0].entityKey
    ensures RetryHead(s).queue[0].value == s.queue[0].value
    ensures RetryHead(s).queue[0].attempts == s.queue[0].attempts + 1
  {
  }

  function RetryNTimes(s: SyncState, n: nat): SyncState
    decreases n
  {
    if n == 0 then s
    else RetryNTimes(RetryHead(s), n - 1)
  }

  lemma RetryNTimesKeepsIdempotencyKey(s: SyncState, n: nat)
    requires ValidSync(s)
    requires |s.queue| > 0
    ensures ValidSync(RetryNTimes(s, n))
    ensures |RetryNTimes(s, n).queue| == |s.queue|
    ensures RetryNTimes(s, n).queue[0].idempotencyKey == s.queue[0].idempotencyKey
    ensures RetryNTimes(s, n).queue[0].attempts == s.queue[0].attempts + n
    decreases n
  {
    if n > 0 {
      RetryPreservesIdempotencyKey(s);
      RetryNTimesKeepsIdempotencyKey(RetryHead(s), n - 1);
    }
  }

  lemma KeysOfAppend(ms: seq<Mutation>, m: Mutation)
    ensures KeysOf(ms + [m]) == KeysOf(ms) + {m.idempotencyKey}
  {
    forall k | k in KeysOf(ms + [m])
      ensures k in KeysOf(ms) || k == m.idempotencyKey
    {
      var i :| 0 <= i < |ms + [m]| && (ms + [m])[i].idempotencyKey == k;
      if i < |ms| {
        assert ms[i].idempotencyKey == k;
      } else {
        assert i == |ms|;
      }
    }
    forall k | k in KeysOf(ms) || k == m.idempotencyKey
      ensures k in KeysOf(ms + [m])
    {
      if k in KeysOf(ms) {
        var i :| 0 <= i < |ms| && ms[i].idempotencyKey == k;
        assert (ms + [m])[i].idempotencyKey == k;
      } else {
        assert (ms + [m])[|ms|].idempotencyKey == m.idempotencyKey;
      }
    }
  }

  lemma CommitHeadPreservesFifoOrder(s: SyncState)
    requires ValidSync(s)
    requires |s.queue| > 0
    ensures ValidSync(CommitHead(s))
    ensures CommitHead(s).queue == s.queue[1..]
    ensures s.queue[0].idempotencyKey !in s.appliedKeys ==>
            CommitHead(s).committed == s.committed + [s.queue[0]]
  {
    if s.queue[0].idempotencyKey !in s.appliedKeys {
      KeysOfAppend(s.committed, s.queue[0]);
    }
  }

  lemma DuplicateDeliveryNoDoubleCommit(s: SyncState)
    requires ValidSync(s)
    requires |s.queue| > 0
    requires s.queue[0].idempotencyKey in s.appliedKeys
    ensures CommitHead(s).committed == s.committed
    ensures CommitHead(s).appliedKeys == s.appliedKeys
  {
  }

  lemma RestartPreservesQueue(s: SyncState)
    requires ValidSync(s)
    ensures RehydrateFromLog(s.baseCache, s.committed, s.persistedLog) == s
    ensures RehydrateFromLog(s.baseCache, s.committed, s.persistedLog).queue == s.queue
  {
  }

  lemma ApplySeqAbsentKeyPreserved(m: map<int, int>, ms: seq<Mutation>, k: int)
    requires k in m
    requires forall i :: 0 <= i < |ms| ==> ms[i].entityKey != k
    ensures k in ApplySeq(m, ms)
    ensures ApplySeq(m, ms)[k] == m[k]
    decreases |ms|
  {
    if |ms| > 0 {
      ApplySeqAbsentKeyPreserved(m[ms[0].entityKey := ms[0].value], ms[1..], k);
    }
  }

  lemma PerIdRollbackPreservesCommitted(s: SyncState, targetId: int, committedEntity: int)
    requires ValidSync(s)
    requires forall i :: 0 <= i < |s.queue| ==> s.queue[i].entityKey != committedEntity
    requires committedEntity in ApplySeq(s.baseCache, s.committed)
    ensures ValidSync(RevertById(s, targetId))
    ensures RevertById(s, targetId).committed == s.committed
    ensures RevertById(s, targetId).appliedKeys == s.appliedKeys
    ensures committedEntity in RevertById(s, targetId).cache
    ensures RevertById(s, targetId).cache[committedEntity] == ApplySeq(s.baseCache, s.committed)[committedEntity]
  {
    RemoveByIdPreservesUnique(s.queue, targetId);
    var nextQueue := RemoveById(s.queue, targetId);
    assert forall i :: 0 <= i < |nextQueue| ==> nextQueue[i] in s.queue;
    assert forall i :: 0 <= i < |nextQueue| ==> nextQueue[i].entityKey != committedEntity;
    ApplySeqAbsentKeyPreserved(ApplySeq(s.baseCache, s.committed), nextQueue, committedEntity);
  }

  // Demonstrates that per-id rollback preserves concurrent committed mutation M2
  // on key 2 even while failing optimistic mutation M1 on key 1, whereas wholesale
  // ctx.prev rollback erases M2.
  predicate PerIdBeatsWholesaleWitness()
  {
    var m1 := Mutation(1, 101, 1, 10, 0);
    var m2 := Mutation(2, 102, 2, 20, 0);
    var base := map[1 := 0];
    var s0 := InitSync(base);
    var s1 := Enqueue(Enqueue(s0, m2), m1);
    var s2 := CommitHead(s1);
    var reverted := RevertById(s2, m1.id);
    var wholesale := WholesaleRollback(s2, base);
    reverted.committed == [m2] &&
    2 in reverted.cache && reverted.cache[2] == 20 &&
    1 in reverted.cache && reverted.cache[1] == 0 &&
    wholesale.committed == [] &&
    !(2 in wholesale.cache)
  }

  lemma PerIdRollbackBeatsWholesale()
    ensures PerIdBeatsWholesaleWitness()
  {
    var m1 := Mutation(1, 101, 1, 10, 0);
    var m2 := Mutation(2, 102, 2, 20, 0);
    var base := map[1 := 0];
    var s0 := InitSync(base);
    var s0b := Enqueue(s0, m2);
    assert s0b.queue == [m2];
    var s1 := Enqueue(s0b, m1);
    assert s1.queue == [m2, m1];
    var s2 := CommitHead(s1);
    assert s2.committed == [m2];
    assert s2.queue == [m1];
    var reverted := RevertById(s2, m1.id);
    assert RemoveById([m1], m1.id) == [];
    assert reverted.queue == [];
    assert reverted.committed == [m2];
    assert ApplySeq(base, [m2]) == ApplySeq(base[2 := 20], []);
    assert ApplySeq(base, [m2]) == base[2 := 20];
    assert reverted.cache == base[2 := 20];
  }
  function RetainCacheRows(rows: seq<int>, keep: int -> bool): seq<int>
    decreases |rows|
  {
    if |rows| == 0 then []
    else if keep(rows[0]) then [rows[0]] + RetainCacheRows(rows[1..], keep)
    else RetainCacheRows(rows[1..], keep)
  }

  lemma RetainCacheMembership(rows: seq<int>, keep: int -> bool, key: int)
    ensures key in RetainCacheRows(rows, keep) <==> key in rows && keep(key)
    decreases |rows|
  {
    if |rows| > 0 {
      RetainCacheMembership(rows[1..], keep, key);
    }
  }

  datatype WireIdempotencyKey = NoWireKey | WireKey(text: string)

  predicate StableReplayKey(first: WireIdempotencyKey, retried: WireIdempotencyKey)
  { first.WireKey? && first == retried }

  datatype JournalWrite = JournalWrite(key: string, items: seq<int>, completeBeforeAck: bool)
  function AtQueueAcknowledgment(log: map<string, seq<int>>, write: JournalWrite, finished: bool): map<string, seq<int>>
  {
    if write.completeBeforeAck || finished then log[write.key := write.items] else log
  }

  datatype JournalRead = JournalRead(key: string, decode: bool, awaited: bool)
  function RestoreAcknowledgedQueue(log: map<string, seq<int>>, reader: JournalRead): seq<int>
  {
    if reader.decode && reader.awaited && reader.key in log then log[reader.key] else []
  }

}
