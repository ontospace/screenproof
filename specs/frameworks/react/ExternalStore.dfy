// React 18/19 useSyncExternalStore formal contract kernel.
// Contracts:
// - INV-TEAR: single-version-per-commit coherence across arbitrary consumer counts.
// - Snapshot idempotency for unchanged store version vs unstable snapshot violation.
// - Notify-on-write precondition preventing silent stale UI.
// - Commit-window write fence preserving version stability across commit steps.
// - StrictMode unsubscribe/resubscribe pairing (active count == 1, unmount == 0).

module ReactExternalStore {
  datatype Store = Store(
    version: nat,
    notifiedVersion: nat,
    history: map<nat, int>,
    cachedToken: nat,
    inCommitWindow: bool,
    listeners: set<nat>,
    subCounts: map<nat, nat>
  )

  predicate StoreWellFormed(s: Store)
  {
    s.version in s.history &&
    s.notifiedVersion <= s.version &&
    (forall c :: c in s.subCounts ==> (s.subCounts[c] > 0 ==> c in s.listeners) && (c in s.listeners ==> s.subCounts[c] > 0))
  }

  predicate NotifyInvariant(s: Store)
  {
    s.version == s.notifiedVersion
  }

  // Commit reads recorded during a concurrent render.
  datatype StoreRead = StoreRead(fiberId: nat, observedVersion: nat, observedValue: int)

  predicate ReadsCoherent(rs: seq<StoreRead>, s: Store)
  {
    s.version in s.history &&
    forall i :: 0 <= i < |rs| ==>
      rs[i].observedVersion == s.version &&
      rs[i].observedValue == s.history[s.version]
  }

  predicate NoTearing(rs: seq<StoreRead>)
  {
    forall i, j :: 0 <= i < |rs| && 0 <= j < |rs| ==>
      rs[i].observedVersion == rs[j].observedVersion &&
      rs[i].observedValue == rs[j].observedValue
  }

  // React commit-time tear check: commit only when every consumer read matches current store version.
  datatype CommitDecision = Committed(rs: seq<StoreRead>) | RestartSync(version: nat)

  function CommitIfConsistent(rs: seq<StoreRead>, s: Store): CommitDecision
    requires StoreWellFormed(s)
  {
    if ReadsCoherent(rs, s) then Committed(rs)
    else RestartSync(s.version)
  }

  // INV-TEAR: Any committed render guarantees zero tearing across all consumers.
  lemma CommitNeverTears(rs: seq<StoreRead>, s: Store)
    requires StoreWellFormed(s)
    ensures match CommitIfConsistent(rs, s) {
      case Committed(r) => NoTearing(r) && ReadsCoherent(r, s)
      case RestartSync(v) => v == s.version && !ReadsCoherent(rs, s)
    }
  {
  }

  // Synchronous rerender reads every consumer atomically against the single store version.
  function SyncReadAll(consumers: seq<nat>, s: Store): seq<StoreRead>
    requires StoreWellFormed(s)
    decreases |consumers|
  {
    if |consumers| == 0 then []
    else [StoreRead(consumers[0], s.version, s.history[s.version])] + SyncReadAll(consumers[1..], s)
  }

  lemma SyncRerenderEliminatesTear(consumers: seq<nat>, s: Store)
    requires StoreWellFormed(s)
    ensures var rs := SyncReadAll(consumers, s);
      |rs| == |consumers| &&
      ReadsCoherent(rs, s) &&
      NoTearing(rs) &&
      CommitIfConsistent(rs, s) == Committed(rs)
    decreases |consumers|
  {
    if |consumers| > 0 {
      SyncRerenderEliminatesTear(consumers[1..], s);
    }
  }

  // Snapshot idempotency: unchanged version yields identical token.
  function ReadStableSnapshot(s: Store): nat
  {
    s.cachedToken
  }

  // Anti-pattern: allocating a fresh token on every read (e.g., () => ({ ... })).
  function ReadUnstableSnapshot(s: Store, callNonce: nat): nat
  {
    s.cachedToken + callNonce + 1
  }

  lemma StableSnapshotIsIdempotent(s: Store)
    ensures ReadStableSnapshot(s) == s.cachedToken
  {
  }

  lemma UnstableSnapshotBreaksIdempotency(s: Store, n1: nat, n2: nat)
    requires n1 != n2
    ensures ReadUnstableSnapshot(s, n1) != ReadUnstableSnapshot(s, n2)
  {
  }

  // Notify-on-write precondition.
  function NotifyingWrite(s: Store, newVal: int): Store
    requires StoreWellFormed(s)
    requires !s.inCommitWindow
    requires NotifyInvariant(s)
  {
    var v' := s.version + 1;
    s.(
      version := v',
      notifiedVersion := v',
      history := s.history[v' := newVal],
      cachedToken := s.cachedToken + 1
    )
  }

  function SilentWrite(s: Store, newVal: int): Store
    requires StoreWellFormed(s)
  {
    var v' := s.version + 1;
    s.(
      version := v',
      history := s.history[v' := newVal],
      cachedToken := s.cachedToken + 1
    )
  }

  lemma NotifyingWritePreservesInvariant(s: Store, newVal: int)
    requires StoreWellFormed(s)
    requires !s.inCommitWindow
    requires NotifyInvariant(s)
    ensures var s' := NotifyingWrite(s, newVal);
      StoreWellFormed(s') && NotifyInvariant(s') && s'.history[s'.version] == newVal
  {
  }

  lemma SilentWriteViolatesNotifyInvariant(s: Store, newVal: int)
    requires StoreWellFormed(s)
    requires NotifyInvariant(s)
    ensures !NotifyInvariant(SilentWrite(s, newVal))
  {
  }

  // Commit-window write fence: reject writes while committing so version stays frozen.
  datatype StoreCmd = WriteCmd(val: int) | NoopCmd

  function ApplyFenced(s: Store, cmd: StoreCmd): Store
    requires StoreWellFormed(s)
  {
    match cmd {
      case NoopCmd => s
      case WriteCmd(v) =>
        if s.inCommitWindow || !NotifyInvariant(s) then s
        else NotifyingWrite(s, v)
    }
  }

  function RunFenced(s: Store, cmds: seq<StoreCmd>): Store
    requires StoreWellFormed(s)
    ensures StoreWellFormed(RunFenced(s, cmds))
    decreases |cmds|
  {
    if |cmds| == 0 then s
    else RunFenced(ApplyFenced(s, cmds[0]), cmds[1..])
  }

  lemma CommitWindowFenceFreezesVersion(s: Store, cmds: seq<StoreCmd>)
    requires StoreWellFormed(s)
    requires s.inCommitWindow
    ensures var s' := RunFenced(s, cmds);
      s'.version == s.version && s'.history == s.history && s'.inCommitWindow
    decreases |cmds|
  {
    if |cmds| > 0 {
      CommitWindowFenceFreezesVersion(ApplyFenced(s, cmds[0]), cmds[1..]);
    }
  }

  // StrictMode subscribe / unsubscribe / resubscribe pairing.
  function CountOf(m: map<nat, nat>, c: nat): nat
  {
    if c in m then m[c] else 0
  }

  function Subscribe(s: Store, c: nat): Store
  {
    var n := CountOf(s.subCounts, c) + 1;
    s.(listeners := s.listeners + {c}, subCounts := s.subCounts[c := n])
  }

  function Unsubscribe(s: Store, c: nat): Store
    requires CountOf(s.subCounts, c) > 0
  {
    var n := CountOf(s.subCounts, c) - 1;
    if n == 0 then
      s.(listeners := s.listeners - {c}, subCounts := s.subCounts - {c})
    else
      s.(subCounts := s.subCounts[c := n])
  }

  // Mount -> StrictMode cleanup -> StrictMode remount leaves exactly 1 subscription; unmount leaves 0.
  lemma StrictModeCyclePreservesCardinality(s: Store, c: nat)
    requires StoreWellFormed(s)
    requires c !in s.listeners
    requires CountOf(s.subCounts, c) == 0
    ensures var afterMount := Subscribe(s, c);
      var afterCleanup := Unsubscribe(afterMount, c);
      var afterRemount := Subscribe(afterCleanup, c);
      var afterUnmount := Unsubscribe(afterRemount, c);
      CountOf(afterRemount.subCounts, c) == 1 &&
      c in afterRemount.listeners &&
      StoreWellFormed(afterRemount) &&
      CountOf(afterUnmount.subCounts, c) == 0 &&
      c !in afterUnmount.listeners &&
      StoreWellFormed(afterUnmount)
  {
  }
}
