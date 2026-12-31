// Database transaction, concurrency, idempotency, and distributed lock kernel
// (quantifier-free for fast native and WASM verification):
// 1. TransactionLifecycleSafety: Idle -> InTx -> Committed | RolledBack; manual BEGIN
//    must rollback on every throw path and never execute queries after commit/rollback.
// 2. NoToctouDoubleSpend: unguarded read-check-write interleaving can drive balance < 0;
//    atomic conditional WHERE, FOR UPDATE, optimistic version, and serializable tx are safe.
// 3. WebhookIdempotency: stateful webhook/job mutation without event/idempotency tracking
//    applies the effect twice under at-least-once redelivery.
// 4. DistributedLockReleased: acquireLock / redis.set(..., "NX") must release in finally
//    on both normal and throwing paths.
module DbTransactionKernel {
  // ---- 1. Transaction lifecycle safety ----

  datatype TxPhase = Idle | InTx | Committed | RolledBack

  datatype TxEvent = Begin | Query | Commit | Rollback | Throw

  datatype TxState = TxState(
    phase: TxPhase,
    leakedOpen: bool,
    queryAfterTerminal: bool,
    hasRollbackHandler: bool
  )

  predicate IsTerminalPhase(p: TxPhase)
  {
    p.Committed? || p.RolledBack?
  }

  predicate TransactionLifecycleSafety(s: TxState)
  {
    !s.leakedOpen && !s.queryAfterTerminal
  }

  predicate IsTxExitSafe(hasRollbackOnError: bool, queryAfterEnd: bool)
  {
    hasRollbackOnError && !queryAfterEnd
  }

  function InitTxState(hasRollbackHandler: bool): TxState
  {
    TxState(Idle, false, false, hasRollbackHandler)
  }

  function StepTx(s: TxState, ev: TxEvent): TxState
  {
    match ev {
      case Begin =>
        match s.phase {
          case Idle => TxState(InTx, s.leakedOpen, s.queryAfterTerminal, s.hasRollbackHandler)
          case _ => s
        }
      case Query =>
        if IsTerminalPhase(s.phase) then
          TxState(s.phase, s.leakedOpen, true, s.hasRollbackHandler)
        else
          s
      case Commit =>
        match s.phase {
          case InTx => TxState(Committed, s.leakedOpen, s.queryAfterTerminal, s.hasRollbackHandler)
          case _ => s
        }
      case Rollback =>
        match s.phase {
          case InTx => TxState(RolledBack, s.leakedOpen, s.queryAfterTerminal, s.hasRollbackHandler)
          case _ => s
        }
      case Throw =>
        match s.phase {
          case InTx =>
            if s.hasRollbackHandler then
              TxState(RolledBack, s.leakedOpen, s.queryAfterTerminal, s.hasRollbackHandler)
            else
              TxState(InTx, true, s.queryAfterTerminal, s.hasRollbackHandler)
          case _ => s
        }
    }
  }

  function RunTxTrace(s: TxState, events: seq<TxEvent>): TxState
    decreases |events|
  {
    if |events| == 0 then s
    else RunTxTrace(StepTx(s, events[0]), events[1..])
  }

  lemma SafeTxLifecycleHolds()
    ensures IsTxExitSafe(true, false)
  {
  }

  lemma HandledTxPreservesLifecycle(s: TxState, ev: TxEvent)
    requires TransactionLifecycleSafety(s)
    requires s.hasRollbackHandler
    requires !ev.Query? || !IsTerminalPhase(s.phase)
    ensures TransactionLifecycleSafety(StepTx(s, ev))
  {
  }

  lemma BeginWithRollbackIsSafe()
    ensures var s := RunTxTrace(InitTxState(true), [Begin, Query, Throw]);
            s.phase == RolledBack && TransactionLifecycleSafety(s)
  {
  }

  lemma BeginWithoutRollbackLeaks()
    ensures var s := RunTxTrace(InitTxState(false), [Begin, Query, Throw]);
            s.phase == InTx && s.leakedOpen && !TransactionLifecycleSafety(s)
  {
  }

  lemma QueryAfterCommitViolatesLifecycle()
    ensures var s := RunTxTrace(InitTxState(true), [Begin, Commit, Query]);
            s.queryAfterTerminal && !TransactionLifecycleSafety(s)
  {
  }

  lemma QueryAfterRollbackViolatesLifecycle()
    ensures var s := RunTxTrace(InitTxState(true), [Begin, Rollback, Query]);
            s.queryAfterTerminal && !TransactionLifecycleSafety(s)
  {
  }

  // ---- 2. TOCTOU double-spend safety ----

  datatype GuardMode =
    | Unguarded
    | AtomicConditional
    | RowLockForUpdate
    | OptimisticVersion
    | SerializableTx

  predicate IsAtomicGuard(mode: GuardMode)
  {
    !mode.Unguarded?
  }

  function ApplyTwoRequests(b0: int, amountA: int, amountB: int, mode: GuardMode): int
  {
    match mode {
      case Unguarded =>
        var passA := b0 >= amountA;
        var passB := b0 >= amountB;
        b0 - (if passA then amountA else 0) - (if passB then amountB else 0)
      case _ =>
        var b1 := if b0 >= amountA then b0 - amountA else b0;
        if b1 >= amountB then b1 - amountB else b1
    }
  }

  predicate NoToctouDoubleSpend(b0: int, amountA: int, amountB: int, mode: GuardMode)
  {
    b0 >= 0 && amountA > 0 && amountB > 0 ==> ApplyTwoRequests(b0, amountA, amountB, mode) >= 0
  }

  lemma AtomicGuardPreventsDoubleSpend(b0: int, amountA: int, amountB: int, mode: GuardMode)
    requires b0 >= 0 && amountA > 0 && amountB > 0
    requires IsAtomicGuard(mode)
    ensures ApplyTwoRequests(b0, amountA, amountB, mode) >= 0
    ensures NoToctouDoubleSpend(b0, amountA, amountB, mode)
  {
  }

  lemma UnguardedInterleavingDoubleSpends()
    ensures ApplyTwoRequests(100, 70, 70, Unguarded) == -40
    ensures !NoToctouDoubleSpend(100, 70, 70, Unguarded)
  {
  }

  lemma UnguardedAllowsNegativeBalance(b0: int, amountA: int, amountB: int)
    requires b0 >= amountA && b0 >= amountB && b0 < amountA + amountB
    ensures ApplyTwoRequests(b0, amountA, amountB, Unguarded) < 0
  {
  }

  // ---- 3. Webhook & job consumer idempotency ----

  datatype DeliveryState = DeliveryState(
    seenEvents: set<string>,
    effectsApplied: int
  )

  function ProcessWebhook(s: DeliveryState, eventId: string, checksIdempotency: bool): DeliveryState
  {
    if checksIdempotency then
      if eventId in s.seenEvents then
        s
      else
        DeliveryState(s.seenEvents + {eventId}, s.effectsApplied + 1)
    else
      DeliveryState(s.seenEvents, s.effectsApplied + 1)
  }

  predicate WebhookIdempotency(eventId: string, checksIdempotency: bool)
  {
    var s0 := DeliveryState({}, 0);
    var s1 := ProcessWebhook(s0, eventId, checksIdempotency);
    var s2 := ProcessWebhook(s1, eventId, checksIdempotency);
    s2.effectsApplied == 1
  }

  lemma IdempotentWebhookAppliesOnce(s: DeliveryState, eventId: string)
    requires eventId !in s.seenEvents
    ensures var s1 := ProcessWebhook(s, eventId, true);
            var s2 := ProcessWebhook(s1, eventId, true);
            s2.effectsApplied == s.effectsApplied + 1 && eventId in s2.seenEvents
  {
  }

  lemma IdempotentRedeliveryHolds(eventId: string)
    ensures WebhookIdempotency(eventId, true)
  {
    IdempotentWebhookAppliesOnce(DeliveryState({}, 0), eventId);
  }

  lemma NonIdempotentWebhookAppliesTwice(s: DeliveryState, eventId: string)
    ensures var s1 := ProcessWebhook(s, eventId, false);
            var s2 := ProcessWebhook(s1, eventId, false);
            s2.effectsApplied == s.effectsApplied + 2
  {
  }

  lemma NonIdempotentViolatesIdempotency(eventId: string)
    ensures !WebhookIdempotency(eventId, false)
  {
  }

  // ---- 4. Distributed lock release on all paths ----

  datatype LockOutcome = NormalReturn | ThrownError

  datatype LockState = LockState(
    held: bool,
    releasedOnNormal: bool,
    releasedOnThrow: bool
  )

  function AcquireAndRun(releaseInFinally: bool, releaseOnNormalOnly: bool, outcome: LockOutcome): LockState
  {
    var relNormal := releaseInFinally || releaseOnNormalOnly;
    var relThrow := releaseInFinally;
    var released := match outcome {
      case NormalReturn => relNormal
      case ThrownError => relThrow
    };
    LockState(!released, relNormal, relThrow)
  }

  predicate DistributedLockReleased(releaseInFinally: bool, releaseOnNormalOnly: bool)
  {
    !AcquireAndRun(releaseInFinally, releaseOnNormalOnly, NormalReturn).held &&
    !AcquireAndRun(releaseInFinally, releaseOnNormalOnly, ThrownError).held
  }

  lemma FinallyReleasesLockOnAllPaths(releaseOnNormalOnly: bool)
    ensures DistributedLockReleased(true, releaseOnNormalOnly)
  {
  }

  lemma MissingFinallyLeaksLockOnThrow(releaseOnNormalOnly: bool)
    ensures AcquireAndRun(false, releaseOnNormalOnly, ThrownError).held
    ensures !DistributedLockReleased(false, releaseOnNormalOnly)
  {
  }
}
