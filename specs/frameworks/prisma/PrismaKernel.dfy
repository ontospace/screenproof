// Prisma ORM correctness, isolation, concurrency, and field-projection kernel
// (quantifier-free for fast native and WASM verification):
// 1. TxClientIsolation: inside prisma.$transaction(async (tx) => ...), all database
//    operations must use the tx client rather than escaping to the outer prisma client,
//    otherwise rollback fails to undo escaped writes.
// 2. TenantScopeEnforced: mutations on a tenant-scoped model must include the tenant
//    predicate in where (or a composite unique key containing the tenant field).
// 3. NoFindThenCreateRace: findUnique/findFirst followed by create without upsert,
//    $transaction, or P2002 handling can duplicate or conflict under 2 concurrent requests.
// 4. SensitiveFieldsExcluded: returning a model with sensitive fields without select,
//    omit, or projection excluding them exposes sensitive columns.
module PrismaKernel {
  // ---- 1. Transaction client isolation ----

  datatype TxClientKind = TxScoped | OuterClient

  datatype TxDbState = TxDbState(
    committedRows: int,
    pendingTxRows: int,
    escapedRows: int
  )

  function ApplyTxOp(s: TxDbState, client: TxClientKind): TxDbState
  {
    match client {
      case TxScoped => TxDbState(s.committedRows, s.pendingTxRows + 1, s.escapedRows)
      case OuterClient => TxDbState(s.committedRows, s.pendingTxRows, s.escapedRows + 1)
    }
  }

  function RollbackTx(s: TxDbState): TxDbState
  {
    TxDbState(s.committedRows, 0, s.escapedRows)
  }

  predicate RollbackIsClean(s: TxDbState)
  {
    var r := RollbackTx(s);
    r.pendingTxRows == 0 && r.escapedRows == 0
  }

  predicate IsTxClientCallSafe(usesOuterClient: bool)
  {
    !usesOuterClient
  }

  function RunTxOps(s: TxDbState, ops: seq<TxClientKind>): TxDbState
    decreases |ops|
  {
    if |ops| == 0 then s
    else RunTxOps(ApplyTxOp(s, ops[0]), ops[1..])
  }

  lemma TxClientIsolationHolds()
    ensures IsTxClientCallSafe(false)
  {
  }

  lemma ScopedOpKeepsRollbackClean(s: TxDbState)
    requires s.escapedRows == 0
    ensures RollbackIsClean(ApplyTxOp(s, TxScoped))
  {
  }

  lemma EscapedOpSurvivesRollback(s: TxDbState)
    requires s.escapedRows >= 0
    ensures ApplyTxOp(s, OuterClient).escapedRows > 0
    ensures !RollbackIsClean(ApplyTxOp(s, OuterClient))
  {
  }

  lemma ScopedAndRollbackLeavesNoEscapes()
    ensures var s := RunTxOps(TxDbState(5, 0, 0), [TxScoped, TxScoped]);
            RollbackIsClean(s) && RollbackTx(s).committedRows == 5
  {
  }

  lemma EscapedWriteBreaksRollback()
    ensures var s := RunTxOps(TxDbState(5, 0, 0), [TxScoped, OuterClient]);
            !RollbackIsClean(s) && RollbackTx(s).escapedRows == 1
  {
  }

  // ---- 2. Tenant scope enforcement on mutations ----

  datatype TenantScopeMode =
    | UnscopedTenant
    | TenantScopedField
    | CompositeUniqueWithTenant

  datatype TenantMutationResult = TenantMutationResult(
    affectedRows: int,
    foreignTenantAffected: int
  )

  predicate IsTenantScoped(mode: TenantScopeMode)
  {
    !mode.UnscopedTenant?
  }

  function ApplyTenantMutation(
    sameTenantRows: int,
    otherTenantRows: int,
    mode: TenantScopeMode
  ): TenantMutationResult
  {
    match mode {
      case UnscopedTenant =>
        TenantMutationResult(sameTenantRows + otherTenantRows, otherTenantRows)
      case TenantScopedField =>
        TenantMutationResult(sameTenantRows, 0)
      case CompositeUniqueWithTenant =>
        TenantMutationResult(sameTenantRows, 0)
    }
  }

  predicate TenantScopeEnforced(
    sameTenantRows: int,
    otherTenantRows: int,
    mode: TenantScopeMode
  )
  {
    sameTenantRows >= 0 && otherTenantRows > 0 ==>
      ApplyTenantMutation(sameTenantRows, otherTenantRows, mode).foreignTenantAffected == 0
  }

  lemma ScopedMutationProtectsForeignTenants(
    sameTenantRows: int,
    otherTenantRows: int,
    mode: TenantScopeMode
  )
    requires sameTenantRows >= 0 && otherTenantRows > 0
    requires IsTenantScoped(mode)
    ensures ApplyTenantMutation(sameTenantRows, otherTenantRows, mode).foreignTenantAffected == 0
    ensures TenantScopeEnforced(sameTenantRows, otherTenantRows, mode)
  {
  }

  lemma UnscopedMutationAffectsForeignTenants(sameTenantRows: int, otherTenantRows: int)
    requires sameTenantRows >= 0 && otherTenantRows > 0
    ensures ApplyTenantMutation(sameTenantRows, otherTenantRows, UnscopedTenant).foreignTenantAffected == otherTenantRows
    ensures !TenantScopeEnforced(sameTenantRows, otherTenantRows, UnscopedTenant)
  {
  }

  lemma UnscopedTenantDeleteExample()
    ensures ApplyTenantMutation(1, 3, UnscopedTenant).foreignTenantAffected == 3
    ensures !TenantScopeEnforced(1, 3, UnscopedTenant)
  {
  }

  // ---- 3. Find-then-create race freedom ----

  datatype CreateConcurrencyMode =
    | UnguardedFindThenCreate
    | AtomicUpsert
    | SerializableTransaction
    | UniqueConstraintRetry

  datatype CreateRaceOutcome = CreateRaceOutcome(
    createdCount: int,
    conflictCount: int
  )

  predicate IsRaceSafeCreate(mode: CreateConcurrencyMode)
  {
    !mode.UnguardedFindThenCreate?
  }

  function SimulateConcurrentCreate(
    alreadyExists: bool,
    mode: CreateConcurrencyMode
  ): CreateRaceOutcome
  {
    if alreadyExists then
      CreateRaceOutcome(0, 0)
    else
      match mode {
        case UnguardedFindThenCreate => CreateRaceOutcome(2, 0)
        case AtomicUpsert => CreateRaceOutcome(1, 0)
        case SerializableTransaction => CreateRaceOutcome(1, 1)
        case UniqueConstraintRetry => CreateRaceOutcome(1, 1)
      }
  }

  predicate NoFindThenCreateRace(mode: CreateConcurrencyMode)
  {
    SimulateConcurrentCreate(false, mode).createdCount <= 1
  }

  lemma GuardedCreatePreventsDuplicates(mode: CreateConcurrencyMode)
    requires IsRaceSafeCreate(mode)
    ensures NoFindThenCreateRace(mode)
    ensures SimulateConcurrentCreate(false, mode).createdCount == 1
  {
  }

  lemma UnguardedFindThenCreateDuplicates()
    ensures SimulateConcurrentCreate(false, UnguardedFindThenCreate).createdCount == 2
    ensures !NoFindThenCreateRace(UnguardedFindThenCreate)
  {
  }

  // ---- 4. Sensitive field exclusion on returns ----

  datatype FieldProjectionMode =
    | FullModelReturn
    | SelectExcludesSensitive
    | OmitExcludesSensitive
    | MappedSafeReturn

  predicate IsSensitiveExcluded(mode: FieldProjectionMode)
  {
    !mode.FullModelReturn?
  }

  function ExposedSensitiveCount(sensitiveCount: int, mode: FieldProjectionMode): int
  {
    match mode {
      case FullModelReturn => sensitiveCount
      case SelectExcludesSensitive => 0
      case OmitExcludesSensitive => 0
      case MappedSafeReturn => 0
    }
  }

  predicate SensitiveFieldsExcluded(sensitiveCount: int, mode: FieldProjectionMode)
  {
    sensitiveCount > 0 ==> ExposedSensitiveCount(sensitiveCount, mode) == 0
  }

  lemma ProjectionExcludesSensitiveFields(sensitiveCount: int, mode: FieldProjectionMode)
    requires sensitiveCount > 0
    requires IsSensitiveExcluded(mode)
    ensures ExposedSensitiveCount(sensitiveCount, mode) == 0
    ensures SensitiveFieldsExcluded(sensitiveCount, mode)
  {
  }

  lemma FullReturnLeaksSensitiveFields(sensitiveCount: int)
    requires sensitiveCount > 0
    ensures ExposedSensitiveCount(sensitiveCount, FullModelReturn) == sensitiveCount
    ensures !SensitiveFieldsExcluded(sensitiveCount, FullModelReturn)
  {
  }

  lemma PasswordHashLeakExample()
    ensures ExposedSensitiveCount(2, FullModelReturn) == 2
    ensures !SensitiveFieldsExcluded(2, FullModelReturn)
  {
  }
}
