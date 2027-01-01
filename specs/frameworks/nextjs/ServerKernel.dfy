// Next.js Server semantics kernel (inductive proofs over arbitrary traces, maps, and nesting depths):
// 1. CrossTenantWriteFreedom: session/role/tenant Server Action traces never mutate foreign/unauthenticated rows
// 2. TenantKeyIsolated & RevalidateTag: multi-tenant cache map non-interference, None-key leak witness, tag eviction
// 3. InHandlerAuthAllows: CVE-2025-29927 subrequest bypass header & matcher gap vs in-handler auth + CSRF
// 4. UnwindStack: nested try/catch/finally stack unwinding for NEXT_REDIRECT / NEXT_NOT_FOUND / NEXT_HTTP_ERROR_FALLBACK
module NextjsServerKernel {
  datatype Option<T> = None | Some(value: T)

  // ---- 1. Session / role / tenant Server Action trace ----

  datatype Session = Session(
    principalId: nat,
    tenantId: nat,
    roles: set<nat>,
    revoked: bool
  )

  datatype TenantRow = TenantRow(
    ownerTenant: nat,
    payload: int,
    version: nat
  )

  type DbTable = map<nat, TenantRow>

  datatype ActionOp =
    | VerifySession(session: Session)
    | MutateTenantRow(rowId: nat, requiredRole: nat, newPayload: int)
    | RevokeSession
    | ReadRow(rowId: nat)

  datatype ActionState = ActionState(
    db: DbTable,
    activeSession: Option<Session>,
    authorizedWrites: nat,
    crossTenantWrites: nat,
    unauthWrites: nat,
    lastRead: Option<TenantRow>
  )

  predicate CanMutateRow(sess: Option<Session>, row: TenantRow, requiredRole: nat)
  {
    sess.Some? &&
    !sess.value.revoked &&
    sess.value.tenantId == row.ownerTenant &&
    requiredRole in sess.value.roles
  }

  predicate CrossTenantWriteFreedom(s: ActionState)
  {
    s.crossTenantWrites == 0 && s.unauthWrites == 0
  }

  function InitActionState(db: DbTable): ActionState
  {
    ActionState(db, None, 0, 0, 0, None)
  }

  function ApplyMutate(s: ActionState, rowId: nat, requiredRole: nat, newPayload: int): ActionState
  {
    if rowId !in s.db then
      s
    else
      var row := s.db[rowId];
      var updated := TenantRow(row.ownerTenant, newPayload, row.version + 1);
      var nextDb := s.db[rowId := updated];
      match s.activeSession {
        case None =>
          ActionState(nextDb, s.activeSession, s.authorizedWrites, s.crossTenantWrites, s.unauthWrites + 1, s.lastRead)
        case Some(sess) =>
          if sess.revoked then
            ActionState(nextDb, s.activeSession, s.authorizedWrites, s.crossTenantWrites, s.unauthWrites + 1, s.lastRead)
          else if sess.tenantId != row.ownerTenant then
            ActionState(nextDb, s.activeSession, s.authorizedWrites, s.crossTenantWrites + 1, s.unauthWrites, s.lastRead)
          else if requiredRole !in sess.roles then
            ActionState(nextDb, s.activeSession, s.authorizedWrites, s.crossTenantWrites, s.unauthWrites + 1, s.lastRead)
          else
            ActionState(nextDb, s.activeSession, s.authorizedWrites + 1, s.crossTenantWrites, s.unauthWrites, s.lastRead)
      }
  }

  function StepAction(s: ActionState, op: ActionOp): ActionState
  {
    match op {
      case VerifySession(sess) =>
        ActionState(s.db, Some(sess), s.authorizedWrites, s.crossTenantWrites, s.unauthWrites, s.lastRead)
      case RevokeSession =>
        match s.activeSession {
          case None => s
          case Some(sess) =>
            var revokedSess := Session(sess.principalId, sess.tenantId, sess.roles, true);
            ActionState(s.db, Some(revokedSess), s.authorizedWrites, s.crossTenantWrites, s.unauthWrites, s.lastRead)
        }
      case MutateTenantRow(rowId, requiredRole, newPayload) =>
        ApplyMutate(s, rowId, requiredRole, newPayload)
      case ReadRow(rowId) =>
        var read := if rowId in s.db then Some(s.db[rowId]) else None;
        ActionState(s.db, s.activeSession, s.authorizedWrites, s.crossTenantWrites, s.unauthWrites, read)
    }
  }

  function RunActionTrace(s: ActionState, ops: seq<ActionOp>): ActionState
    decreases |ops|
  {
    if |ops| == 0 then s
    else RunActionTrace(StepAction(s, ops[0]), ops[1..])
  }

  predicate OpWriteAuthorized(s: ActionState, op: ActionOp)
  {
    match op {
      case MutateTenantRow(rowId, requiredRole, _) =>
        rowId in s.db ==> CanMutateRow(s.activeSession, s.db[rowId], requiredRole)
      case _ => true
    }
  }

  predicate AllWritesAuthorized(s: ActionState, ops: seq<ActionOp>)
    decreases |ops|
  {
    if |ops| == 0 then true
    else OpWriteAuthorized(s, ops[0]) && AllWritesAuthorized(StepAction(s, ops[0]), ops[1..])
  }

  predicate AllSessionsInTenant(ops: seq<ActionOp>, tenantId: nat)
    decreases |ops|
  {
    if |ops| == 0 then true
    else
      (match ops[0] {
        case VerifySession(sess) => sess.tenantId == tenantId
        case _ => true
      }) && AllSessionsInTenant(ops[1..], tenantId)
  }

  lemma StepActionPreservesOwners(s: ActionState, op: ActionOp)
    ensures forall id :: id in s.db ==> id in StepAction(s, op).db && StepAction(s, op).db[id].ownerTenant == s.db[id].ownerTenant
  {
  }

  lemma AuthorizedTracePreservesCrossTenantWriteFreedom(s: ActionState, ops: seq<ActionOp>)
    requires CrossTenantWriteFreedom(s)
    requires AllWritesAuthorized(s, ops)
    ensures CrossTenantWriteFreedom(RunActionTrace(s, ops))
    ensures forall id :: id in s.db ==> id in RunActionTrace(s, ops).db && RunActionTrace(s, ops).db[id].ownerTenant == s.db[id].ownerTenant
    decreases |ops|
  {
    if |ops| > 0 {
      var next := StepAction(s, ops[0]);
      StepActionPreservesOwners(s, ops[0]);
      AuthorizedTracePreservesCrossTenantWriteFreedom(next, ops[1..]);
    }
  }

  lemma AuthorizedTenantTracePreservesForeignRows(s: ActionState, ops: seq<ActionOp>, t: nat)
    requires CrossTenantWriteFreedom(s)
    requires AllWritesAuthorized(s, ops)
    requires AllSessionsInTenant(ops, t)
    requires s.activeSession.Some? ==> s.activeSession.value.tenantId == t
    ensures forall id :: id in s.db && s.db[id].ownerTenant != t ==>
      id in RunActionTrace(s, ops).db && RunActionTrace(s, ops).db[id] == s.db[id]
    decreases |ops|
  {
    if |ops| > 0 {
      var next := StepAction(s, ops[0]);
      AuthorizedTenantTracePreservesForeignRows(next, ops[1..], t);
    }
  }

  lemma AuthorizedWriteSucceeds(db: DbTable, sess: Session, rowId: nat, reqRole: nat, newPayload: int)
    requires rowId in db
    requires !sess.revoked
    requires sess.tenantId == db[rowId].ownerTenant
    requires reqRole in sess.roles
    ensures var end := RunActionTrace(InitActionState(db), [VerifySession(sess), MutateTenantRow(rowId, reqRole, newPayload)]);
      CrossTenantWriteFreedom(end) &&
      end.authorizedWrites == 1 &&
      rowId in end.db &&
      end.db[rowId].payload == newPayload &&
      end.db[rowId].version == db[rowId].version + 1
  {
    var s0 := InitActionState(db);
    var op1 := VerifySession(sess);
    var op2 := MutateTenantRow(rowId, reqRole, newPayload);
    var ops := [op1, op2];
    assert ops[0] == op1 && ops[1..] == [op2];
    var s1 := StepAction(s0, op1);
    assert [op2][0] == op2 && [op2][1..] == [];
    assert RunActionTrace(s0, ops) == RunActionTrace(s1, [op2]);
    assert RunActionTrace(s1, [op2]) == StepAction(s1, op2);
  }

  lemma UnauthenticatedWriteViolatesFreedom(db: DbTable, rowId: nat, reqRole: nat, newPayload: int)
    requires rowId in db
    ensures var end := StepAction(InitActionState(db), MutateTenantRow(rowId, reqRole, newPayload));
      !CrossTenantWriteFreedom(end) && end.unauthWrites == 1
  {
  }

  lemma WrongTenantWriteViolatesFreedom(db: DbTable, sess: Session, rowId: nat, reqRole: nat, newPayload: int)
    requires rowId in db
    requires !sess.revoked
    requires reqRole in sess.roles
    requires sess.tenantId != db[rowId].ownerTenant
    ensures var end := RunActionTrace(InitActionState(db), [VerifySession(sess), MutateTenantRow(rowId, reqRole, newPayload)]);
      !CrossTenantWriteFreedom(end) && end.crossTenantWrites == 1
  {
    var s0 := InitActionState(db);
    var op1 := VerifySession(sess);
    var op2 := MutateTenantRow(rowId, reqRole, newPayload);
    var ops := [op1, op2];
    assert ops[0] == op1 && ops[1..] == [op2];
    var s1 := StepAction(s0, op1);
    assert [op2][0] == op2 && [op2][1..] == [];
    assert RunActionTrace(s0, ops) == RunActionTrace(s1, [op2]);
    assert RunActionTrace(s1, [op2]) == StepAction(s1, op2);
    assert RunActionTrace(s0, ops) == StepAction(s1, op2);
  }

  lemma PostRevocationWriteViolatesFreedom(db: DbTable, sess: Session, rowId: nat, reqRole: nat, newPayload: int)
    requires rowId in db
    requires !sess.revoked
    requires sess.tenantId == db[rowId].ownerTenant
    requires reqRole in sess.roles
    ensures var end := RunActionTrace(InitActionState(db), [VerifySession(sess), RevokeSession, MutateTenantRow(rowId, reqRole, newPayload)]);
      !CrossTenantWriteFreedom(end) && end.unauthWrites == 1
  {
    var s0 := InitActionState(db);
    var op1 := VerifySession(sess);
    var op2 := RevokeSession;
    var op3 := MutateTenantRow(rowId, reqRole, newPayload);
    var ops := [op1, op2, op3];
    assert ops[0] == op1 && ops[1..] == [op2, op3];
    var s1 := StepAction(s0, op1);
    assert [op2, op3][0] == op2 && [op2, op3][1..] == [op3];
    var s2 := StepAction(s1, op2);
    assert [op3][0] == op3 && [op3][1..] == [];
    assert RunActionTrace(s0, ops) == RunActionTrace(s1, [op2, op3]);
    assert RunActionTrace(s1, [op2, op3]) == RunActionTrace(s2, [op3]);
    assert RunActionTrace(s2, [op3]) == StepAction(s2, op3);
    assert RunActionTrace(s0, ops) == StepAction(s2, op3);
  }

  lemma MissingRoleWriteViolatesFreedom(db: DbTable, sess: Session, rowId: nat, reqRole: nat, newPayload: int)
    requires rowId in db
    requires !sess.revoked
    requires sess.tenantId == db[rowId].ownerTenant
    requires reqRole !in sess.roles
    ensures var end := RunActionTrace(InitActionState(db), [VerifySession(sess), MutateTenantRow(rowId, reqRole, newPayload)]);
      !CrossTenantWriteFreedom(end) && end.unauthWrites == 1
  {
    var s0 := InitActionState(db);
    var op1 := VerifySession(sess);
    var op2 := MutateTenantRow(rowId, reqRole, newPayload);
    var ops := [op1, op2];
    assert ops[0] == op1 && ops[1..] == [op2];
    var s1 := StepAction(s0, op1);
    assert [op2][0] == op2 && [op2][1..] == [];
    assert RunActionTrace(s0, ops) == RunActionTrace(s1, [op2]);
    assert RunActionTrace(s1, [op2]) == StepAction(s1, op2);
    assert RunActionTrace(s0, ops) == StepAction(s1, op2);
  }

  // ---- 2. Multi-tenant cache map & revalidation coherence ----

  datatype CacheKey = CacheKey(
    routeId: nat,
    tenantKey: Option<nat>,
    extraKey: nat
  )

  datatype CacheEntry = CacheEntry(
    ownerTenant: nat,
    payload: int,
    generation: nat,
    tags: set<nat>
  )

  type CacheStore = map<CacheKey, CacheEntry>

  datatype CacheOp =
    | Put(key: CacheKey, entry: CacheEntry)
    | Get(key: CacheKey, requesterTenant: nat)
    | RevalidateTag(tag: nat)

  datatype CacheState = CacheState(
    store: CacheStore,
    generation: nat,
    lastRead: Option<CacheEntry>,
    crossTenantReads: nat
  )

  function InitCacheState(): CacheState
  {
    CacheState(map[], 0, None, 0)
  }

  function EvictTag(store: CacheStore, tag: nat): CacheStore
  {
    map k | k in store && tag !in store[k].tags :: store[k]
  }

  predicate TenantKeyIsolated(store: CacheStore)
  {
    forall k :: k in store && k.tenantKey.Some? ==> store[k].ownerTenant == k.tenantKey.value
  }

  function StepCache(s: CacheState, op: CacheOp): CacheState
  {
    match op {
      case Put(k, e) =>
        var stamped := CacheEntry(e.ownerTenant, e.payload, s.generation, e.tags);
        CacheState(s.store[k := stamped], s.generation + 1, s.lastRead, s.crossTenantReads)
      case Get(k, reqTenant) =>
        if k in s.store then
          var e := s.store[k];
          var leak := if e.ownerTenant != reqTenant then 1 else 0;
          CacheState(s.store, s.generation, Some(e), s.crossTenantReads + leak)
        else
          CacheState(s.store, s.generation, None, s.crossTenantReads)
      case RevalidateTag(tag) =>
        CacheState(EvictTag(s.store, tag), s.generation + 1, s.lastRead, s.crossTenantReads)
    }
  }

  function RunCacheTrace(s: CacheState, ops: seq<CacheOp>): CacheState
    decreases |ops|
  {
    if |ops| == 0 then s
    else RunCacheTrace(StepCache(s, ops[0]), ops[1..])
  }

  predicate CacheOpsTenantScoped(ops: seq<CacheOp>)
    decreases |ops|
  {
    if |ops| == 0 then true
    else
      (match ops[0] {
        case Put(k, e) => k.tenantKey.Some? && e.ownerTenant == k.tenantKey.value
        case Get(k, reqTenant) => k.tenantKey.Some? && k.tenantKey.value == reqTenant
        case RevalidateTag(_) => true
      }) && CacheOpsTenantScoped(ops[1..])
  }

  lemma EvictTagPreservesIsolation(store: CacheStore, tag: nat)
    requires TenantKeyIsolated(store)
    ensures TenantKeyIsolated(EvictTag(store, tag))
  {
  }

  lemma RevalidateTagEvictsAllTagged(store: CacheStore, tag: nat)
    ensures forall k :: k in EvictTag(store, tag) ==> tag !in EvictTag(store, tag)[k].tags
    ensures forall k :: k in store && tag !in store[k].tags ==> k in EvictTag(store, tag) && EvictTag(store, tag)[k] == store[k]
    ensures forall k :: k in store && tag in store[k].tags ==> k !in EvictTag(store, tag)
  {
  }

  lemma RevalidateTagStepCoherence(s: CacheState, tag: nat)
    ensures var s1 := StepCache(s, RevalidateTag(tag));
      s1.generation == s.generation + 1 &&
      (forall k :: k in s1.store ==> tag !in s1.store[k].tags) &&
      (forall k :: k in s.store && tag !in s.store[k].tags ==> k in s1.store && s1.store[k] == s.store[k])
  {
    RevalidateTagEvictsAllTagged(s.store, tag);
  }

  lemma TenantScopedTraceNoInterference(s: CacheState, ops: seq<CacheOp>)
    requires TenantKeyIsolated(s.store)
    requires CacheOpsTenantScoped(ops)
    ensures var end := RunCacheTrace(s, ops);
      TenantKeyIsolated(end.store) &&
      end.crossTenantReads == s.crossTenantReads &&
      end.generation >= s.generation
    decreases |ops|
  {
    if |ops| > 0 {
      var next := StepCache(s, ops[0]);
      match ops[0] {
        case Put(_, _) =>
        case Get(k, reqTenant) =>
          if k in s.store {
            assert s.store[k].ownerTenant == k.tenantKey.value;
            assert s.store[k].ownerTenant == reqTenant;
          }
        case RevalidateTag(tag) =>
          EvictTagPreservesIsolation(s.store, tag);
      }
      TenantScopedTraceNoInterference(next, ops[1..]);
    }
  }

  lemma DistinctTenantKeysNeverCollide(s: CacheState, routeId: nat, extraKey: nat, t1: nat, t2: nat, entry1: CacheEntry)
    requires t1 != t2
    requires TenantKeyIsolated(s.store)
    requires entry1.ownerTenant == t1
    ensures var s1 := StepCache(s, Put(CacheKey(routeId, Some(t1), extraKey), entry1));
      var s2 := StepCache(s1, Get(CacheKey(routeId, Some(t2), extraKey), t2));
      s2.crossTenantReads == s.crossTenantReads &&
      (s2.lastRead.Some? ==> s2.lastRead.value.ownerTenant == t2)
  {
  }

  lemma NoneTenantKeyLeaksCrossTenant(s: CacheState, routeId: nat, extraKey: nat, t1: nat, t2: nat, payload: int, tags: set<nat>)
    requires t1 != t2
    ensures var k := CacheKey(routeId, None, extraKey);
      var s1 := StepCache(s, Put(k, CacheEntry(t1, payload, 0, tags)));
      var s2 := StepCache(s1, Get(k, t2));
      s2.lastRead.Some? &&
      s2.lastRead.value.ownerTenant == t1 &&
      s2.lastRead.value.payload == payload &&
      s2.lastRead.value.generation == s.generation &&
      s2.crossTenantReads == s.crossTenantReads + 1
  {
  }

  // ---- 3. Middleware bypass (CVE-2025-29927) & matcher gap ----

  datatype IncomingRequest = IncomingRequest(
    path: nat,
    hasSubrequestBypassHeader: bool,
    sessionValid: bool,
    csrfOriginMatches: bool
  )

  datatype MiddlewareMatcher = MiddlewareMatcher(
    coveredPaths: set<nat>
  )

  predicate MiddlewareRuns(req: IncomingRequest, matcher: MiddlewareMatcher)
  {
    req.path in matcher.coveredPaths && !req.hasSubrequestBypassHeader
  }

  predicate RequestAuthorized(req: IncomingRequest)
  {
    req.sessionValid && req.csrfOriginMatches
  }

  predicate MiddlewareOnlyAllows(req: IncomingRequest, matcher: MiddlewareMatcher)
  {
    if MiddlewareRuns(req, matcher) then RequestAuthorized(req) else true
  }

  predicate InHandlerAuthAllows(req: IncomingRequest, matcher: MiddlewareMatcher)
  {
    RequestAuthorized(req)
  }

  predicate SafeMutation(req: IncomingRequest, allows: bool)
  {
    !allows || RequestAuthorized(req)
  }

  lemma InHandlerAuthSafeForAllRequests(req: IncomingRequest, matcher: MiddlewareMatcher)
    ensures SafeMutation(req, InHandlerAuthAllows(req, matcher))
    ensures InHandlerAuthAllows(req, matcher) <==> (req.sessionValid && req.csrfOriginMatches)
  {
  }

  lemma MiddlewareOnlyFailsOnBypassHeader(path: nat, matcher: MiddlewareMatcher, csrfOk: bool)
    requires path in matcher.coveredPaths
    ensures var req := IncomingRequest(path, true, false, csrfOk);
      !MiddlewareRuns(req, matcher) &&
      MiddlewareOnlyAllows(req, matcher) &&
      !SafeMutation(req, MiddlewareOnlyAllows(req, matcher))
  {
  }

  lemma MiddlewareOnlyFailsOnCsrfBypassHeader(path: nat, matcher: MiddlewareMatcher)
    requires path in matcher.coveredPaths
    ensures var req := IncomingRequest(path, true, true, false);
      !MiddlewareRuns(req, matcher) &&
      MiddlewareOnlyAllows(req, matcher) &&
      !SafeMutation(req, MiddlewareOnlyAllows(req, matcher))
  {
  }

  lemma MiddlewareOnlyFailsOnMatcherGap(path: nat, matcher: MiddlewareMatcher, csrfOk: bool)
    requires path !in matcher.coveredPaths
    ensures var req := IncomingRequest(path, false, false, csrfOk);
      !MiddlewareRuns(req, matcher) &&
      MiddlewareOnlyAllows(req, matcher) &&
      !SafeMutation(req, MiddlewareOnlyAllows(req, matcher))
  {
  }

  lemma MiddlewareOnlyCharacterization(req: IncomingRequest, matcher: MiddlewareMatcher)
    requires !RequestAuthorized(req)
    ensures SafeMutation(req, MiddlewareOnlyAllows(req, matcher)) <==> MiddlewareRuns(req, matcher)
  {
  }

  // ---- 4. Nested try/catch/finally stack unwinding for Next.js control-flow signals ----

  datatype NextControlSignal =
    | NEXT_REDIRECT(targetId: nat)
    | NEXT_NOT_FOUND
    | NEXT_HTTP_ERROR_FALLBACK(status: nat)

  datatype Frame =
    | TryCatch(rethrowsNextDigest: bool)
    | TryFinally

  datatype UnwindOutcome =
    | Delivered(sig: NextControlSignal)
    | Swallowed(sig: NextControlSignal, atDepth: nat)

  function UnwindStackFrom(sig: NextControlSignal, frames: seq<Frame>, depth: nat): UnwindOutcome
    decreases |frames|
  {
    if |frames| == 0 then
      Delivered(sig)
    else
      match frames[0] {
        case TryFinally => UnwindStackFrom(sig, frames[1..], depth + 1)
        case TryCatch(rethrows) =>
          if rethrows then UnwindStackFrom(sig, frames[1..], depth + 1)
          else Swallowed(sig, depth)
      }
  }

  function UnwindStack(sig: NextControlSignal, frames: seq<Frame>): UnwindOutcome
  {
    UnwindStackFrom(sig, frames, 0)
  }

  predicate AllCatchFramesRethrow(frames: seq<Frame>)
  {
    forall i :: 0 <= i < |frames| ==> (frames[i].TryCatch? ==> frames[i].rethrowsNextDigest)
  }

  lemma UnwindStackFromShift(sig: NextControlSignal, frames: seq<Frame>, d1: nat, d2: nat)
    ensures UnwindStackFrom(sig, frames, d1).Delivered? <==> UnwindStackFrom(sig, frames, d2).Delivered?
    ensures UnwindStackFrom(sig, frames, d1).Swallowed? ==>
      UnwindStackFrom(sig, frames, d2).Swallowed? &&
      UnwindStackFrom(sig, frames, d1).atDepth - d1 == UnwindStackFrom(sig, frames, d2).atDepth - d2 &&
      UnwindStackFrom(sig, frames, d1).sig == sig
    decreases |frames|
  {
    if |frames| > 0 {
      match frames[0] {
        case TryFinally => UnwindStackFromShift(sig, frames[1..], d1 + 1, d2 + 1);
        case TryCatch(rethrows) =>
          if rethrows {
            UnwindStackFromShift(sig, frames[1..], d1 + 1, d2 + 1);
          }
      }
    }
  }

  lemma UnwindDeliversIffAllRethrowFrom(sig: NextControlSignal, frames: seq<Frame>, depth: nat)
    ensures UnwindStackFrom(sig, frames, depth) == Delivered(sig) <==> AllCatchFramesRethrow(frames)
    ensures UnwindStackFrom(sig, frames, depth).Delivered? <==> AllCatchFramesRethrow(frames)
    decreases |frames|
  {
    if |frames| == 0 {
    } else {
      match frames[0] {
        case TryFinally =>
          UnwindDeliversIffAllRethrowFrom(sig, frames[1..], depth + 1);
        case TryCatch(rethrows) =>
          if rethrows {
            UnwindDeliversIffAllRethrowFrom(sig, frames[1..], depth + 1);
          } else {
            assert frames[0].TryCatch? && !frames[0].rethrowsNextDigest;
          }
      }
    }
  }

  lemma UnwindDeliversIffAllRethrow(sig: NextControlSignal, frames: seq<Frame>)
    ensures UnwindStack(sig, frames) == Delivered(sig) <==> AllCatchFramesRethrow(frames)
    ensures UnwindStack(sig, frames).Delivered? <==> AllCatchFramesRethrow(frames)
  {
    UnwindDeliversIffAllRethrowFrom(sig, frames, 0);
  }

  lemma SwallowingCatchSuppressesFrom(sig: NextControlSignal, frames: seq<Frame>, k: nat, depth: nat)
    requires k < |frames|
    requires frames[k] == TryCatch(false)
    ensures UnwindStackFrom(sig, frames, depth).Swallowed?
    ensures UnwindStackFrom(sig, frames, depth).atDepth <= depth + k
    ensures (forall i :: 0 <= i < k ==> (frames[i].TryCatch? ==> frames[i].rethrowsNextDigest)) ==>
      UnwindStackFrom(sig, frames, depth) == Swallowed(sig, depth + k)
    decreases k
  {
    if k == 0 {
    } else {
      match frames[0] {
        case TryFinally =>
          SwallowingCatchSuppressesFrom(sig, frames[1..], k - 1, depth + 1);
        case TryCatch(rethrows) =>
          if rethrows {
            SwallowingCatchSuppressesFrom(sig, frames[1..], k - 1, depth + 1);
          }
      }
    }
  }

  lemma SwallowingCatchSuppresses(sig: NextControlSignal, frames: seq<Frame>, k: nat)
    requires k < |frames|
    requires frames[k] == TryCatch(false)
    ensures UnwindStack(sig, frames).Swallowed?
    ensures UnwindStack(sig, frames).atDepth <= k
    ensures (forall i :: 0 <= i < k ==> (frames[i].TryCatch? ==> frames[i].rethrowsNextDigest)) ==>
      UnwindStack(sig, frames) == Swallowed(sig, k)
  {
    SwallowingCatchSuppressesFrom(sig, frames, k, 0);
  }

  lemma UnwindAppendDelivered(sig: NextControlSignal, inner: seq<Frame>, outer: seq<Frame>)
    ensures UnwindStack(sig, inner + outer).Delivered? <==>
      (UnwindStack(sig, inner).Delivered? && UnwindStack(sig, outer).Delivered?)
  {
    UnwindDeliversIffAllRethrow(sig, inner + outer);
    UnwindDeliversIffAllRethrow(sig, inner);
    UnwindDeliversIffAllRethrow(sig, outer);
    if AllCatchFramesRethrow(inner + outer) {
      forall i | 0 <= i < |inner|
        ensures inner[i].TryCatch? ==> inner[i].rethrowsNextDigest
      {
        assert (inner + outer)[i] == inner[i];
      }
      forall j | 0 <= j < |outer|
        ensures outer[j].TryCatch? ==> outer[j].rethrowsNextDigest
      {
        assert (inner + outer)[|inner| + j] == outer[j];
      }
    }
    if AllCatchFramesRethrow(inner) && AllCatchFramesRethrow(outer) {
      forall k | 0 <= k < |inner + outer|
        ensures (inner + outer)[k].TryCatch? ==> (inner + outer)[k].rethrowsNextDigest
      {
        if k < |inner| {
          assert (inner + outer)[k] == inner[k];
        } else {
          assert (inner + outer)[k] == outer[k - |inner|];
        }
      }
    }
  }

  // Source composition binds each observed throw to its allocation token.
  datatype SourceSignalOp = RaisedSourceSignal(token: nat) | FinishSourceThrow(token: nat) | FinishSourceNormally
  datatype SourceSignalState = SourceSignalState(raised: set<nat>, delivered: Option<nat>)

  function InitSourceSignal(): SourceSignalState {
    SourceSignalState({}, None)
  }

  function StepSourceSignal(s: SourceSignalState, op: SourceSignalOp): SourceSignalState {
    match op
      case RaisedSourceSignal(token) => SourceSignalState(s.raised + {token}, s.delivered)
      case FinishSourceThrow(token) => SourceSignalState(s.raised, Some(token))
      case FinishSourceNormally => SourceSignalState(s.raised, None)
  }

  predicate SourceSignalPreserved(s: SourceSignalState, token: nat) {
    token !in s.raised || s.delivered == Some(token)
  }

  // Logical input partitions of a single cache site before storage. Argument and bound-value
  // entries are serializable strings. The extra unstable_cache component is its actual join.
  datatype SourceCacheKey = SourceCacheKey(arguments: seq<seq<int>>, bound: seq<seq<int>>, extra: seq<int>)

  predicate CacheKeyPreservesTenant(a: SourceCacheKey, b: SourceCacheKey, tenantA: seq<seq<int>>, tenantB: seq<seq<int>>) {
    a == b ==> tenantA == tenantB
  }

  // A source identity check takes effect only on the modeled success continuation.
  datatype SourceAuthOp = SourceIdentityCheck(token: nat, verified: bool) | SourceIdentityChanged(token: nat) | SourcePersistentWrite
  datatype SourceAuthState = SourceAuthState(authenticated: set<nat>, writesBeforeAuth: nat)

  function InitSourceAuth(): SourceAuthState {
    SourceAuthState({}, 0)
  }

  function StepSourceAuth(s: SourceAuthState, op: SourceAuthOp): SourceAuthState {
    match op
      case SourceIdentityCheck(token, verified) => SourceAuthState(if verified then s.authenticated + {token} else s.authenticated, s.writesBeforeAuth)
      case SourceIdentityChanged(token) => SourceAuthState(s.authenticated - {token}, s.writesBeforeAuth)
      case SourcePersistentWrite => SourceAuthState(s.authenticated, s.writesBeforeAuth + (if s.authenticated != {} then 0 else 1))
  }

  predicate SourceWritesAuthorized(s: SourceAuthState) {
    s.writesBeforeAuth == 0
  }

  lemma SameFixedFrameImpliesSameSegment(prefix: seq<int>, first: seq<int>, second: seq<int>, suffix: seq<int>)
    requires prefix + first + suffix == prefix + second + suffix
    ensures first == second
  {
    assert |prefix + first + suffix| == |prefix| + |first| + |suffix|;
    assert |prefix + second + suffix| == |prefix| + |second| + |suffix|;
    assert |first| == |second|;
    assert (prefix + first + suffix)[..|prefix| + |first|] == prefix + first;
    assert (prefix + second + suffix)[..|prefix| + |second|] == prefix + second;
    assert prefix + first == prefix + second;
    assert (prefix + first)[|prefix|..] == first;
    assert (prefix + second)[|prefix|..] == second;
  }
}
