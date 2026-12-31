// Next.js Server semantics kernel (quantifier-free for fast native and WASM verification):
// 1. ServerActionAuthDominatesMutation: "use server" mutations require AuthCheck before DbWrite
// 2. CacheKeyIsolatesTenant: "use cache" / unstable_cache reading tenant data must include tenant key
// 3. HandlerAuthIndependentOfMiddleware: mutating Route Handlers cannot rely solely on middleware.ts
// 4. ControlFlowNotSwallowed: redirect()/notFound()/forbidden()/unauthorized() in try/catch must rethrow
module NextjsServerKernel {
  // ---- 1. Server Action auth dominates DB mutation ----

  datatype ActionEvent =
    | AuthCheck
    | DbWrite
    | PureRead

  datatype ActionState = ActionState(
    authChecked: bool,
    unauthWrites: int,
    authWrites: int
  )

  predicate ServerActionAuthDominatesMutation(s: ActionState)
  {
    s.unauthWrites == 0
  }

  function InitActionState(): ActionState
  {
    ActionState(false, 0, 0)
  }

  function StepAction(s: ActionState, ev: ActionEvent): ActionState
  {
    match ev {
      case AuthCheck => ActionState(true, s.unauthWrites, s.authWrites)
      case DbWrite =>
        if s.authChecked then
          ActionState(true, s.unauthWrites, s.authWrites + 1)
        else
          ActionState(false, s.unauthWrites + 1, s.authWrites)
      case PureRead => s
    }
  }

  function RunActionTrace(s: ActionState, events: seq<ActionEvent>): ActionState
    decreases |events|
  {
    if |events| == 0 then s
    else RunActionTrace(StepAction(s, events[0]), events[1..])
  }

  lemma AuthBeforeWritePreservesDominance(s: ActionState)
    requires ServerActionAuthDominatesMutation(s)
    ensures ServerActionAuthDominatesMutation(StepAction(StepAction(s, AuthCheck), DbWrite))
    ensures StepAction(StepAction(s, AuthCheck), DbWrite).authWrites == s.authWrites + 1
  {
  }

  lemma UnauthWriteViolatesDominance(s: ActionState)
    requires !s.authChecked && s.unauthWrites == 0
    ensures !ServerActionAuthDominatesMutation(StepAction(s, DbWrite))
    ensures StepAction(s, DbWrite).unauthWrites == 1
  {
  }

  lemma AuthCheckedTracePreservesDominance(s: ActionState, events: seq<ActionEvent>)
    requires ServerActionAuthDominatesMutation(s) && s.authChecked
    ensures ServerActionAuthDominatesMutation(RunActionTrace(s, events))
    ensures RunActionTrace(s, events).authChecked
    decreases |events|
  {
    if |events| > 0 {
      AuthCheckedTracePreservesDominance(StepAction(s, events[0]), events[1..]);
    }
  }

  // ---- 2. Cache key isolates tenant ----

  datatype CacheScope =
    | PublicData
    | TenantScoped(tenantId: int)

  datatype CacheKey = CacheKey(
    hasTenantDimension: bool,
    keyTenantId: int
  )

  predicate CacheKeyIsolatesTenant(scope: CacheScope, key: CacheKey)
  {
    match scope {
      case PublicData => true
      case TenantScoped(t) => key.hasTenantDimension && key.keyTenantId == t
    }
  }

  function ResolveCacheEntry(scope: CacheScope, key: CacheKey, cachedTenantId: int, requesterTenantId: int): int
  {
    match scope {
      case PublicData => 0
      case TenantScoped(_) => if key.hasTenantDimension then requesterTenantId else cachedTenantId
    }
  }

  predicate CanLeakAcrossTenants(scope: CacheScope, key: CacheKey, cachedTenantId: int, requesterTenantId: int)
  {
    match scope {
      case PublicData => false
      case TenantScoped(_) => ResolveCacheEntry(scope, key, cachedTenantId, requesterTenantId) != requesterTenantId
    }
  }

  lemma ScopedKeyPreventsTenantLeak(t1: int, t2: int)
    ensures CacheKeyIsolatesTenant(TenantScoped(t2), CacheKey(true, t2))
    ensures !CanLeakAcrossTenants(TenantScoped(t2), CacheKey(true, t2), t1, t2)
  {
  }

  lemma MissingTenantKeyLeaksCrossTenant(t1: int, t2: int)
    requires t1 != t2
    ensures !CacheKeyIsolatesTenant(TenantScoped(t2), CacheKey(false, t1))
    ensures CanLeakAcrossTenants(TenantScoped(t2), CacheKey(false, t1), t1, t2)
  {
  }

  lemma PublicCacheNeverLeaks(key: CacheKey, t1: int, t2: int)
    ensures CacheKeyIsolatesTenant(PublicData, key)
    ensures !CanLeakAcrossTenants(PublicData, key, t1, t2)
  {
  }

  // ---- 3. Route Handler auth independent of middleware ----

  datatype AuthSurface =
    | MiddlewareOnly
    | InHandlerAuth
    | NoAuth

  datatype RouteRequest = RouteRequest(
    viaMiddleware: bool,
    inHandlerVerified: bool
  )

  function EffectiveAuth(req: RouteRequest): AuthSurface
  {
    if req.inHandlerVerified then InHandlerAuth
    else if req.viaMiddleware then MiddlewareOnly
    else NoAuth
  }

  predicate HandlerAuthIndependentOfMiddleware(auth: AuthSurface, performsMutation: bool)
  {
    !performsMutation || auth == InHandlerAuth
  }

  lemma InHandlerAuthSatisfiesMutation(viaMiddleware: bool)
    ensures HandlerAuthIndependentOfMiddleware(EffectiveAuth(RouteRequest(viaMiddleware, true)), true)
  {
  }

  lemma MiddlewareOnlyInsufficientForMutation()
    ensures !HandlerAuthIndependentOfMiddleware(EffectiveAuth(RouteRequest(true, false)), true)
  {
  }

  lemma DirectBypassExposesMiddlewareOnlyHandler()
    ensures EffectiveAuth(RouteRequest(false, false)) == NoAuth
    ensures !HandlerAuthIndependentOfMiddleware(EffectiveAuth(RouteRequest(false, false)), true)
  {
  }

  lemma ReadOnlyRoutePermitted(auth: AuthSurface)
    ensures HandlerAuthIndependentOfMiddleware(auth, false)
  {
  }

  // ---- 4. Control-flow signals not swallowed in try/catch ----

  datatype ControlFlowSignal =
    | RedirectSignal
    | NotFoundSignal
    | ForbiddenSignal
    | UnauthorizedSignal

  datatype CatchDisposition =
    | OutsideTry
    | RethrowsSignal
    | SwallowsSignal

  predicate ControlFlowNotSwallowed(disp: CatchDisposition)
  {
    match disp {
      case OutsideTry => true
      case RethrowsSignal => true
      case SwallowsSignal => false
    }
  }

  function DeliverSignal(sig: ControlFlowSignal, disp: CatchDisposition): bool
  {
    match sig {
      case RedirectSignal => ControlFlowNotSwallowed(disp)
      case NotFoundSignal => ControlFlowNotSwallowed(disp)
      case ForbiddenSignal => ControlFlowNotSwallowed(disp)
      case UnauthorizedSignal => ControlFlowNotSwallowed(disp)
    }
  }

  lemma OutsideTryDeliversSignal(sig: ControlFlowSignal)
    ensures ControlFlowNotSwallowed(OutsideTry)
    ensures DeliverSignal(sig, OutsideTry)
  {
  }

  lemma RethrowDeliversSignal(sig: ControlFlowSignal)
    ensures ControlFlowNotSwallowed(RethrowsSignal)
    ensures DeliverSignal(sig, RethrowsSignal)
  {
  }

  lemma SwallowedCatchSuppressesSignal(sig: ControlFlowSignal)
    ensures !ControlFlowNotSwallowed(SwallowsSignal)
    ensures !DeliverSignal(sig, SwallowsSignal)
  {
  }
}
