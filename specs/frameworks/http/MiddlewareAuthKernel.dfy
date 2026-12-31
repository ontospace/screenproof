// HTTP server middleware, auth, response-termination, and guard-dominance kernel
// (quantifier-free for fast native and WASM verification):
// 1. SingleResponseInvariant: response-terminating writes cannot execute twice on one path
// 2. AuthDominatesMutation: mutating routes writing data must be dominated by auth
// 3. ErrorMiddlewareAfterRoutes: 4-arg error middleware must follow the routes it guards
// 4. GuardDominance: weak string prefix/substring/suffix checks do not block bypasses
module HttpMiddlewareAuthKernel {
  // ---- 1. Single-response termination invariant ----

  datatype ResponseState =
    | NoResponse
    | ResponseSent
    | Returned
    | DoubleResponse

  datatype HandlerStep =
    | NonTerminating
    | SendResponse
    | ReturnAfterSend

  predicate SingleResponseInvariant(s: ResponseState)
  {
    s != DoubleResponse
  }

  function ApplyResponseStep(s: ResponseState, step: HandlerStep): ResponseState
  {
    match s {
      case NoResponse =>
        match step {
          case NonTerminating => NoResponse
          case SendResponse => ResponseSent
          case ReturnAfterSend => Returned
        }
      case ResponseSent =>
        match step {
          case NonTerminating => ResponseSent
          case SendResponse => DoubleResponse
          case ReturnAfterSend => Returned
        }
      case Returned => Returned
      case DoubleResponse => DoubleResponse
    }
  }

  function CountResponseSends(steps: seq<HandlerStep>): int
    ensures CountResponseSends(steps) >= 0
    decreases |steps|
  {
    if |steps| == 0 then 0
    else
      var head := if steps[0].SendResponse? then 1 else 0;
      head + CountResponseSends(steps[1..])
  }

  function RunHandlerTrace(s: ResponseState, steps: seq<HandlerStep>): ResponseState
    decreases |steps|
  {
    if |steps| == 0 then s
    else RunHandlerTrace(ApplyResponseStep(s, steps[0]), steps[1..])
  }

  function EvalDoubleSend(hasEarlyReturn: bool): ResponseState
  {
    if hasEarlyReturn then
      ApplyResponseStep(ApplyResponseStep(NoResponse, SendResponse), ReturnAfterSend)
    else
      ApplyResponseStep(ApplyResponseStep(NoResponse, SendResponse), SendResponse)
  }

  lemma SingleSendPreservesInvariant(s: ResponseState)
    requires s == NoResponse
    ensures SingleResponseInvariant(ApplyResponseStep(s, SendResponse))
  {
  }

  lemma EarlyReturnPreventsDoubleSend()
    ensures SingleResponseInvariant(EvalDoubleSend(true))
    ensures SingleResponseInvariant(ApplyResponseStep(EvalDoubleSend(true), SendResponse))
  {
  }

  lemma MissingReturnCausesDoubleSend()
    ensures !SingleResponseInvariant(EvalDoubleSend(false))
  {
  }

  lemma AtMostOneSendPreservesInvariant(s: ResponseState, steps: seq<HandlerStep>)
    requires s == Returned || (s == NoResponse && CountResponseSends(steps) <= 1) || (s == ResponseSent && CountResponseSends(steps) == 0)
    ensures SingleResponseInvariant(RunHandlerTrace(s, steps))
    decreases |steps|
  {
    if |steps| > 0 {
      AtMostOneSendPreservesInvariant(ApplyResponseStep(s, steps[0]), steps[1..]);
    }
  }

  // ---- 2. Authentication dominates mutating data writes ----

  datatype HttpMethod = GET | HEAD | OPTIONS | POST | PUT | PATCH | DELETE

  predicate IsMutatingMethod(m: HttpMethod)
  {
    match m {
      case GET => false
      case HEAD => false
      case OPTIONS => false
      case POST => true
      case PUT => true
      case PATCH => true
      case DELETE => true
    }
  }

  datatype AuthState = Unauthenticated | Authenticated

  predicate AuthDominatesMutation(m: HttpMethod, writesData: bool, auth: AuthState)
  {
    !(IsMutatingMethod(m) && writesData) || auth == Authenticated
  }

  datatype RouteStep =
    | ApplyAuthMiddleware
    | InHandlerAuthCheck
    | PerformDataWrite

  datatype RouteExecState = RouteExecState(
    verb: HttpMethod,
    auth: AuthState,
    writes: int,
    unauthorizedWrites: int
  )

  predicate ValidRouteExec(s: RouteExecState)
  {
    s.writes >= 0 && s.unauthorizedWrites == 0
  }

  function InitRouteExec(m: HttpMethod): RouteExecState
  {
    RouteExecState(m, Unauthenticated, 0, 0)
  }

  function StepRouteExec(s: RouteExecState, step: RouteStep): RouteExecState
  {
    match step {
      case ApplyAuthMiddleware => RouteExecState(s.verb, Authenticated, s.writes, s.unauthorizedWrites)
      case InHandlerAuthCheck => RouteExecState(s.verb, Authenticated, s.writes, s.unauthorizedWrites)
      case PerformDataWrite =>
        if AuthDominatesMutation(s.verb, true, s.auth) then
          RouteExecState(s.verb, s.auth, s.writes + 1, s.unauthorizedWrites)
        else
          RouteExecState(s.verb, s.auth, s.writes + 1, s.unauthorizedWrites + 1)
    }
  }

  function RunRouteExec(s: RouteExecState, steps: seq<RouteStep>): RouteExecState
    decreases |steps|
  {
    if |steps| == 0 then s
    else RunRouteExec(StepRouteExec(s, steps[0]), steps[1..])
  }

  lemma ReadOnlyRouteAlwaysAllowed(auth: AuthState)
    ensures AuthDominatesMutation(GET, false, auth)
    ensures AuthDominatesMutation(HEAD, false, auth)
    ensures AuthDominatesMutation(OPTIONS, false, auth)
  {
  }

  lemma AuthMiddlewareProtectsMutation(m: HttpMethod)
    ensures AuthDominatesMutation(m, true, StepRouteExec(InitRouteExec(m), ApplyAuthMiddleware).auth)
    ensures ValidRouteExec(StepRouteExec(StepRouteExec(InitRouteExec(m), ApplyAuthMiddleware), PerformDataWrite))
  {
  }

  lemma InHandlerAuthProtectsMutation(m: HttpMethod)
    ensures AuthDominatesMutation(m, true, StepRouteExec(InitRouteExec(m), InHandlerAuthCheck).auth)
    ensures ValidRouteExec(StepRouteExec(StepRouteExec(InitRouteExec(m), InHandlerAuthCheck), PerformDataWrite))
  {
  }

  lemma UnauthenticatedMutationViolatesInvariant(m: HttpMethod)
    requires IsMutatingMethod(m)
    ensures !AuthDominatesMutation(m, true, Unauthenticated)
    ensures !ValidRouteExec(StepRouteExec(InitRouteExec(m), PerformDataWrite))
  {
  }

  lemma AuthenticatedTracePreservesValid(s: RouteExecState, steps: seq<RouteStep>)
    requires ValidRouteExec(s) && s.auth == Authenticated
    ensures ValidRouteExec(RunRouteExec(s, steps))
    ensures RunRouteExec(s, steps).auth == Authenticated
    decreases |steps|
  {
    if |steps| > 0 {
      AuthenticatedTracePreservesValid(StepRouteExec(s, steps[0]), steps[1..]);
    }
  }

  // ---- 3. Error middleware registered after routes ----

  datatype MiddlewareKind = RouteHandler | RegularMiddleware | ErrorMiddleware

  datatype PipelineState = PipelineState(
    routesTotal: int,
    pendingUncovered: int
  )

  predicate ErrorMiddlewareAfterRoutes(p: PipelineState)
  {
    p.pendingUncovered == 0
  }

  predicate ErrorHandlerCoversAllRoutes(errorOrder: int, lastRouteOrder: int)
  {
    errorOrder > lastRouteOrder
  }

  function InitPipeline(): PipelineState
  {
    PipelineState(0, 0)
  }

  function RegisterMiddleware(p: PipelineState, k: MiddlewareKind): PipelineState
  {
    match k {
      case RouteHandler => PipelineState(p.routesTotal + 1, p.pendingUncovered + 1)
      case RegularMiddleware => p
      case ErrorMiddleware => PipelineState(p.routesTotal, 0)
    }
  }

  lemma ErrorAfterRouteCovers(lastRouteOrder: int)
    ensures ErrorHandlerCoversAllRoutes(lastRouteOrder + 1, lastRouteOrder)
  {
  }

  lemma ErrorBeforeRouteLeavesUncovered(lastRouteOrder: int)
    ensures !ErrorHandlerCoversAllRoutes(lastRouteOrder - 1, lastRouteOrder)
  {
  }

  lemma ErrorMiddlewareClearsPending(p: PipelineState)
    ensures ErrorMiddlewareAfterRoutes(RegisterMiddleware(p, ErrorMiddleware))
  {
  }

  lemma RouteAfterErrorReopensPending(p: PipelineState)
    requires p.pendingUncovered >= 0
    ensures !ErrorMiddlewareAfterRoutes(RegisterMiddleware(p, RouteHandler))
  {
  }

  // ---- 4. URL / path guard dominance ----

  datatype GuardStrength = WeakStringGuard | StrictOriginOrPathGuard

  predicate GuardBlocksBypass(g: GuardStrength)
  {
    match g {
      case WeakStringGuard => false
      case StrictOriginOrPathGuard => true
    }
  }

  lemma StrictGuardBlocksBypass()
    ensures GuardBlocksBypass(StrictOriginOrPathGuard)
  {
  }

  lemma WeakGuardAllowsBypass()
    ensures !GuardBlocksBypass(WeakStringGuard)
  {
  }
}
