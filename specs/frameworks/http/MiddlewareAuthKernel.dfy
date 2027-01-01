// HTTP server middleware, auth, response state machine, and canonical URL/path guard kernel:
// 1. SingleResponseSafe: HTTP response state machine over SetHeader/WriteChunk/SendAndEnd/ReturnNow/ThrowError
// 2. RunPipeline: ordered middleware chain execution proving error-middleware ordering and auth dominance
// 3. CanonicalOriginAllowed & CanonicalPathContained: parsed URL and canonical segment prefix vs naive string checks
module HttpMiddlewareAuthKernel {
  datatype Option<T> = None | Some(value: T)

  // ---- 1. HTTP response state machine ----

  datatype RespOp =
    | SetHeader
    | WriteChunk
    | SendAndEnd
    | ReturnNow
    | ThrowError

  datatype RespState = RespState(
    headersSent: bool,
    bodyChunks: int,
    ended: bool,
    returned: bool,
    doubleHeaderFault: bool,
    writeAfterEndFault: bool
  )

  predicate SingleResponseSafe(s: RespState)
  {
    !s.doubleHeaderFault && !s.writeAfterEndFault && s.bodyChunks >= 0
  }

  function InitResp(): RespState
  {
    RespState(false, 0, false, false, false, false)
  }

  function StepResp(s: RespState, op: RespOp): RespState
  {
    if s.returned then
      s
    else
      match op {
        case SetHeader =>
          if s.ended then
            RespState(s.headersSent, s.bodyChunks, s.ended, false, s.doubleHeaderFault, true)
          else if s.headersSent then
            RespState(s.headersSent, s.bodyChunks, s.ended, false, true, s.writeAfterEndFault)
          else
            RespState(true, s.bodyChunks, s.ended, false, s.doubleHeaderFault, s.writeAfterEndFault)
        case WriteChunk =>
          if s.ended then
            RespState(s.headersSent, s.bodyChunks, s.ended, false, s.doubleHeaderFault, true)
          else
            RespState(true, s.bodyChunks + 1, s.ended, false, s.doubleHeaderFault, s.writeAfterEndFault)
        case SendAndEnd =>
          if s.ended then
            RespState(s.headersSent, s.bodyChunks, true, false, s.doubleHeaderFault, true)
          else if s.headersSent then
            RespState(true, s.bodyChunks, true, false, true, s.writeAfterEndFault)
          else
            RespState(true, s.bodyChunks + 1, true, false, s.doubleHeaderFault, s.writeAfterEndFault)
        case ReturnNow =>
          RespState(s.headersSent, s.bodyChunks, s.ended, true, s.doubleHeaderFault, s.writeAfterEndFault)
        case ThrowError =>
          if s.ended then
            RespState(s.headersSent, s.bodyChunks, true, true, s.doubleHeaderFault, true)
          else if s.headersSent then
            RespState(s.headersSent, s.bodyChunks, true, true, true, s.writeAfterEndFault)
          else
            RespState(true, s.bodyChunks + 1, true, true, s.doubleHeaderFault, s.writeAfterEndFault)
      }
  }

  function RunRespTrace(s: RespState, ops: seq<RespOp>): RespState
    decreases |ops|
  {
    if |ops| == 0 then s
    else RunRespTrace(StepResp(s, ops[0]), ops[1..])
  }

  lemma ReturnNowAbsorbsTail(s: RespState, tail: seq<RespOp>)
    requires s.returned
    ensures RunRespTrace(s, tail) == s
    decreases |tail|
  {
    if |tail| > 0 {
      ReturnNowAbsorbsTail(s, tail[1..]);
    }
  }

  lemma SendAndReturnSafeForAnyTail(tail: seq<RespOp>)
    ensures SingleResponseSafe(RunRespTrace(InitResp(), [SendAndEnd, ReturnNow] + tail))
  {
    var s1 := StepResp(InitResp(), SendAndEnd);
    var s2 := StepResp(s1, ReturnNow);
    assert s2.returned && SingleResponseSafe(s2);
    assert ([SendAndEnd, ReturnNow] + tail)[0] == SendAndEnd;
    assert ([SendAndEnd, ReturnNow] + tail)[1] == ReturnNow;
    assert ([SendAndEnd, ReturnNow] + tail)[2..] == tail;
    ReturnNowAbsorbsTail(s2, tail);
  }

  lemma HeaderWriteReturnSafeForAnyTail(tail: seq<RespOp>)
    ensures SingleResponseSafe(RunRespTrace(InitResp(), [SetHeader, WriteChunk, ReturnNow] + tail))
  {
    var s0 := InitResp();
    var s1 := StepResp(s0, SetHeader);
    var s2 := StepResp(s1, WriteChunk);
    var s3 := StepResp(s2, ReturnNow);
    assert s3.returned && SingleResponseSafe(s3);
    var ops0 := [SetHeader, WriteChunk, ReturnNow] + tail;
    var ops1 := [WriteChunk, ReturnNow] + tail;
    var ops2 := [ReturnNow] + tail;
    assert ops0[0] == SetHeader && ops0[1..] == ops1;
    assert ops1[0] == WriteChunk && ops1[1..] == ops2;
    assert ops2[0] == ReturnNow && ops2[1..] == tail;
    assert RunRespTrace(s0, ops0) == RunRespTrace(s1, ops1);
    assert RunRespTrace(s1, ops1) == RunRespTrace(s2, ops2);
    assert RunRespTrace(s2, ops2) == RunRespTrace(s3, tail);
    ReturnNowAbsorbsTail(s3, tail);
  }

  lemma DoubleSendFaults(s: RespState)
    requires SingleResponseSafe(s) && !s.returned && !s.ended && !s.headersSent
    ensures !SingleResponseSafe(RunRespTrace(s, [SendAndEnd, SendAndEnd]))
    ensures RunRespTrace(s, [SendAndEnd, SendAndEnd]).writeAfterEndFault
  {
  }

  lemma WriteAfterEndFaults(s: RespState)
    requires SingleResponseSafe(s) && !s.returned && !s.ended
    ensures !SingleResponseSafe(RunRespTrace(s, [SendAndEnd, WriteChunk]))
    ensures RunRespTrace(s, [SendAndEnd, WriteChunk]).writeAfterEndFault
  {
  }

  lemma PostHeadersErrorFaults(s: RespState)
    requires SingleResponseSafe(s) && !s.returned && !s.ended && !s.headersSent
    ensures !SingleResponseSafe(RunRespTrace(s, [SetHeader, ThrowError]))
    ensures RunRespTrace(s, [SetHeader, ThrowError]).doubleHeaderFault
  {
  }

  lemma WriteChunkThenErrorFaults(s: RespState)
    requires SingleResponseSafe(s) && !s.returned && !s.ended && !s.headersSent
    ensures !SingleResponseSafe(RunRespTrace(s, [WriteChunk, ThrowError]))
    ensures RunRespTrace(s, [WriteChunk, ThrowError]).doubleHeaderFault
  {
  }

  lemma PreHeadersErrorSafe()
    ensures SingleResponseSafe(RunRespTrace(InitResp(), [ThrowError]))
  {
  }

  // ---- 2. Ordered middleware chain execution ----

  datatype MwNode =
    | AuthMw(prefix: seq<nat>)
    | RouteMw(prefix: seq<nat>, mutates: bool, hasLocalAuth: bool, throwsErr: bool)
    | ErrorMw(arity4: bool)
    | RegularMw

  predicate PrefixMatches(prefix: seq<nat>, path: seq<nat>)
  {
    |prefix| <= |path| && path[..|prefix|] == prefix
  }

  datatype ReqCtx = ReqCtx(
    path: seq<nat>,
    authenticated: bool,
    pendingError: bool,
    errorCaught: bool,
    uncaughtErrors: nat,
    unauthMutations: nat,
    mutationsRun: nat
  )

  function InitCtx(path: seq<nat>): ReqCtx
  {
    ReqCtx(path, false, false, false, 0, 0, 0)
  }

  function StepMw(ctx: ReqCtx, node: MwNode): ReqCtx
  {
    match node {
      case RegularMw => ctx
      case AuthMw(prefix) =>
        if !ctx.pendingError && PrefixMatches(prefix, ctx.path) then
          ReqCtx(ctx.path, true, ctx.pendingError, ctx.errorCaught, ctx.uncaughtErrors, ctx.unauthMutations, ctx.mutationsRun)
        else
          ctx
      case ErrorMw(arity4) =>
        if arity4 && ctx.pendingError then
          ReqCtx(ctx.path, ctx.authenticated, false, true, ctx.uncaughtErrors, ctx.unauthMutations, ctx.mutationsRun)
        else
          ctx
      case RouteMw(prefix, mutates, hasLocalAuth, throwsErr) =>
        if ctx.pendingError || !PrefixMatches(prefix, ctx.path) then
          ctx
        else
          var nextUnauth := if mutates && !ctx.authenticated && !hasLocalAuth then ctx.unauthMutations + 1 else ctx.unauthMutations;
          var nextMut := if mutates then ctx.mutationsRun + 1 else ctx.mutationsRun;
          ReqCtx(ctx.path, ctx.authenticated, throwsErr, ctx.errorCaught, ctx.uncaughtErrors, nextUnauth, nextMut)
    }
  }

  function RunPipeline(ctx: ReqCtx, chain: seq<MwNode>): ReqCtx
    decreases |chain|
  {
    if |chain| == 0 then
      if ctx.pendingError then
        ReqCtx(ctx.path, ctx.authenticated, false, ctx.errorCaught, ctx.uncaughtErrors + 1, ctx.unauthMutations, ctx.mutationsRun)
      else
        ctx
    else
      RunPipeline(StepMw(ctx, chain[0]), chain[1..])
  }

  function RunChainSteps(ctx: ReqCtx, chain: seq<MwNode>): ReqCtx
    ensures RunChainSteps(ctx, chain).path == ctx.path
    decreases |chain|
  {
    if |chain| == 0 then ctx
    else RunChainSteps(StepMw(ctx, chain[0]), chain[1..])
  }

  lemma RunChainStepsAppend(ctx: ReqCtx, xs: seq<MwNode>, ys: seq<MwNode>)
    ensures RunChainSteps(ctx, xs + ys) == RunChainSteps(RunChainSteps(ctx, xs), ys)
    decreases |xs|
  {
    if |xs| == 0 {
      assert xs + ys == ys;
    } else {
      assert (xs + ys)[0] == xs[0];
      assert (xs + ys)[1..] == xs[1..] + ys;
      RunChainStepsAppend(StepMw(ctx, xs[0]), xs[1..], ys);
    }
  }

  lemma RunPipelineMatchesSteps(ctx: ReqCtx, chain: seq<MwNode>)
    ensures var end := RunChainSteps(ctx, chain);
      RunPipeline(ctx, chain) == (if end.pendingError then ReqCtx(end.path, end.authenticated, false, end.errorCaught, end.uncaughtErrors + 1, end.unauthMutations, end.mutationsRun) else end)
    decreases |chain|
  {
    if |chain| > 0 {
      RunPipelineMatchesSteps(StepMw(ctx, chain[0]), chain[1..]);
    }
  }

  predicate HasErrorMw4(chain: seq<MwNode>)
  {
    exists i :: 0 <= i < |chain| && chain[i] == ErrorMw(true)
  }

  predicate NoErrorMw4(chain: seq<MwNode>)
  {
    forall i :: 0 <= i < |chain| ==> chain[i] != ErrorMw(true)
  }

  predicate NoThrowingMatch(chain: seq<MwNode>, path: seq<nat>)
  {
    forall i :: 0 <= i < |chain| ==>
      !(chain[i].RouteMw? && chain[i].throwsErr && PrefixMatches(chain[i].prefix, path))
  }

  predicate NoAuthMatch(chain: seq<MwNode>, path: seq<nat>)
  {
    forall i :: 0 <= i < |chain| ==>
      !(chain[i].AuthMw? && PrefixMatches(chain[i].prefix, path))
  }

  predicate ErrorHandlerCoversAllRoutes(errorOrder: int, lastRouteOrder: int)
  {
    errorOrder > lastRouteOrder
  }

  lemma ErrorPendingSkipsNonErrorMw(ctx: ReqCtx, chain: seq<MwNode>)
    requires ctx.pendingError
    requires NoErrorMw4(chain)
    ensures RunChainSteps(ctx, chain) == ctx
    decreases |chain|
  {
    if |chain| > 0 {
      assert chain[0] != ErrorMw(true);
      assert StepMw(ctx, chain[0]) == ctx;
      ErrorPendingSkipsNonErrorMw(ctx, chain[1..]);
    }
  }

  lemma ErrorMw4AfterRouteCatches(ctx: ReqCtx, pre: seq<MwNode>, mid: seq<MwNode>, post: seq<MwNode>, rPrefix: seq<nat>, mutates: bool, hasLocalAuth: bool)
    requires !ctx.pendingError
    requires PrefixMatches(rPrefix, ctx.path)
    requires NoThrowingMatch(pre, ctx.path)
    requires NoErrorMw4(mid)
    requires NoThrowingMatch(post, ctx.path)
    ensures var route := RouteMw(rPrefix, mutates, hasLocalAuth, true);
      var chain := pre + [route] + mid + [ErrorMw(true)] + post;
      RunPipeline(ctx, chain).errorCaught &&
      RunPipeline(ctx, chain).uncaughtErrors == ctx.uncaughtErrors
  {
    var route := RouteMw(rPrefix, mutates, hasLocalAuth, true);
    var chain := pre + [route] + mid + [ErrorMw(true)] + post;
    NoThrowingMaintainsClean(ctx, pre);
    var sPre := RunChainSteps(ctx, pre);
    assert !sPre.pendingError && sPre.path == ctx.path;
    var sRoute := StepMw(sPre, route);
    assert sRoute.pendingError;
    ErrorPendingSkipsNonErrorMw(sRoute, mid);
    var sMid := RunChainSteps(sRoute, mid);
    assert sMid.pendingError && sMid.path == ctx.path;
    var sErr := StepMw(sMid, ErrorMw(true));
    assert !sErr.pendingError && sErr.errorCaught && sErr.uncaughtErrors == ctx.uncaughtErrors && sErr.path == ctx.path;
    NoThrowingMaintainsClean(sErr, post);
    assert chain == pre + ([route] + (mid + ([ErrorMw(true)] + post)));
    RunChainStepsAppend(ctx, pre, [route] + (mid + ([ErrorMw(true)] + post)));
    RunChainStepsAppend(sPre, [route], mid + ([ErrorMw(true)] + post));
    assert RunChainSteps(sPre, [route]) == sRoute;
    RunChainStepsAppend(sRoute, mid, [ErrorMw(true)] + post);
    RunChainStepsAppend(sMid, [ErrorMw(true)], post);
    assert RunChainSteps(sMid, [ErrorMw(true)]) == sErr;
    RunPipelineMatchesSteps(ctx, chain);
  }

  lemma ErrorMwBeforeRouteMissesError(ctx: ReqCtx, pre: seq<MwNode>, mid: seq<MwNode>, post: seq<MwNode>, rPrefix: seq<nat>, mutates: bool, hasLocalAuth: bool)
    requires !ctx.pendingError
    requires PrefixMatches(rPrefix, ctx.path)
    requires NoThrowingMatch(pre, ctx.path)
    requires NoThrowingMatch(mid, ctx.path)
    requires NoErrorMw4(post)
    ensures var route := RouteMw(rPrefix, mutates, hasLocalAuth, true);
      var chain := pre + [ErrorMw(true)] + mid + [route] + post;
      RunPipeline(ctx, chain).uncaughtErrors == ctx.uncaughtErrors + 1 &&
      RunPipeline(ctx, chain).errorCaught == ctx.errorCaught
  {
    var route := RouteMw(rPrefix, mutates, hasLocalAuth, true);
    var chain := pre + [ErrorMw(true)] + mid + [route] + post;
    NoThrowingMaintainsClean(ctx, pre);
    var sPre := RunChainSteps(ctx, pre);
    var sErr := StepMw(sPre, ErrorMw(true));
    assert sErr == sPre && sErr.path == ctx.path;
    NoThrowingMaintainsClean(sErr, mid);
    var sMid := RunChainSteps(sErr, mid);
    assert !sMid.pendingError && sMid.path == ctx.path;
    var sRoute := StepMw(sMid, route);
    assert sRoute.pendingError;
    ErrorPendingSkipsNonErrorMw(sRoute, post);
    assert chain == pre + ([ErrorMw(true)] + (mid + ([route] + post)));
    RunChainStepsAppend(ctx, pre, [ErrorMw(true)] + (mid + ([route] + post)));
    RunChainStepsAppend(sPre, [ErrorMw(true)], mid + ([route] + post));
    assert RunChainSteps(sPre, [ErrorMw(true)]) == sErr;
    RunChainStepsAppend(sErr, mid, [route] + post);
    RunChainStepsAppend(sMid, [route], post);
    assert RunChainSteps(sMid, [route]) == sRoute;
    RunPipelineMatchesSteps(ctx, chain);
  }

  lemma NoThrowingMaintainsClean(ctx: ReqCtx, chain: seq<MwNode>)
    requires !ctx.pendingError
    requires NoThrowingMatch(chain, ctx.path)
    ensures !RunChainSteps(ctx, chain).pendingError
    ensures RunChainSteps(ctx, chain).errorCaught == ctx.errorCaught
    ensures RunChainSteps(ctx, chain).uncaughtErrors == ctx.uncaughtErrors
    decreases |chain|
  {
    if |chain| > 0 {
      NoThrowingMaintainsClean(StepMw(ctx, chain[0]), chain[1..]);
    }
  }

  lemma AuthStickyOverChain(ctx: ReqCtx, chain: seq<MwNode>)
    requires ctx.authenticated
    ensures RunChainSteps(ctx, chain).authenticated
    ensures RunChainSteps(ctx, chain).unauthMutations == ctx.unauthMutations
    decreases |chain|
  {
    if |chain| > 0 {
      AuthStickyOverChain(StepMw(ctx, chain[0]), chain[1..]);
    }
  }

  lemma MatchingAuthMwProtectsChain(ctx: ReqCtx, pre: seq<MwNode>, aPrefix: seq<nat>, post: seq<MwNode>)
    requires !ctx.pendingError
    requires PrefixMatches(aPrefix, ctx.path)
    requires NoThrowingMatch(pre, ctx.path)
    ensures var sPre := RunChainSteps(ctx, pre);
      RunPipeline(ctx, pre + [AuthMw(aPrefix)] + post).unauthMutations == sPre.unauthMutations
  {
    var chain := pre + [AuthMw(aPrefix)] + post;
    NoThrowingMaintainsClean(ctx, pre);
    var sPre := RunChainSteps(ctx, pre);
    var sAuth := StepMw(sPre, AuthMw(aPrefix));
    assert sAuth.authenticated;
    AuthStickyOverChain(sAuth, post);
    assert chain == pre + ([AuthMw(aPrefix)] + post);
    RunChainStepsAppend(ctx, pre, [AuthMw(aPrefix)] + post);
    RunChainStepsAppend(sPre, [AuthMw(aPrefix)], post);
    assert RunChainSteps(sPre, [AuthMw(aPrefix)]) == sAuth;
    RunPipelineMatchesSteps(ctx, chain);
  }

  lemma LocalAuthProtectsMutation(ctx: ReqCtx, rPrefix: seq<nat>, throwsErr: bool, post: seq<MwNode>)
    ensures RunChainSteps(ctx, [RouteMw(rPrefix, true, true, throwsErr)]).unauthMutations == ctx.unauthMutations
    ensures StepMw(ctx, RouteMw(rPrefix, true, true, throwsErr)).unauthMutations == ctx.unauthMutations
  {
  }

  lemma NoAuthMatchPreservesUnauth(ctx: ReqCtx, chain: seq<MwNode>)
    requires !ctx.authenticated
    requires NoAuthMatch(chain, ctx.path)
    ensures !RunChainSteps(ctx, chain).authenticated
    decreases |chain|
  {
    if |chain| > 0 {
      NoAuthMatchPreservesUnauth(StepMw(ctx, chain[0]), chain[1..]);
    }
  }

  lemma UnauthMonotone(ctx: ReqCtx, chain: seq<MwNode>)
    ensures RunChainSteps(ctx, chain).unauthMutations >= ctx.unauthMutations
    decreases |chain|
  {
    if |chain| > 0 {
      UnauthMonotone(StepMw(ctx, chain[0]), chain[1..]);
    }
  }

  lemma UnprotectedMutationFaults(ctx: ReqCtx, pre: seq<MwNode>, rPrefix: seq<nat>, throwsErr: bool, post: seq<MwNode>)
    requires !ctx.authenticated && !ctx.pendingError
    requires NoAuthMatch(pre, ctx.path)
    requires NoThrowingMatch(pre, ctx.path)
    requires PrefixMatches(rPrefix, ctx.path)
    ensures var route := RouteMw(rPrefix, true, false, throwsErr);
      RunPipeline(ctx, pre + [route] + post).unauthMutations >= ctx.unauthMutations + 1
  {
    var route := RouteMw(rPrefix, true, false, throwsErr);
    var chain := pre + [route] + post;
    NoAuthMatchPreservesUnauth(ctx, pre);
    NoThrowingMaintainsClean(ctx, pre);
    UnauthMonotone(ctx, pre);
    var sPre := RunChainSteps(ctx, pre);
    assert !sPre.authenticated && !sPre.pendingError && sPre.unauthMutations >= ctx.unauthMutations;
    var sRoute := StepMw(sPre, route);
    assert sRoute.unauthMutations == sPre.unauthMutations + 1;
    UnauthMonotone(sRoute, post);
    assert chain == pre + ([route] + post);
    RunChainStepsAppend(ctx, pre, [route] + post);
    RunChainStepsAppend(sPre, [route], post);
    assert RunChainSteps(sPre, [route]) == sRoute;
    RunPipelineMatchesSteps(ctx, chain);
  }

  lemma ErrorMwArity3DoesNotCatch(ctx: ReqCtx, post: seq<MwNode>)
    requires ctx.pendingError
    requires NoErrorMw4(post)
    ensures RunPipeline(ctx, [ErrorMw(false)] + post).uncaughtErrors == ctx.uncaughtErrors + 1
  {
    ErrorPendingSkipsNonErrorMw(ctx, post);
    RunPipelineMatchesSteps(ctx, [ErrorMw(false)] + post);
  }

  // ---- 3. Parsed URL & canonical path guard model ----

  datatype Scheme = HTTP | HTTPS | OtherScheme

  datatype ParsedUrl = ParsedUrl(
    scheme: Scheme,
    userinfo: Option<nat>,
    host: nat,
    pathSegs: seq<int>
  )

  const HOST_SPOOF_BASE: nat := 1000
  const SEG_SPOOF_BASE: int := 1000
  const DOTDOT: int := -1

  function SubdomainSpoofHost(trusted: nat, evilSuffix: nat): nat
  {
    trusted * HOST_SPOOF_BASE + evilSuffix
  }

  function SiblingSpoofSeg(seg: int, suffix: int): int
  {
    seg * SEG_SPOOF_BASE + suffix
  }

  // Models naive `url.startsWith("https://trusted")` matching userinfo or subdomain-suffix spoofs.
  predicate NaivePrefixAllows(u: ParsedUrl, trustedHost: nat)
  {
    u.scheme == HTTPS &&
    (u.host == trustedHost ||
     u.userinfo == Some(trustedHost) ||
     (u.host >= HOST_SPOOF_BASE && u.host / HOST_SPOOF_BASE == trustedHost))
  }

  // Canonical origin allowlist check on a parsed URL.
  predicate CanonicalOriginAllowed(u: ParsedUrl, allowlist: set<nat>)
  {
    u.scheme == HTTPS && u.userinfo.None? && u.host in allowlist
  }

  lemma CanonicalOriginEnforcesAllowlist(u: ParsedUrl, allowlist: set<nat>)
    requires CanonicalOriginAllowed(u, allowlist)
    ensures u.scheme == HTTPS && u.userinfo.None? && u.host in allowlist
  {
  }

  lemma UserinfoSpoofBypassesNaiveButBlockedByCanonical(trusted: nat, evil: nat, segs: seq<int>)
    requires trusted != evil
    ensures var u := ParsedUrl(HTTPS, Some(trusted), evil, segs);
      NaivePrefixAllows(u, trusted) && !CanonicalOriginAllowed(u, {trusted})
  {
  }

  lemma SubdomainSpoofBypassesNaiveButBlockedByCanonical(trusted: nat, evilSuffix: nat, segs: seq<int>)
    requires 0 < trusted < HOST_SPOOF_BASE
    requires 0 < evilSuffix < HOST_SPOOF_BASE
    ensures var spoofHost := SubdomainSpoofHost(trusted, evilSuffix);
      var u := ParsedUrl(HTTPS, None, spoofHost, segs);
      spoofHost != trusted &&
      NaivePrefixAllows(u, trusted) &&
      !CanonicalOriginAllowed(u, {trusted})
  {
  }

  lemma CanonicalOriginAcceptsExactTrusted(trusted: nat, segs: seq<int>)
    ensures CanonicalOriginAllowed(ParsedUrl(HTTPS, None, trusted, segs), {trusted})
  {
  }

  predicate IsSegmentPrefix(base: seq<int>, target: seq<int>)
  {
    |base| <= |target| && target[..|base|] == base
  }

  predicate HasNoDotDot(segs: seq<int>)
  {
    forall i :: 0 <= i < |segs| ==> segs[i] != DOTDOT
  }

  predicate CanonicalPathContained(base: seq<int>, target: seq<int>)
  {
    HasNoDotDot(base) && HasNoDotDot(target) && IsSegmentPrefix(base, target)
  }

  // Models naive `target.startsWith(baseDir)` without trailing `/` or `..` normalization.
  predicate NaivePathPrefixAllows(base: seq<int>, target: seq<int>)
  {
    |base| > 0 &&
    |target| >= |base| &&
    target[..|base| - 1] == base[..|base| - 1] &&
    (target[|base| - 1] == base[|base| - 1] ||
     (target[|base| - 1] >= SEG_SPOOF_BASE && target[|base| - 1] / SEG_SPOOF_BASE == base[|base| - 1]))
  }

  function ResolvePathAcc(acc: seq<int>, rem: seq<int>): seq<int>
    decreases |rem|
  {
    if |rem| == 0 then acc
    else if rem[0] == DOTDOT then
      var popped := if |acc| > 0 then acc[..|acc| - 1] else [];
      ResolvePathAcc(popped, rem[1..])
    else
      ResolvePathAcc(acc + [rem[0]], rem[1..])
  }

  function ResolvePath(segs: seq<int>): seq<int>
  {
    ResolvePathAcc([], segs)
  }

  lemma ResolvePathAccNoDotDot(acc: seq<int>, rem: seq<int>)
    requires HasNoDotDot(rem)
    ensures ResolvePathAcc(acc, rem) == acc + rem
    decreases |rem|
  {
    if |rem| == 0 {
      assert acc + [] == acc;
    } else {
      assert rem[0] != DOTDOT;
      ResolvePathAccNoDotDot(acc + [rem[0]], rem[1..]);
      assert (acc + [rem[0]]) + rem[1..] == acc + rem;
    }
  }

  lemma ResolvePathFixedPoint(segs: seq<int>)
    requires HasNoDotDot(segs)
    ensures ResolvePath(segs) == segs
  {
    ResolvePathAccNoDotDot([], segs);
    assert [] + segs == segs;
  }

  lemma CanonicalPathEnforcesContainment(base: seq<int>, target: seq<int>)
    requires CanonicalPathContained(base, target)
    ensures HasNoDotDot(target)
    ensures IsSegmentPrefix(base, target)
    ensures ResolvePath(target) == target
    ensures IsSegmentPrefix(base, ResolvePath(target))
  {
    ResolvePathFixedPoint(target);
  }

  lemma DotDotTraversalBypassesNaiveButBlockedByCanonical(baseDir: int, leaf: int)
    requires baseDir > 0 && leaf >= 0
    ensures var base := [baseDir];
      var target := [baseDir, DOTDOT, leaf];
      NaivePathPrefixAllows(base, target) &&
      IsSegmentPrefix(base, target) &&
      !CanonicalPathContained(base, target) &&
      ResolvePath(target) == [leaf]
  {
    var target := [baseDir, DOTDOT, leaf];
    assert target[0] == baseDir;
    assert target[1] == DOTDOT;
    assert target[2] == leaf;
    assert ResolvePathAcc([], target) == ResolvePathAcc([baseDir], [DOTDOT, leaf]);
    assert ResolvePathAcc([baseDir], [DOTDOT, leaf]) == ResolvePathAcc([], [leaf]);
    assert ResolvePathAcc([], [leaf]) == [leaf];
  }

  lemma SiblingPrefixBypassesNaiveButBlockedByCanonical(rootSeg: int, dirSeg: int, suffix: int, leaf: int)
    requires 0 < dirSeg < SEG_SPOOF_BASE
    requires 0 < suffix < SEG_SPOOF_BASE
    ensures var base := [rootSeg, dirSeg];
      var target := [rootSeg, SiblingSpoofSeg(dirSeg, suffix), leaf];
      NaivePathPrefixAllows(base, target) &&
      !CanonicalPathContained(base, target)
  {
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
}
