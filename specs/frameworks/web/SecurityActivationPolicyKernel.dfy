module WebSecurityActivationPolicyKernel {
  datatype ActivationEvent = Grant(stamp: real) | Spend(stamp: real) | Use(stamp: real, requiresGesture: bool, consumes: bool, otherConditions: bool)
  datatype ActivationState = Dormant | Active(since: real) | Spent

  predicate LiveAt(state: ActivationState, duration: real, now: real) {
    state.Active? && state.since <= now < state.since + duration
  }

  function ActivationAfter(state: ActivationState, event: ActivationEvent, duration: real): ActivationState {
    match event
    case Grant(stamp) => Active(stamp)
    case Spend(_) => Spent
    case Use(stamp, _, consumes, otherConditions) =>
      if consumes && otherConditions && LiveAt(state, duration, stamp)
      then Spent
      else state
  }

  function {:fuel 32} ActivationTrace(events: seq<ActivationEvent>, duration: real): ActivationState {
    if |events| == 0 then Dormant
    else ActivationAfter(ActivationTrace(events[..|events|-1], duration), events[|events|-1], duration)
  }

  predicate ActivationConforms(events: seq<ActivationEvent>, duration: real, now: real, elapsed: real, requiresGesture: bool) {
    var state := ActivationTrace(events, duration);
    0.0 < duration && (!requiresGesture ||
      (LiveAt(state, duration, now) && state.since + elapsed == now))
  }

  lemma AConsumedActivationIsUnavailable(stamp: real, duration: real, now: real)
    requires 0.0 < duration
    requires stamp <= now < stamp + duration
    ensures !LiveAt(ActivationAfter(Active(stamp), Use(now, true, true, true), duration), duration, now)
  {}

  datatype TrustedKind = Plain | Html | Script | ScriptUrl
  datatype CspPolicy = CspPolicy(enforce: bool, requiresScript: bool, restrictsNames: bool,
                                 names: set<string>, wildcard: bool, allowDuplicates: bool,
                                 deniesEval: bool, allowsTrustedEval: bool)

  predicate {:fuel 32} TrustedTypesRequired(policies: seq<CspPolicy>) {
    if |policies| == 0 then false
    else (policies[0].enforce && policies[0].requiresScript) || TrustedTypesRequired(policies[1..])
  }

  predicate {:fuel 32} TrustedPolicyPermitted(policies: seq<CspPolicy>, name: string, duplicate: bool) {
    (name != "default" || !duplicate) &&
    (if |policies| == 0 then true else
      (!policies[0].enforce || !policies[0].restrictsNames ||
        ((name in policies[0].names || policies[0].wildcard) &&
          (!duplicate || policies[0].allowDuplicates))) &&
      TrustedPolicyPermitted(policies[1..], name, duplicate))
  }

  predicate TrustedSinkPermitted(policies: seq<CspPolicy>, supportsTypes: bool, expected: TrustedKind,
                                 provided: TrustedKind, converted: TrustedKind) {
    !supportsTypes || !TrustedTypesRequired(policies) || provided == expected || converted == expected
  }

  predicate {:fuel 32} CompilesUnderAllPolicies(policies: seq<CspPolicy>, typesRequired: bool) {
    if |policies| == 0 then true else
      (!policies[0].enforce || !policies[0].deniesEval || (typesRequired && policies[0].allowsTrustedEval)) &&
      CompilesUnderAllPolicies(policies[1..], typesRequired)
  }

  predicate ScriptCompilationPermitted(policies: seq<CspPolicy>, typesSupported: bool) {
    CompilesUnderAllPolicies(policies, typesSupported && TrustedTypesRequired(policies))
  }

  predicate EvalSourceConforms(original: seq<int>, converted: seq<int>) {
    original == converted
  }

  datatype PolicySource = ParentDocument | NavigationInitiator | ResponseDocument
  function EffectiveCsp(source: PolicySource, parent: seq<CspPolicy>,
                        initiator: seq<CspPolicy>, response: seq<CspPolicy>): seq<CspPolicy> {
    match source
    case ParentDocument => parent
    case NavigationInitiator => initiator
    case ResponseDocument => response
  }

  lemma EnforcingMorePoliciesDoesNotPermitARejectedValue(extra: CspPolicy, policies: seq<CspPolicy>,
                                                         expected: TrustedKind, provided: TrustedKind, converted: TrustedKind)
    requires !TrustedSinkPermitted(policies, true, expected, provided, converted)
    ensures !TrustedSinkPermitted([extra] + policies, true, expected, provided, converted)
  {}

  datatype Capability = Scripts | SameOrigin | Forms | Popups | PopupWithoutSandbox |
                        Modals | TopNavigation(activation: bool)
  predicate LayerPermits(tokens: set<string>, capability: Capability) {
    match capability
    case Scripts => "allow-scripts" in tokens
    case SameOrigin => "allow-same-origin" in tokens
    case Forms => "allow-forms" in tokens
    case Popups => "allow-popups" in tokens
    case PopupWithoutSandbox => "allow-popups-to-escape-sandbox" in tokens
    case Modals => "allow-modals" in tokens && "allow-same-origin" in tokens
    case TopNavigation(active) => ("allow-top-navigation" in tokens ||
      (active && "allow-top-navigation-by-user-activation" in tokens))
  }

  predicate {:fuel 32} SandboxPermits(layers: seq<set<string>>, capability: Capability) {
    if |layers| == 0 then true
    else LayerPermits(layers[0], capability) && SandboxPermits(layers[1..], capability)
  }

  predicate FramesConform(layers: seq<set<string>>, scriptsMustBeBlocked: bool, originMustBeOpaque: bool) {
    (!scriptsMustBeBlocked || !SandboxPermits(layers, Scripts)) &&
    (!originMustBeOpaque || !SandboxPermits(layers, SameOrigin))
  }

  predicate OpenerConforms(requireIsolation: bool, createsAuxiliary: bool, noopener: bool, noreferrer: bool,
                           separatesGroup: bool) {
    !requireIsolation || !createsAuxiliary || noopener || noreferrer || separatesGroup
  }

  lemma NestedSandboxRetainsBlockedCapability(parent: seq<set<string>>, child: set<string>, capability: Capability)
    requires !SandboxPermits(parent, capability)
    ensures !SandboxPermits([child] + parent, capability)
  {}

  datatype SameSiteValue = Default | Lax | Strict | NoneSite
  datatype CookiePrefix = NoPrefix | SecurePrefix | HostPrefix
  datatype Cookie = Cookie(validPair: bool, sameSite: SameSiteValue, secure: bool, httpOnly: bool,
                           hasDomain: bool, domain: string, hasPath: bool, path: string, prefix: CookiePrefix, partitioned: bool)
  datatype CookieContext = CookieContext(secureTransport: bool, sameSiteContext: bool, httpApi: bool,
                                         topNavigation: bool, host: string, browserAllows: bool,
                                         honorsPartitioned: bool, originEligible: bool)

  predicate CookiePermitted(cookie: Cookie, context: CookieContext) {
    cookie.validPair && context.browserAllows && context.originEligible &&
    (!cookie.hasDomain || cookie.domain == context.host) &&
    (!cookie.secure || context.secureTransport) &&
    (!cookie.httpOnly || context.httpApi) &&
    (if cookie.sameSite == NoneSite then cookie.secure
     else context.sameSiteContext || (context.httpApi && context.topNavigation)) &&
    (!cookie.partitioned || !context.honorsPartitioned || cookie.secure) &&
    (match cookie.prefix
      case NoPrefix => true
      case SecurePrefix => cookie.secure
      case HostPrefix => cookie.secure && !cookie.hasDomain && cookie.hasPath && cookie.path == "/")
  }

  datatype SharedMemoryProfile = Unavailable | ExplicitlyExposed | RequiresIsolation
  datatype Isolation = KnownCapability(isolated: bool) |
    DocumentPolicy(secure: bool, openerPolicy: string, embedderPolicy: string, permissionGranted: bool,
                   loadedWithPolicy: bool)

  predicate IsolatedDocument(isolation: Isolation) {
    match isolation
    case KnownCapability(isolated) => isolated
    case DocumentPolicy(secure, openerPolicy, embedderPolicy, permissionGranted, loadedWithPolicy) =>
      secure && openerPolicy == "same-origin" &&
      (embedderPolicy == "require-corp" || embedderPolicy == "credentialless") &&
      permissionGranted && loadedWithPolicy
  }

  predicate SharedMemoryExposed(policy: SharedMemoryProfile, isolation: Isolation) {
    policy == ExplicitlyExposed || (policy == RequiresIsolation && IsolatedDocument(isolation))
  }

  datatype UnloadEvent = RegisterUnload(listener: int) | RemoveUnload(listener: int) | AbortUnload(listener: int)
  function AdvanceUnload(listeners: set<int>, event: UnloadEvent): set<int> {
    match event
    case RegisterUnload(id) => listeners + {id}
    case RemoveUnload(id) => listeners - {id}
    case AbortUnload(id) => listeners - {id}
  }

  predicate UnloadRegistrationConforms(blocksBfcache: bool, listeners: set<int>, listener: int) {
    !blocksBfcache || listener !in listeners
  }

  datatype ResourceKind = Endpoint | Socket
  datatype LifecycleEvent = Restore | Begin(id: int, resource: string, kind: ResourceKind) |
    OpenSocket(id: int) | Respond(id: int, status: int) | Disconnect(id: int)
  datatype Freshness = WaitingForRestore | Restored(tracked: set<int>, ready: set<int>)

  function AdvanceFreshness(state: Freshness, event: LifecycleEvent, resource: string, kind: ResourceKind): Freshness {
    if event.Restore? then Restored({}, {})
    else if state.WaitingForRestore? then state
    else
      match event
      case Restore => Restored({}, {})
      case Begin(id, target, actual) =>
        (if target == resource && actual == kind then Restored(state.tracked + {id}, state.ready - {id}) else state)
      case OpenSocket(id) =>
        (if id in state.tracked then Restored(state.tracked, state.ready + {id}) else state)
      case Respond(id, status) =>
        (if id in state.tracked then Restored(state.tracked, if 200 <= status < 300 then state.ready + {id} else state.ready - {id}) else state)
      case Disconnect(id) => Restored(state.tracked - {id}, state.ready - {id})
  }

  predicate FreshAfterRestore(state: Freshness, minimum: nat) {
    state.Restored? && 0 < minimum <= |state.ready|
  }

  lemma OldCompletionCannotRefresh(id: int, resource: string, kind: ResourceKind)
    ensures !FreshAfterRestore(AdvanceFreshness(Restored({}, {}), Respond(id, 200), resource, kind), 1)
  {}
}
