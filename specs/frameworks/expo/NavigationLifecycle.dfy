// Expo Router & React Native navigation lifecycle, AppState transitions,
// deep-link validation totality, and Fabric surface replacement atomicity.
module ExpoNavigationLifecycle {
  type RouteId = int

  datatype TabState = TabState(
    stack: seq<RouteId>,
    focused: bool
  )

  datatype NavState = NavState(
    tabs: seq<TabState>,
    activeTab: int,
    knownRoutes: seq<RouteId>
  )

  function CountFocused(tabs: seq<TabState>): nat
  {
    if |tabs| == 0 then 0
    else (if tabs[0].focused then 1 else 0) + CountFocused(tabs[1..])
  }

  predicate ValidNav(s: NavState)
  {
    |s.knownRoutes| > 0 &&
    |s.tabs| > 0 &&
    0 <= s.activeTab < |s.tabs| &&
    (forall i :: 0 <= i < |s.tabs| ==> |s.tabs[i].stack| >= 1) &&
    (forall i :: 0 <= i < |s.tabs| ==> (s.tabs[i].focused <==> i == s.activeTab)) &&
    CountFocused(s.tabs) == 1
  }

  lemma CountFocusedUpdate(tabs: seq<TabState>, idx: int, newTab: TabState)
    requires 0 <= idx < |tabs|
    ensures CountFocused(tabs[idx := newTab]) ==
            CountFocused(tabs) - (if tabs[idx].focused then 1 else 0) + (if newTab.focused then 1 else 0)
  {
    if idx == 0 {
      assert tabs[0 := newTab][1..] == tabs[1..];
    } else {
      assert tabs[idx := newTab][0] == tabs[0];
      assert tabs[idx := newTab][1..] == tabs[1..][idx - 1 := newTab];
      CountFocusedUpdate(tabs[1..], idx - 1, newTab);
    }
  }

  lemma CountFocusedSingle(tabs: seq<TabState>, active: int)
    requires 0 <= active < |tabs|
    requires forall i :: 0 <= i < |tabs| ==> (tabs[i].focused <==> i == active)
    ensures CountFocused(tabs) == 1
  {
    if active == 0 {
      CountFocusedZero(tabs[1..]);
    } else {
      assert !tabs[0].focused;
      CountFocusedSingle(tabs[1..], active - 1);
    }
  }

  lemma CountFocusedZero(tabs: seq<TabState>)
    requires forall i :: 0 <= i < |tabs| ==> !tabs[i].focused
    ensures CountFocused(tabs) == 0
  {
    if |tabs| > 0 {
      CountFocusedZero(tabs[1..]);
    }
  }

  function InitNav(knownRoutes: seq<RouteId>, numTabs: int): NavState
    requires |knownRoutes| > 0
    requires numTabs > 0
  {
    var home := knownRoutes[0];
    var tabs := seq(numTabs, i => TabState([home], i == 0));
    NavState(tabs, 0, knownRoutes)
  }

  lemma InitNavValid(knownRoutes: seq<RouteId>, numTabs: int)
    requires |knownRoutes| > 0
    requires numTabs > 0
    ensures ValidNav(InitNav(knownRoutes, numTabs))
  {
    var s := InitNav(knownRoutes, numTabs);
    CountFocusedSingle(s.tabs, 0);
  }

  function PushRoute(s: NavState, route: RouteId): NavState
    requires ValidNav(s)
  {
    if route in s.knownRoutes then
      var tab := s.tabs[s.activeTab];
      var updated := TabState(tab.stack + [route], tab.focused);
      NavState(s.tabs[s.activeTab := updated], s.activeTab, s.knownRoutes)
    else
      s
  }

  function PopRoute(s: NavState): NavState
    requires ValidNav(s)
  {
    var tab := s.tabs[s.activeTab];
    if |tab.stack| > 1 then
      var updated := TabState(tab.stack[..|tab.stack| - 1], tab.focused);
      NavState(s.tabs[s.activeTab := updated], s.activeTab, s.knownRoutes)
    else
      s
  }

  function SwitchTab(s: NavState, targetTab: int): NavState
    requires ValidNav(s)
  {
    if 0 <= targetTab < |s.tabs| && targetTab != s.activeTab then
      var cleared := s.tabs[s.activeTab := TabState(s.tabs[s.activeTab].stack, false)];
      var focused := cleared[targetTab := TabState(cleared[targetTab].stack, true)];
      NavState(focused, targetTab, s.knownRoutes)
    else
      s
  }

  datatype DeepLinkResult =
    | Resolved(tabIdx: int, routeId: RouteId)
    | Fallback(tabIdx: int, routeId: RouteId)

  function ResolveDeepLink(knownRoutes: seq<RouteId>, numTabs: int, tabIdx: int, target: RouteId): DeepLinkResult
    requires |knownRoutes| > 0
    requires numTabs > 0
  {
    if 0 <= tabIdx < numTabs && target in knownRoutes then
      Resolved(tabIdx, target)
    else
      Fallback(0, knownRoutes[0])
  }

  function ApplyDeepLink(s: NavState, tabIdx: int, target: RouteId): NavState
    requires ValidNav(s)
  {
    var res := ResolveDeepLink(s.knownRoutes, |s.tabs|, tabIdx, target);
    var (destTab, destRoute) := match res {
      case Resolved(t, r) => (t, r)
      case Fallback(t, r) => (t, r)
    };
    var switched := SwitchTab(s, destTab);
    SwitchTabPreservesValid(s, destTab);
    PushRoute(switched, destRoute)
  }

  lemma PushPreservesValid(s: NavState, route: RouteId)
    requires ValidNav(s)
    ensures ValidNav(PushRoute(s, route))
    ensures CountFocused(PushRoute(s, route).tabs) <= 1
  {
    if route in s.knownRoutes {
      var tab := s.tabs[s.activeTab];
      var updated := TabState(tab.stack + [route], tab.focused);
      CountFocusedUpdate(s.tabs, s.activeTab, updated);
    }
  }

  lemma PopPreservesValidAndNonEmpty(s: NavState)
    requires ValidNav(s)
    ensures ValidNav(PopRoute(s))
    ensures |PopRoute(s).tabs[PopRoute(s).activeTab].stack| >= 1
    ensures CountFocused(PopRoute(s).tabs) <= 1
  {
    var tab := s.tabs[s.activeTab];
    if |tab.stack| > 1 {
      var updated := TabState(tab.stack[..|tab.stack| - 1], tab.focused);
      CountFocusedUpdate(s.tabs, s.activeTab, updated);
    }
  }

  lemma SwitchTabPreservesValid(s: NavState, targetTab: int)
    requires ValidNav(s)
    ensures ValidNav(SwitchTab(s, targetTab))
    ensures CountFocused(SwitchTab(s, targetTab).tabs) == 1
  {
    if 0 <= targetTab < |s.tabs| && targetTab != s.activeTab {
      var next := SwitchTab(s, targetTab);
      CountFocusedSingle(next.tabs, targetTab);
    }
  }

  lemma DeepLinkResolutionTotal(knownRoutes: seq<RouteId>, numTabs: int, tabIdx: int, target: RouteId)
    requires |knownRoutes| > 0
    requires numTabs > 0
    ensures match ResolveDeepLink(knownRoutes, numTabs, tabIdx, target) {
      case Resolved(t, r) => 0 <= t < numTabs && r in knownRoutes
      case Fallback(t, r) => 0 <= t < numTabs && r in knownRoutes
    }
  {
  }

  lemma ApplyDeepLinkPreservesValid(s: NavState, tabIdx: int, target: RouteId)
    requires ValidNav(s)
    ensures ValidNav(ApplyDeepLink(s, tabIdx, target))
  {
    var res := ResolveDeepLink(s.knownRoutes, |s.tabs|, tabIdx, target);
    var (destTab, destRoute) := match res {
      case Resolved(t, r) => (t, r)
      case Fallback(t, r) => (t, r)
    };
    SwitchTabPreservesValid(s, destTab);
    PushPreservesValid(SwitchTab(s, destTab), destRoute);
  }

  datatype NavEvent =
    | Push(route: RouteId)
    | Pop
    | Switch(tabIdx: int)
    | DeepLink(tabIdx: int, route: RouteId)

  function StepNav(s: NavState, e: NavEvent): NavState
    requires ValidNav(s)
  {
    match e {
      case Push(r) => PushRoute(s, r)
      case Pop => PopRoute(s)
      case Switch(t) => SwitchTab(s, t)
      case DeepLink(t, r) => ApplyDeepLink(s, t, r)
    }
  }

  lemma StepNavPreservesValid(s: NavState, e: NavEvent)
    requires ValidNav(s)
    ensures ValidNav(StepNav(s, e))
  {
    match e {
      case Push(r) => PushPreservesValid(s, r);
      case Pop => PopPreservesValidAndNonEmpty(s);
      case Switch(t) => SwitchTabPreservesValid(s, t);
      case DeepLink(t, r) => ApplyDeepLinkPreservesValid(s, t, r);
    }
  }

  function RunNavTrace(s: NavState, events: seq<NavEvent>): NavState
    requires ValidNav(s)
    ensures ValidNav(RunNavTrace(s, events))
    decreases |events|
  {
    if |events| == 0 then s
    else
      StepNavPreservesValid(s, events[0]);
      RunNavTrace(StepNav(s, events[0]), events[1..])
  }

  lemma NavTracePreservesValid(s: NavState, events: seq<NavEvent>)
    requires ValidNav(s)
    ensures ValidNav(RunNavTrace(s, events))
    ensures CountFocused(RunNavTrace(s, events).tabs) == 1
  {
    var final_ := RunNavTrace(s, events);
    assert ValidNav(final_);
  }

  // ---- AppState active / background / inactive lifecycle ----

  datatype Platform = IOS | Android
  datatype AppPhase = Active | Inactive | Background

  datatype AppLifecycle = AppLifecycle(
    phase: AppPhase,
    timersRunning: bool,
    sensitiveVisible: bool
  )

  predicate ValidAppTransition(prev: AppPhase, next: AppPhase, platform: Platform)
  {
    prev == next ||
    (prev == Active && next == Inactive) ||
    (prev == Inactive && next == Background) ||
    (prev == Background && next == Inactive) ||
    (prev == Inactive && next == Active) ||
    (platform == Android && (
      (prev == Active && next == Background) ||
      (prev == Background && next == Active)
    ))
  }

  predicate ValidAppLifecycle(a: AppLifecycle)
  {
    (a.phase != Active ==> !a.timersRunning) &&
    (a.phase == Background ==> !a.sensitiveVisible)
  }

  function TransitionAppState(a: AppLifecycle, next: AppPhase, platform: Platform): AppLifecycle
  {
    if ValidAppTransition(a.phase, next, platform) then
      match next {
        case Active => AppLifecycle(Active, true, true)
        case Inactive => AppLifecycle(Inactive, false, a.sensitiveVisible)
        case Background => AppLifecycle(Background, false, false)
      }
    else
      a
  }

  lemma IOSBlocksDirectBackgroundJump(a: AppLifecycle)
    requires a.phase == Background
    ensures TransitionAppState(a, Active, IOS) == a
    ensures TransitionAppState(a, Active, IOS).phase == Background
  {
  }

  lemma TransitionAppStatePreservesInv(a: AppLifecycle, next: AppPhase, platform: Platform)
    requires ValidAppLifecycle(a)
    ensures ValidAppLifecycle(TransitionAppState(a, next, platform))
    ensures TransitionAppState(a, next, platform).phase == Background ==>
            !TransitionAppState(a, next, platform).timersRunning &&
            !TransitionAppState(a, next, platform).sensitiveVisible
  {
  }

  // ---- Fabric surface replacement atomicity ----

  datatype SurfacePhase = Mounted | Replacing | Committed

  datatype FabricSurface = FabricSurface(
    activeTreeId: int,
    pendingTreeId: int,
    phase: SurfacePhase,
    hasActiveTree: bool
  )

  predicate ValidFabricSurface(f: FabricSurface)
  {
    f.hasActiveTree &&
    f.activeTreeId >= 0 &&
    (f.phase == Replacing ==> f.pendingTreeId >= 0 && f.pendingTreeId != f.activeTreeId) &&
    (f.phase != Replacing ==> f.pendingTreeId == -1)
  }

  function BeginReplace(f: FabricSurface, newTreeId: int): FabricSurface
  {
    if f.phase != Replacing && newTreeId >= 0 && newTreeId != f.activeTreeId then
      FabricSurface(f.activeTreeId, newTreeId, Replacing, f.hasActiveTree)
    else
      f
  }

  function CommitReplace(f: FabricSurface): FabricSurface
  {
    if f.phase == Replacing && f.pendingTreeId >= 0 then
      FabricSurface(f.pendingTreeId, -1, Committed, true)
    else
      f
  }

  function AbortReplace(f: FabricSurface): FabricSurface
  {
    if f.phase == Replacing then
      FabricSurface(f.activeTreeId, -1, Mounted, f.hasActiveTree)
    else
      f
  }

  lemma BeginReplaceAtomic(f: FabricSurface, newTreeId: int)
    requires ValidFabricSurface(f)
    ensures ValidFabricSurface(BeginReplace(f, newTreeId))
    ensures BeginReplace(f, newTreeId).hasActiveTree
    ensures BeginReplace(f, newTreeId).activeTreeId == f.activeTreeId
  {
  }

  lemma CommitReplaceAtomic(f: FabricSurface)
    requires ValidFabricSurface(f)
    ensures ValidFabricSurface(CommitReplace(f))
    ensures CommitReplace(f).hasActiveTree
    ensures f.phase == Replacing ==>
            CommitReplace(f).activeTreeId == f.pendingTreeId &&
            CommitReplace(f).phase == Committed
  {
  }

  lemma AbortReplaceAtomic(f: FabricSurface)
    requires ValidFabricSurface(f)
    ensures ValidFabricSurface(AbortReplace(f))
    ensures AbortReplace(f).hasActiveTree
    ensures AbortReplace(f).activeTreeId == f.activeTreeId
  {
  }
  // An Expo group is addressable in a qualified href, but contributes no URL part.
  datatype RoutePart = RouteLiteral(value: string) | RouteParameter | RouteGroup(group: string) | RouteRest(optional: bool)
  datatype HrefPart = HrefLiteral(value: string) | HrefGroup(group: string)

  predicate {:fuel 32, 33} MatchesExpoHref(pattern: seq<RoutePart>, href: seq<HrefPart>)
    decreases |pattern|
  {
    if |pattern| == 0 then |href| == 0
    else match pattern[0] {
      case RouteGroup(group) =>
        if |href| > 0 && href[0].HrefGroup? then
          href[0].group == group && MatchesExpoHref(pattern[1..], href[1..])
        else MatchesExpoHref(pattern[1..], href)
      case RouteLiteral(value) =>
        |href| > 0 && href[0].HrefLiteral? && href[0].value == value && MatchesExpoHref(pattern[1..], href[1..])
      case RouteParameter =>
        |href| > 0 && href[0].HrefLiteral? && MatchesExpoHref(pattern[1..], href[1..])
      case RouteRest(optional) =>
        |pattern| == 1 && (optional || |href| > 0) && (forall i :: 0 <= i < |href| ==> href[i].HrefLiteral?)
    }
  }

  predicate ExpoTabDeclared(tabs: seq<string>, destination: string) { destination in tabs }

  predicate ExpoTabResetValid(tabs: seq<string>, selected: seq<string>, index: int) {
    0 <= index < |selected| && (forall name :: name in selected ==> ExpoTabDeclared(tabs, name))
  }

  function ExpoRootOnly(s: NavState): NavState
    requires ValidNav(s)
  {
    var active := s.tabs[s.activeTab];
    NavState(s.tabs[s.activeTab := TabState(active.stack[..1], active.focused)], s.activeTab, s.knownRoutes)
  }

  lemma ExpoRootOnlyPreservesValid(s: NavState)
    requires ValidNav(s)
    ensures ValidNav(ExpoRootOnly(s))
  {
    var active := s.tabs[s.activeTab];
    CountFocusedUpdate(s.tabs, s.activeTab, TabState(active.stack[..1], active.focused));
  }

}
