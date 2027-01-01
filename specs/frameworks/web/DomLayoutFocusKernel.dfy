module WebDomLayoutFocusKernel {
  // Nearest ancestor first. A top-layer box cuts off the normal ancestor chain.
  datatype FixedBox = FixedBox(id: nat, generatesBox: bool, transformable: bool,
    transform: bool, filter: bool, perspective: bool, contain: bool,
    transformHint: bool, filterHint: bool, documentRoot: bool, topLayer: bool)

  predicate FormsFixedBlock(box: FixedBox) {
    box.generatesBox &&
    (box.contain ||
      (box.transformable && (box.transform || box.perspective || box.transformHint)) ||
      (!box.documentRoot && (box.filter || box.filterHint)))
  }

  function FixedOwner(ancestors: seq<FixedBox>): nat
    decreases |ancestors|
  {
    if |ancestors| == 0 then 0
    else if FormsFixedBlock(ancestors[0]) then ancestors[0].id
    else if ancestors[0].topLayer then 0
    else FixedOwner(ancestors[1..])
  }

  function FixedBoxOwner(topLayer: bool, ancestors: seq<FixedBox>): nat {
    if topLayer then 0 else FixedOwner(ancestors)
  }

  predicate StableFixedOwner(beforeFixed: bool, afterFixed: bool, beforeTop: bool, afterTop: bool,
    before: seq<FixedBox>, after: seq<FixedBox>) {
    beforeFixed && afterFixed ==> FixedBoxOwner(beforeTop, before) == FixedBoxOwner(afterTop, after)
  }

  datatype FocusFacts = FocusFacts(native: bool, explicitTabIndex: bool, disabled: bool,
    rendered: bool, inertPath: seq<nat>, outsideNativeModal: bool, hiddenAriaPath: seq<nat>)

  predicate Focusable(facts: FocusFacts) {
    (facts.native || facts.explicitTabIndex) && !facts.disabled && facts.rendered &&
      |facts.inertPath| == 0 && !facts.outsideNativeModal
  }

  predicate ExposedFocusable(facts: FocusFacts) {
    Focusable(facts) ==> |facts.hiddenAriaPath| == 0
  }

  predicate ContainedModalFocus(facts: FocusFacts, inside: bool) {
    Focusable(facts) ==> inside
  }

  // A positive index is the position in the browser top-layer stack. Author
  // stacking contexts, regardless of z-index, are painted below that stack.
  function {:fuel 16} LayerPosition(stack: seq<nat>, element: nat): nat
    decreases |stack|
  {
    if |stack| == 0 then 0
    else if stack[|stack| - 1] == element then |stack|
    else LayerPosition(stack[..|stack| - 1], element)
  }

  predicate TopLayerPrecedence(foreground: nat, background: nat, stack: seq<nat>) {
    LayerPosition(stack, background) == 0 || LayerPosition(stack, foreground) > LayerPosition(stack, background)
  }

  // The last shadow boundary is outermost from the document listener's view.
  function DocumentTarget(original: nat, shadowHosts: seq<nat>): nat {
    if |shadowHosts| == 0 then original else shadowHosts[|shadowHosts| - 1]
  }

  datatype ClickTrace = ClickTrace(target: nat, deliveredEffects: seq<nat>)
  predicate RetargetInvariant(original: nat, shadowHosts: seq<nat>, actual: ClickTrace, reference: ClickTrace) {
    actual.target == DocumentTarget(original, shadowHosts) &&
    reference.target == original && actual.deliveredEffects == reference.deliveredEffects
  }

  // All sequences preserve node identity. A scan is skipped when a surviving
  // child started in the traversed suffix and disappeared from the read trace.
  datatype ChildEdit = ChildEdit(before: seq<nat>, after: seq<nat>)

  function {:fuel 16} ChildIndex(children: seq<nat>, child: nat): int
    decreases |children|
  {
    if |children| == 0 then -1
    else if children[0] == child then 0
    else
      var rest := ChildIndex(children[1..], child);
      if rest < 0 then -1 else rest + 1
  }

  predicate {:fuel 16} ShiftedLeft(edits: seq<ChildEdit>, child: nat)
    decreases |edits|
  {
    |edits| > 0 &&
      ((var before := ChildIndex(edits[0].before, child);
        var after := ChildIndex(edits[0].after, child);
        0 <= after < before) || ShiftedLeft(edits[1..], child))
  }

  predicate {:fuel 16} CompleteLiveScan(initial: seq<nat>, finalChildren: seq<nat>, visits: seq<nat>,
    initialIndex: nat, edits: seq<ChildEdit>)
    decreases |initial|
  {
    |initial| == 0 ||
      ((initialIndex == 0 && initial[0] in finalChildren && ShiftedLeft(edits, initial[0]) ==> initial[0] in visits) &&
        CompleteLiveScan(initial[1..], finalChildren, visits, if initialIndex == 0 then 0 else initialIndex - 1, edits))
  }

  datatype TransitionTiming = TransitionTiming(duration: real, delay: real)
  datatype AnimationTiming = AnimationTiming(duration: real, delay: real, iterations: real,
    finiteIterations: bool, playing: bool, hasTimeline: bool)

  predicate GeneratesTransition(beforeValue: int, afterValue: int, timing: TransitionTiming) {
    beforeValue != afterValue && timing.duration >= 0.0 && timing.duration + timing.delay > 0.0
  }

  predicate FiniteAnimationEnd(timing: AnimationTiming) {
    timing.duration >= 0.0 && timing.iterations >= 0.0 && timing.finiteIterations && timing.playing && timing.hasTimeline
  }

  datatype WaitState = Completed | Awaiting
  datatype WaitSource = Timer(delay: real) | TransitionEvent(before: int, after: int, transition: TransitionTiming)
    | AnimationEvent(animation: AnimationTiming)

  predicate SourceCanEnd(source: WaitSource) {
    match source
    case Timer(delay) => delay >= 0.0
    case TransitionEvent(before, after, timing) => GeneratesTransition(before, after, timing)
    case AnimationEvent(timing) => FiniteAnimationEnd(timing)
  }

  function AdvanceWait(wait: WaitState, source: WaitSource, deliversToResolver: bool): WaitState {
    if wait == Completed || (SourceCanEnd(source) && deliversToResolver) then Completed else Awaiting
  }

  lemma TopLayerAboveAuthorStack(top: nat)
    requires top > 0
    ensures !TopLayerPrecedence(0, top, [top])
  {
    assert [top][..0] == [];
    assert LayerPosition([], 0) == 0;
    assert LayerPosition([top], top) == 1;
    assert LayerPosition([top], 0) == 0;
  }

  lemma ZeroDurationTransitionWithPositiveDelay(beforeValue: int, afterValue: int, delay: real)
    requires beforeValue != afterValue && delay > 0.0
    ensures GeneratesTransition(beforeValue, afterValue, TransitionTiming(0.0, delay))
  {}

  lemma ZeroDurationAnimationCanEnd(delay: real)
    ensures FiniteAnimationEnd(AnimationTiming(0.0, delay, 1.0, true, true, true))
  {}
}
