module WebJsRuntimeSemanticsKernel {
  // Finite numbers encode the native binary64 sign, significand and base-2 exponent.
  datatype JsNum = Finite(negative: bool, significand: nat, exponent: int) | NegZero | PosInf | NegInf | JsNaN

  function SortSign(x: JsNum): int {
    match x
    case NegInf => -1
    case PosInf => 1
    case Finite(negative, significand, _) => if significand == 0 then 0 else if negative then -1 else 1
    case _ => 0 // CompareArrayElements converts NaN to +0.
  }

  predicate ComparatorTripleLaws(aa: JsNum, ab: JsNum, ba: JsNum, bc: JsNum, ac: JsNum) {
    SortSign(aa) == 0 && SortSign(ab) == -SortSign(ba) &&
    (SortSign(ab) == -1 && SortSign(bc) == -1 ==> SortSign(ac) == -1) &&
    (SortSign(ab) == 0 && SortSign(bc) == 0 ==> SortSign(ac) == 0)
  }

  datatype SortSlot = Hole | NumericSlot(value: JsNum)
  predicate StableSortStep(first: JsNum, later: JsNum, before: seq<SortSlot>, after: seq<SortSlot>) {
    SortSign(first) == SortSign(later) && before == after
  }

  predicate ComparatorLaws(rows: seq<seq<JsNum>>) {
    (forall i | 0 <= i < |rows| :: |rows[i]| == |rows|) &&
    (forall i | 0 <= i < |rows| :: SortSign(rows[i][i]) == 0) &&
    (forall i, j | 0 <= i < |rows| && 0 <= j < |rows| :: SortSign(rows[i][j]) == -SortSign(rows[j][i])) &&
    (forall i, j, k | 0 <= i < |rows| && 0 <= j < |rows| && 0 <= k < |rows| ::
      (SortSign(rows[i][j]) == -1 && SortSign(rows[j][k]) == -1 ==> SortSign(rows[i][k]) == -1) &&
      (SortSign(rows[i][j]) == 0 && SortSign(rows[j][k]) == 0 ==> SortSign(rows[i][k]) == 0))
  }

  predicate GuardRejectsNaN(value: JsNum) { !value.JsNaN? }

  predicate PreciseInteger(exact: int, rounded: JsNum, represented: int) {
    (rounded.Finite? || rounded.NegZero?) && represented == exact
  }

  // Entries are end offsets of the first match starting at each UTF-16 offset,
  // or -1 when the pattern does not match there.
  datatype RegExpState = RegExpState(global: bool, sticky: bool, lastIndex: int)
  datatype RegExpResult = NoMatch | Match(first: nat, past: nat)

  function FindMatch(ends: seq<int>, start: nat, sticky: bool): RegExpResult
    decreases |ends| - start
  {
    if start >= |ends| then NoMatch
    else if ends[start] >= start then Match(start, ends[start])
    else if sticky then NoMatch
    else FindMatch(ends, start + 1, sticky)
  }

  function RegExpMatchAt(state: RegExpState, ends: seq<int>): RegExpResult {
    FindMatch(ends, if (state.global || state.sticky) && state.lastIndex > 0 then state.lastIndex else 0, state.sticky)
  }

  function NextLastIndex(state: RegExpState, ends: seq<int>): int {
    if !state.global && !state.sticky then state.lastIndex
    else match RegExpMatchAt(state, ends)
      case NoMatch => 0
      case Match(_, end) => end
  }

  predicate StableRegExpUse(state: RegExpState, ends: seq<int>, returnsMatch: bool) {
    var actual := RegExpMatchAt(state, ends);
    var reference := RegExpMatchAt(RegExpState(state.global, state.sticky, 0), ends);
    if returnsMatch then actual == reference else actual.NoMatch? == reference.NoMatch?
  }

  datatype Utf16Unit = Bmp(code: nat) | HighSurrogate(code: nat) | LowSurrogate(code: nat)

  predicate BetweenSurrogates(units: seq<Utf16Unit>, offset: int) {
    0 < offset < |units| && units[offset - 1].HighSurrogate? && units[offset].LowSurrogate?
  }

  function ClampOffset(offset: int, size: nat): nat {
    if offset < 0 then 0 else if offset > size then size else offset
  }

  function SliceOffset(offset: int, size: nat): nat {
    ClampOffset(if offset < 0 then size + offset else offset, size)
  }

  predicate SlicePreservesPairs(units: seq<Utf16Unit>, start: int, end: int, substring: bool) {
    var a := if substring then ClampOffset(start, |units|) else SliceOffset(start, |units|);
    var b := if substring then ClampOffset(end, |units|) else SliceOffset(end, |units|);
    (a == b || (!substring && b < a)) || (!BetweenSurrogates(units, a) && !BetweenSurrogates(units, b))
  }

  ghost predicate AllTextSlicePreservesPairs(start: int, end: int, substring: bool, hasEnd: bool) {
    forall size: nat | size >= 2 ::
      var a := if substring then ClampOffset(start, size) else SliceOffset(start, size);
      var b := if !hasEnd then size else if substring then ClampOffset(end, size) else SliceOffset(end, size);
      a == b || (!substring && b < a) || ((a == 0 || a == size) && (b == 0 || b == size))
  }

  datatype JsonValue = Primitive | JsNumeric(number: JsNum) | Missing | BigInteger | UnsupportedObject(items: seq<JsonValue>) |
    ArrayValue(id: nat, elements: seq<JsonValue>) | ObjectValue(id: nat, fields: seq<JsonValue>) | Revisit(id: nat)

  predicate JsonPreserves(value: JsonValue, stack: set<nat>)
    decreases value
  {
    match value
    case Primitive => true
    case JsNumeric(n) => n.Finite?
    case Missing => false
    case BigInteger => false
    case UnsupportedObject(_) => false
    case Revisit(id) => id !in stack
    case ArrayValue(id, values) => forall child | child in values :: JsonPreserves(child, stack + {id})
    case ObjectValue(id, values) => forall child | child in values :: JsonPreserves(child, stack + {id})
  }

  predicate IsDigit(unit: nat) { 48 <= unit <= 57 }

  function Decimal(units: seq<nat>, start: nat, size: nat): int
    requires start + size <= |units|
    decreases size
  {
    if size == 0 then 0 else 10 * Decimal(units, start, size - 1) + units[start + size - 1] - 48
  }

  predicate Part(units: seq<nat>, start: nat, size: nat, low: int, high: int) {
    start + size <= |units| && (forall i | start <= i < start + size :: IsDigit(units[i])) && low <= Decimal(units, start, size) <= high
  }

  predicate UnitAt(units: seq<nat>, index: nat, unit: nat) { index < |units| && units[index] == unit }

  predicate NumericZone(units: seq<nat>, index: nat) {
    |units| == index + 6 && (UnitAt(units, index, 43) || UnitAt(units, index, 45)) &&
      Part(units, index + 1, 2, 0, 23) && UnitAt(units, index + 3, 58) && Part(units, index + 4, 2, 0, 59)
  }

  predicate Zone(units: seq<nat>, index: nat) {
    |units| == index || (|units| == index + 1 && UnitAt(units, index, 90)) || NumericZone(units, index)
  }

  predicate Time(units: seq<nat>, index: nat) {
    Part(units, index, 2, 0, 24) && UnitAt(units, index + 2, 58) && Part(units, index + 3, 2, 0, 59) &&
      (Part(units, index, 2, 0, 23) || Part(units, index + 3, 2, 0, 0)) &&
      (Zone(units, index + 5) || (UnitAt(units, index + 5, 58) && Part(units, index + 6, 2, 0, 59) &&
        (Part(units, index, 2, 0, 23) || Part(units, index + 6, 2, 0, 0)) &&
        (Zone(units, index + 8) || (UnitAt(units, index + 8, 46) && Part(units, index + 9, 3, 0, 999) &&
          (Part(units, index, 2, 0, 23) || Part(units, index + 9, 3, 0, 0)) && Zone(units, index + 12)))))
  }

  function DaysInMonth(year: int, month: int): int {
    if month == 2 then (if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28)
    else if month == 4 || month == 6 || month == 9 || month == 11 then 30 else 31
  }

  predicate DateRemainder(units: seq<nat>, index: nat, year: int) {
    |units| == index || (UnitAt(units, index, 84) && Time(units, index + 1)) ||
      (UnitAt(units, index, 45) && Part(units, index + 1, 2, 1, 12) &&
      (|units| == index + 3 || (UnitAt(units, index + 3, 84) && Time(units, index + 4)) || (UnitAt(units, index + 3, 45) &&
        Part(units, index + 4, 2, 1, DaysInMonth(year, Decimal(units, index + 1, 2))) &&
        (|units| == index + 6 || (UnitAt(units, index + 6, 84) && Time(units, index + 7))))))
  }

  predicate DateTimeStringFormat(units: seq<nat>) {
    (Part(units, 0, 4, 0, 9999) && DateRemainder(units, 4, Decimal(units, 0, 4))) ||
      ((UnitAt(units, 0, 43) || UnitAt(units, 0, 45)) && Part(units, 1, 6, 0, 999999) &&
        (UnitAt(units, 0, 43) || Decimal(units, 1, 6) > 0) &&
        DateRemainder(units, 7, if UnitAt(units, 0, 45) then -Decimal(units, 1, 6) else Decimal(units, 1, 6)))
  }

  datatype DateProfile = V8 | SpiderMonkey | JavaScriptCore
  datatype DateParseRoute = StandardFormat | ImplementationChoice(profile: DateProfile)

  function DateRoute(profile: DateProfile, units: seq<nat>): DateParseRoute {
    if DateTimeStringFormat(units) then StandardFormat else ImplementationChoice(profile)
  }

  predicate PortableDate(units: seq<nat>) {
    DateRoute(V8, units).StandardFormat? && DateRoute(SpiderMonkey, units).StandardFormat? && DateRoute(JavaScriptCore, units).StandardFormat?
  }

  datatype WeakRefState = WeakRefState(lastPin: nat, readTurn: nat, strongReference: bool, collectionChosen: bool)
  predicate WeakPresent(state: WeakRefState) {
    state.lastPin == state.readTurn || state.strongReference || !state.collectionChosen
  }
  predicate ValidWeakUse(read: WeakRefState, requiresTarget: bool) { requiresTarget ==> WeakPresent(read) }

  datatype DisposeMethod = MissingMethod | NonCallable | Callable
  predicate CallableDisposal(sync: DisposeMethod, async: DisposeMethod, nullish: bool, awaitUsing: bool) {
    nullish || (if awaitUsing && async != MissingMethod then async.Callable? else sync.Callable?)
  }
  predicate DisposalAwaitsPromise(awaitUsing: bool, syncFallback: bool) { awaitUsing && !syncFallback }

  datatype DisposeCompletion = Normal | Threw(errorId: nat) | Suppressed(errorId: nat, prior: DisposeCompletion)
  datatype DisposeRegistration = DisposeRegistration(token: nat, asynchronous: bool, hasMethod: bool)
  datatype DisposeStep = DisposeStep(resource: nat, failure: nat, invocationThrew: bool, waited: bool)

  function DisposalCompletion(start: DisposeCompletion, steps: seq<DisposeStep>): DisposeCompletion
    decreases |steps|
  {
    if |steps| == 0 then start
    else
      var errorId := steps[0].failure;
      var next := if errorId == 0 then start else if start.Normal? then Threw(errorId) else Suppressed(errorId, start);
      DisposalCompletion(next, steps[1..])
  }

  predicate DrainsLifo(stack: seq<DisposeRegistration>, steps: seq<DisposeStep>)
    decreases |stack|
  {
    if |stack| == 0 then |steps| == 0
    else
      var registered := stack[|stack| - 1];
      |steps| > 0 && registered.token == steps[0].resource &&
      steps[0].waited == (registered.asynchronous && registered.hasMethod && !steps[0].invocationThrew) &&
      DrainsLifo(stack[..|stack| - 1], steps[1..])
  }

  predicate ValidDisposal(stack: seq<DisposeRegistration>, steps: seq<DisposeStep>, before: DisposeCompletion, after: DisposeCompletion) {
    DrainsLifo(stack, steps) && DisposalCompletion(before, steps) == after
  }

  predicate ResourceAlive(disposedIds: set<nat>, target: nat) { target !in disposedIds }

  lemma SameJobWeakReferenceRemainsPresent(turn: nat, strong: bool, collect: bool)
    ensures WeakPresent(WeakRefState(turn, turn, strong, collect))
  {}

  lemma LastRegisteredDisposesFirst(stack: seq<DisposeRegistration>, steps: seq<DisposeStep>)
    requires |stack| > 0 && DrainsLifo(stack, steps)
    ensures |steps| > 0 && steps[0].resource == stack[|stack| - 1].token
  {}
}
