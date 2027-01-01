// Fetch, Streams, DOM, URL and Encoding algorithms over lowered host events.
module WebFetchStreamsAbortKernel {
  datatype BodyState = Body(body: int, hasStream: bool)
  datatype BodyAction = Consume | Clone

  datatype ReaderEvent = Acquire(reader: int, stream: int) | Release(reader: int, stream: int) |
    Cancel(reader: int, stream: int) | Read(reader: int, stream: int) |
    BodyConsume(stream: int) | InternalLock(stream: int) | Transfer(stream: int) | DirectCancel(stream: int)
  function ReaderOwner(stream: int, events: seq<ReaderEvent>): int
    decreases |events|
  {
    if |events| == 0 then 0
    else
      var previous := ReaderOwner(stream, events[..|events|-1]);
      match events[|events|-1]
        case Acquire(r, s) => if s == stream then r else previous
        case Release(r, s) => if s == stream && r == previous then 0 else previous
        case Cancel(_, _) => previous
        case Read(_, _) => previous
        case BodyConsume(s) => if s == stream then -1 else previous
        case InternalLock(s) => if s == stream then -1 else previous
        case Transfer(s) => if s == stream then -1 else previous
        case DirectCancel(_) => previous
  }

  predicate Disturbed(stream: int, event: ReaderEvent) {
    event.stream == stream &&
      (event.Read? || event.Cancel? || event.BodyConsume? || event.Transfer? || event.DirectCancel?)
  }

  predicate NotDisturbed(stream: int, events: seq<ReaderEvent>)
    decreases |events|
  {
    |events| == 0 || (!Disturbed(stream, events[0]) && NotDisturbed(stream, events[1..]))
  }

  predicate BodyAvailableAt(state: BodyState, action: BodyAction, events: seq<ReaderEvent>) {
    !state.hasStream || (ReaderOwner(state.body, events) == 0 && NotDisturbed(state.body, events))
  }

  predicate ReaderReleased(stream: int, reader: int, escaped: bool, events: seq<ReaderEvent>) {
    escaped || ReaderOwner(stream, events) != reader
  }

  lemma CancelKeepsReader(stream: int, reader: int)
    ensures ReaderOwner(stream, [Acquire(reader, stream), Cancel(reader, stream)]) == reader
  {}

  datatype Filter = Default | ErrorResponse | Basic | Cors | Opaque | OpaqueRedirect
  datatype DecodeBody = JSONBody | TextBody | BytesBody | ReaderBody
  predicate StatusAllows(filter: Filter, status: int, hasStream: bool, operation: DecodeBody) {
    ((filter != Opaque && filter != OpaqueRedirect) || (status == 0 && !hasStream)) &&
    (if operation == JSONBody then hasStream
     else if operation == ReaderBody then hasStream
     else true)
  }

  predicate StatusExposesHttpCode(filter: Filter, status: int, wanted: int) {
    100 <= wanted <= 599 && 100 <= status <= 599 && filter != Opaque && filter != OpaqueRedirect
  }

  predicate JsonDocumentStart(prefix: seq<int>) {
    |prefix| > 0 && (
      prefix[0] in [34, 45, 91, 123] || 48 <= prefix[0] <= 57 ||
      (|prefix| >= 4 && (prefix[..4] == [110,117,108,108] || prefix[..4] == [116,114,117,101])) ||
      (|prefix| >= 5 && prefix[..5] == [102,97,108,115,101]))
  }

  datatype Origin = TupleOrigin(schemeHostPort: seq<int>) | OpaqueOrigin(identity: int)
  function OriginString(origin: Origin): seq<int> {
    if origin.OpaqueOrigin? then [110, 117, 108, 108] else origin.schemeHostPort
  }
  predicate OriginComparisonFaithful(first: Origin, second: Origin) {
    (OriginString(first) == OriginString(second)) == (first == second)
  }
  lemma DistinctOpaqueOrigins(first: Origin, second: Origin)
    requires first.OpaqueOrigin? && second.OpaqueOrigin? && first != second
    ensures !OriginComparisonFaithful(first, second)
  {}

  datatype CredMode = Include | SameOrigin | Omit
  datatype AllowOrigin = NoOrigin | Wildcard | ExactOrigin(value: seq<int>)
  datatype CorsResponse = CorsCheck(credentials: CredMode, requester: Origin, allowed: AllowOrigin, allowCredentials: bool)
  predicate CredentialsMatch(cors: CorsResponse) {
    (cors.allowed == Wildcard && cors.credentials != Include) ||
    (cors.allowed == ExactOrigin(OriginString(cors.requester)) && (cors.credentials != Include || cors.allowCredentials))
  }
  predicate TokenPresent(token: seq<int>, values: seq<seq<int>>)
    decreases |values|
  {
    |values| != 0 && (token == values[0] || TokenPresent(token, values[1..]))
  }

  predicate PreflightHeadersPermitted(credentials: CredMode, unsafeHeaders: seq<seq<int>>, allowed: seq<seq<int>>)
    decreases |unsafeHeaders|
  {
    |unsafeHeaders| == 0 ||
      ((TokenPresent(unsafeHeaders[0], allowed) ||
         (credentials != Include && unsafeHeaders[0] != [97,117,116,104,111,114,105,122,97,116,105,111,110] && TokenPresent([42], allowed))) &&
       PreflightHeadersPermitted(credentials, unsafeHeaders[1..], allowed))
  }

  predicate PreflightAdmits(status: int, credentials: CredMode, methodName: seq<int>, listsWellFormed: bool,
    methods: seq<seq<int>>, unsafeHeaders: seq<seq<int>>, allowed: seq<seq<int>>) {
    200 <= status <= 299 && listsWellFormed &&
    (methodName == [71,69,84] || methodName == [72,69,65,68] || methodName == [80,79,83,84] ||
     TokenPresent(methodName, methods) || (credentials != Include && TokenPresent([42], methods))) &&
    PreflightHeadersPermitted(credentials, unsafeHeaders, allowed)
  }

  datatype Redirect = RedirectHop(from: Origin, to: Origin, authorizationBefore: bool,
    authorizationAfter: bool, sourceCookiesAfter: bool)
  predicate RedirectFollowsCredentialRules(hop: Redirect) {
    (hop.from != hop.to ==> !hop.authorizationAfter && !hop.sourceCookiesAfter) &&
    (hop.from == hop.to ==> hop.authorizationAfter == hop.authorizationBefore)
  }
  lemma WildcardCannotShareIncludedCredentials(origin: Origin)
    ensures !CredentialsMatch(CorsCheck(Include, origin, Wildcard, true))
  {}

  datatype ListenerKey = Listener(target: int, callback: int, capture: bool)
  datatype ListenerEvent = Listen(key: ListenerKey, once: bool) | Remove(key: ListenerKey) | Invoke(key: ListenerKey, once: bool)
  predicate Registered(key: ListenerKey, events: seq<ListenerEvent>)
    decreases |events|
  {
    if |events| == 0 then false
    else
      var present := Registered(key, events[..|events|-1]);
      match events[|events|-1]
        case Listen(k, _) => key == k || present
        case Remove(k) => key != k && present
        case Invoke(k, once) => (key != k || !once) && present
  }

  datatype ListenerLifetime = SignalLifetime(publiclyRetained: bool, active: bool, sources: seq<int>, retained: seq<int>)
  predicate ReachesRetainedSignal(sources: seq<int>, retained: seq<int>)
    decreases |sources|
  {
    |sources| != 0 && (sources[0] in retained || ReachesRetainedSignal(sources[1..], retained))
  }
  predicate ListenerReleased(key: ListenerKey, lifetime: ListenerLifetime, events: seq<ListenerEvent>) {
    !(lifetime.publiclyRetained || (lifetime.active && ReachesRetainedSignal(lifetime.sources, lifetime.retained))) ||
      !Registered(key, events)
  }

  datatype AbortEvent = Aborted(signal: int, step: int, time: int)
  datatype Work = Attempt(signal: int, step: int, time: int, previousAttempts: int) | Commit(signal: int, step: int, time: int)
  predicate BeforeWork(event: AbortEvent, work: Work) {
    event.signal == work.signal && event.time <= work.time && event.step < work.step
  }
  predicate AbortOrdersWork(events: seq<AbortEvent>, work: Work)
    decreases |events|
  {
    |events| == 0 ||
      ((!BeforeWork(events[0], work) || (work.Attempt? && work.previousAttempts == 0)) && AbortOrdersWork(events[1..], work))
  }

  predicate AbortHistorySafe(events: seq<AbortEvent>, work: seq<Work>)
    decreases |work|
  {
    |work| == 0 || (AbortOrdersWork(events, work[0]) && AbortHistorySafe(events, work[1..]))
  }

  datatype ByteState = Pending(need: int, prefix: int, lo: int, hi: int)
  datatype ByteStep = Step(state: ByteState, output: seq<int>)
  function Ready(): ByteState { Pending(0, 0, 128, 191) }
  function Lead(b: int): ByteStep {
    if b < 128 then Step(Ready(), [b])
    else if 194 <= b <= 223 then Step(Pending(1, b - 192, 128, 191), [])
    else if 224 <= b <= 239 then Step(Pending(2, b - 224, if b == 224 then 160 else 128, if b == 237 then 159 else 191), [])
    else if 240 <= b <= 244 then Step(Pending(3, b - 240, if b == 240 then 144 else 128, if b == 244 then 143 else 191), [])
    else Step(Ready(), [-1])
  }
  function Byte(state: ByteState, b: int): ByteStep {
    if state.need == 0 then Lead(b)
    else if b < state.lo || b > state.hi then
      var next := Lead(b);
      Step(next.state, [-1] + next.output)
    else
      var point := state.prefix * 64 + b - 128;
      if state.need == 1 then Step(Ready(), [point])
      else Step(Pending(state.need - 1, point, 128, 191), [])
  }
  datatype DecodeState = Decoder(state: ByteState, bomSeen: bool, streaming: bool)
  predicate Utf8Start(before: DecodeState, active: DecodeState) {
    active == (if before.streaming then before else Decoder(Ready(), false, false))
  }
  predicate Utf8ByteValid(before: ByteState, octet: int, after: ByteState, output: seq<int>) {
    0 <= octet <= 255 && Byte(before, octet) == Step(after, output)
  }
  predicate Utf8FlushValid(before: ByteState, streaming: bool, output: seq<int>) {
    output == (if !streaming && before.need > 0 then [-1] else [])
  }
  predicate Utf8PointValid(raw: int, ignoreBom: bool, bomSeen: bool, output: seq<int>) {
    output == (if raw == -1 then [65533] else if raw == 65279 && !ignoreBom && !bomSeen then [] else [raw])
  }
  predicate Utf8FatalValid(fatalMode: bool, points: seq<int>, fatal: bool) {
    fatal == (fatalMode && -1 in points)
  }
  predicate Utf8Equivalent(actual: seq<int>, actualFatal: bool, expected: seq<int>, expectedFatal: bool) {
    actualFatal == expectedFatal && (actualFatal || actual == expected)
  }

}
