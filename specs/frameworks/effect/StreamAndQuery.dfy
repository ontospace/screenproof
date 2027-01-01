// Effect StreamService lifecycle (revoked strictly terminal),
// InfiniteService filter-epoch invalidation, and Layer dependency satisfaction totality.
module EffectStreamAndQuery {
  // ---- StreamService lifecycle ----

  datatype StreamStatus = Connecting | Streaming | Paused | Revoked

  datatype StreamEvent =
    | Connected
    | Disconnected
    | Reconnect
    | Revoke
    | DataChunk(seqNum: int)

  datatype StreamState = StreamState(
    status: StreamStatus,
    lastSeq: int,
    chunksReceived: int
  )

  predicate ValidStream(s: StreamState)
  {
    s.lastSeq >= -1 &&
    s.chunksReceived >= 0
  }

  function InitStream(): StreamState
  {
    StreamState(Connecting, -1, 0)
  }

  function StepStream(s: StreamState, e: StreamEvent): StreamState
  {
    match s.status {
      case Revoked => s
      case Connecting =>
        match e {
          case Connected => StreamState(Streaming, s.lastSeq, s.chunksReceived)
          case Revoke => StreamState(Revoked, s.lastSeq, s.chunksReceived)
          case _ => s
        }
      case Streaming =>
        match e {
          case Disconnected => StreamState(Paused, s.lastSeq, s.chunksReceived)
          case Revoke => StreamState(Revoked, s.lastSeq, s.chunksReceived)
          case DataChunk(n) =>
            if n > s.lastSeq then StreamState(Streaming, n, s.chunksReceived + 1)
            else s
          case _ => s
        }
      case Paused =>
        match e {
          case Reconnect => StreamState(Connecting, s.lastSeq, s.chunksReceived)
          case Revoke => StreamState(Revoked, s.lastSeq, s.chunksReceived)
          case _ => s
        }
    }
  }

  function RunStreamTrace(s: StreamState, events: seq<StreamEvent>): StreamState
    decreases |events|
  {
    if |events| == 0 then s
    else RunStreamTrace(StepStream(s, events[0]), events[1..])
  }

  lemma RevokedIsStrictlyTerminal(s: StreamState, e: StreamEvent)
    requires s.status == Revoked
    ensures StepStream(s, e) == s
    ensures StepStream(s, e).status == Revoked
  {
  }

  lemma RevokedPermanentAcrossTrace(s: StreamState, events: seq<StreamEvent>)
    requires s.status == Revoked
    ensures RunStreamTrace(s, events) == s
    ensures RunStreamTrace(s, events).status == Revoked
    decreases |events|
  {
    if |events| > 0 {
      RevokedPermanentAcrossTrace(StepStream(s, events[0]), events[1..]);
    }
  }

  lemma StreamStepPreservesMonotoneSeq(s: StreamState, e: StreamEvent)
    requires ValidStream(s)
    ensures ValidStream(StepStream(s, e))
    ensures StepStream(s, e).lastSeq >= s.lastSeq
    ensures StepStream(s, e).chunksReceived >= s.chunksReceived
  {
  }

  lemma StreamTracePreservesInvariant(s: StreamState, events: seq<StreamEvent>)
    requires ValidStream(s)
    ensures ValidStream(RunStreamTrace(s, events))
    ensures RunStreamTrace(s, events).lastSeq >= s.lastSeq
    decreases |events|
  {
    if |events| > 0 {
      StreamStepPreservesMonotoneSeq(s, events[0]);
      StreamTracePreservesInvariant(StepStream(s, events[0]), events[1..]);
    }
  }

  // ---- InfiniteService filter-epoch invalidation ----

  datatype Page = Page(
    epoch: int,
    pageIndex: int,
    itemCount: int
  )

  datatype InfiniteState = InfiniteState(
    activeEpoch: int,
    filterId: int,
    pages: seq<Page>,
    seenIndices: set<int>
  )

  predicate ValidInfinite(q: InfiniteState)
  {
    q.activeEpoch >= 0 &&
    (forall i :: 0 <= i < |q.pages| ==>
      q.pages[i].epoch == q.activeEpoch &&
      q.pages[i].pageIndex >= 0 &&
      q.pages[i].pageIndex in q.seenIndices) &&
    (forall i, j :: 0 <= i < j < |q.pages| ==> q.pages[i].pageIndex != q.pages[j].pageIndex)
  }

  function InitInfinite(filterId: int): InfiniteState
  {
    InfiniteState(0, filterId, [], {})
  }

  function ChangeFilter(q: InfiniteState, newFilterId: int): InfiniteState
  {
    InfiniteState(q.activeEpoch + 1, newFilterId, [], {})
  }

  function MergePage(q: InfiniteState, p: Page): InfiniteState
  {
    if p.epoch == q.activeEpoch && p.pageIndex >= 0 && p.pageIndex !in q.seenIndices then
      InfiniteState(q.activeEpoch, q.filterId, q.pages + [p], q.seenIndices + {p.pageIndex})
    else
      q
  }

  lemma StaleEpochPageRejected(q: InfiniteState, p: Page)
    requires ValidInfinite(q)
    requires p.epoch != q.activeEpoch
    ensures MergePage(q, p) == q
    ensures MergePage(q, p).pages == q.pages
  {
  }

  lemma DuplicatePageRejected(q: InfiniteState, p: Page)
    requires ValidInfinite(q)
    requires p.pageIndex in q.seenIndices
    ensures MergePage(q, p) == q
  {
  }

  lemma FilterChangeResetsPages(q: InfiniteState, newFilterId: int)
    requires ValidInfinite(q)
    ensures ValidInfinite(ChangeFilter(q, newFilterId))
    ensures ChangeFilter(q, newFilterId).pages == []
    ensures ChangeFilter(q, newFilterId).activeEpoch == q.activeEpoch + 1
  {
  }

  lemma MergePagePreservesInvariant(q: InfiniteState, p: Page)
    requires ValidInfinite(q)
    ensures ValidInfinite(MergePage(q, p))
  {
  }

  datatype InfiniteEvent = SetFilter(filterId: int) | ArrivePage(page: Page)

  function StepInfinite(q: InfiniteState, e: InfiniteEvent): InfiniteState
  {
    match e {
      case SetFilter(fid) => ChangeFilter(q, fid)
      case ArrivePage(p) => MergePage(q, p)
    }
  }

  function RunInfiniteTrace(q: InfiniteState, events: seq<InfiniteEvent>): InfiniteState
    decreases |events|
  {
    if |events| == 0 then q
    else RunInfiniteTrace(StepInfinite(q, events[0]), events[1..])
  }

  lemma InfiniteTracePreservesInvariant(q: InfiniteState, events: seq<InfiniteEvent>)
    requires ValidInfinite(q)
    ensures ValidInfinite(RunInfiniteTrace(q, events))
    ensures RunInfiniteTrace(q, events).activeEpoch >= q.activeEpoch
    decreases |events|
  {
    if |events| > 0 {
      var next := StepInfinite(q, events[0]);
      assert ValidInfinite(next);
      InfiniteTracePreservesInvariant(next, events[1..]);
    }
  }

  // ---- Layer dependency satisfaction totality ----

  datatype ServiceTag = Auth | Config | Storage | Telemetry | Http

  datatype LayerSpec = LayerSpec(
    requires_: set<ServiceTag>,
    provides_: set<ServiceTag>
  )

  function UnionProvides(layers: seq<LayerSpec>): set<ServiceTag>
    decreases |layers|
  {
    if |layers| == 0 then {}
    else layers[0].provides_ + UnionProvides(layers[1..])
  }

  function UnionRequires(layers: seq<LayerSpec>): set<ServiceTag>
    decreases |layers|
  {
    if |layers| == 0 then {}
    else layers[0].requires_ + UnionRequires(layers[1..])
  }

  datatype LayerResolution =
    | Resolved(provided: set<ServiceTag>)
    | Missing(tags: set<ServiceTag>)

  function ResolveLayerGraph(layers: seq<LayerSpec>, env: set<ServiceTag>): LayerResolution
  {
    var available := env + UnionProvides(layers);
    var missing := UnionRequires(layers) - available;
    if missing == {} then Resolved(available)
    else Missing(missing)
  }

  function ProvideLayer(provider: LayerSpec, consumer: LayerSpec): LayerSpec
  {
    LayerSpec(provider.requires_ + (consumer.requires_ - provider.provides_), consumer.provides_ + provider.provides_)
  }

  lemma ProvideEliminatesSatisfiedDeps(provider: LayerSpec, consumer: LayerSpec)
    ensures consumer.requires_ * provider.provides_ * ProvideLayer(provider, consumer).requires_ ==
            consumer.requires_ * provider.provides_ * provider.requires_
    ensures provider.provides_ <= ProvideLayer(provider, consumer).provides_
    ensures consumer.provides_ <= ProvideLayer(provider, consumer).provides_
  {
  }

  lemma UnionRequiresCoversEach(layers: seq<LayerSpec>, i: int)
    requires 0 <= i < |layers|
    ensures layers[i].requires_ <= UnionRequires(layers)
    decreases |layers|
  {
    if i > 0 {
      UnionRequiresCoversEach(layers[1..], i - 1);
    }
  }

  lemma LayerSatisfactionTotal(layers: seq<LayerSpec>, env: set<ServiceTag>)
    ensures match ResolveLayerGraph(layers, env) {
      case Resolved(p) =>
        p == env + UnionProvides(layers) &&
        forall i :: 0 <= i < |layers| ==> layers[i].requires_ <= p
      case Missing(tags) =>
        tags != {} &&
        tags <= UnionRequires(layers) &&
        tags * (env + UnionProvides(layers)) == {}
    }
  {
    var available := env + UnionProvides(layers);
    var missing := UnionRequires(layers) - available;
    if missing == {} {
      forall i | 0 <= i < |layers|
        ensures layers[i].requires_ <= available
      {
        UnionRequiresCoversEach(layers, i);
      }
    }
  }
  // A Query definition owns a distinct entry per canonical encoded argument key.
  predicate UserKeysSeparate(left: seq<int>, right: seq<int>, leftKey: seq<int>, rightKey: seq<int>)
  {
    left != right ==> leftKey != rightKey
  }

  function WriteUserPage(entries: map<seq<int>, seq<int>>, key: seq<int>, page: int): map<seq<int>, seq<int>>
  {
    var held := if key in entries then entries[key] else [];
    entries[key := held + [page]]
  }

  predicate DistinctItemKeys(keys: seq<int>)
  {
    forall i, j :: 0 <= i < j < |keys| ==> keys[i] != keys[j]
  }

  function InsertItemKey(keys: seq<int>, key: int): seq<int>
  {
    if key in keys then keys else keys + [key]
  }

  lemma InsertPreservesItemKeys(keys: seq<int>, key: int)
    requires DistinctItemKeys(keys)
    ensures DistinctItemKeys(InsertItemKey(keys, key))
  {
  }

  datatype UserStreamEdge = UserStreamEdge(from: int, event: int, to: int)

  function UserReachable(edges: seq<UserStreamEdge>, start: int, rounds: nat): set<int>
    decreases rounds
  {
    if rounds == 0 then {start}
    else
      var previous := UserReachable(edges, start, rounds - 1);
      previous + (set edge | edge in edges && edge.from in previous :: edge.to)
  }

  predicate UserLifecycleValid(edges: seq<UserStreamEdge>, initial: int, nodes: nat,
                               streaming: int, paused: int, connecting: int, revoked: int,
                               disconnect: int, reconnect: int, revoke: int)
  {
    var reachable := UserReachable(edges, initial, nodes);
    streaming in reachable && paused in reachable && connecting in reachable && revoked in reachable &&
    (exists edge :: edge in edges && edge.from == streaming && edge.event == disconnect && edge.to == paused) &&
    (forall edge :: edge in edges && edge.from == streaming && edge.event == disconnect ==> edge.to == paused) &&
    (exists edge :: edge in edges && edge.from == paused && edge.event == reconnect &&
      (edge.to == connecting || edge.to == streaming)) &&
    (exists edge :: edge in edges && edge.from == streaming && edge.event == revoke && edge.to == revoked) &&
    (forall edge :: edge in edges && edge.from in reachable && edge.event == revoke ==> edge.to == revoked) &&
    (forall edge :: edge in edges ==> edge.from != revoked)
  }

}
