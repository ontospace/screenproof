// React 18/19 reconciliation, <Activity>, hydration determinism, and RSC Flight wire kernel.
// Contracts:
// - Keyed sibling continuity & duplicate-key rejection (state identity injectivity).
// - <Activity mode="hidden"> state preservation with effects cleanly paused.
// - Hydration determinism (server/client structural equality soundness).
// - INV-WIRE: RSC Flight serializable boundary safety at arbitrary nesting depth.

module ReactReconcileHydration {
  // 1. Keyed sibling continuity & duplicate-key rejection.
  datatype Child = Child(key: nat, kind: nat, stateId: nat)

  predicate UniqueKeys(cs: seq<Child>)
  {
    forall i, j :: 0 <= i < j < |cs| ==> cs[i].key != cs[j].key
  }

  function FindMatch(prev: seq<Child>, key: nat, kind: nat): int
    ensures -1 <= FindMatch(prev, key, kind) < |prev|
    decreases |prev|
  {
    if |prev| == 0 then -1
    else if prev[0].key == key && prev[0].kind == kind then 0
    else
      var r := FindMatch(prev[1..], key, kind);
      if r == -1 then -1 else r + 1
  }

  lemma FindMatchSound(prev: seq<Child>, key: nat, kind: nat)
    ensures var idx := FindMatch(prev, key, kind);
      (idx == -1 ==> forall i :: 0 <= i < |prev| ==> !(prev[i].key == key && prev[i].kind == kind)) &&
      (idx >= 0 ==> idx < |prev| && prev[idx].key == key && prev[idx].kind == kind)
    decreases |prev|
  {
    if |prev| > 0 {
      if prev[0].key == key && prev[0].kind == kind {
      } else {
        FindMatchSound(prev[1..], key, kind);
        var r := FindMatch(prev[1..], key, kind);
        if r == -1 {
          forall i | 0 <= i < |prev|
            ensures !(prev[i].key == key && prev[i].kind == kind)
          {
            if i == 0 {
            } else {
              assert prev[i] == prev[1..][i - 1];
            }
          }
        } else {
          assert prev[r + 1] == prev[1..][r];
        }
      }
    }
  }

  lemma FindMatchUnique(prev: seq<Child>, i: nat, j: nat)
    requires UniqueKeys(prev)
    requires i < |prev| && j < |prev|
    requires prev[i].key == prev[j].key && prev[i].kind == prev[j].kind
    ensures i == j
  {
  }

  function ReconcileChild(prev: seq<Child>, next: Child): Child
  {
    var idx := FindMatch(prev, next.key, next.kind);
    if idx >= 0 then Child(next.key, next.kind, prev[idx].stateId)
    else next
  }

  function Reconcile(prev: seq<Child>, next: seq<Child>): seq<Child>
    decreases |next|
  {
    if |next| == 0 then []
    else [ReconcileChild(prev, next[0])] + Reconcile(prev, next[1..])
  }

  lemma ReconcileMatchesPreserveStateId(prev: seq<Child>, next: seq<Child>, i: nat, j: nat)
    requires UniqueKeys(prev)
    requires i < |next| && j < |prev|
    requires next[i].key == prev[j].key && next[i].kind == prev[j].kind
    ensures |Reconcile(prev, next)| == |next|
    ensures Reconcile(prev, next)[i].stateId == prev[j].stateId
    decreases |next|
  {
    ReconcileLength(prev, next);
    if i == 0 {
      FindMatchSound(prev, next[0].key, next[0].kind);
      assert prev[j].key == next[0].key && prev[j].kind == next[0].kind;
      var idx := FindMatch(prev, next[0].key, next[0].kind);
      assert idx >= 0;
      FindMatchUnique(prev, idx, j);
    } else {
      ReconcileMatchesPreserveStateId(prev, next[1..], i - 1, j);
    }
  }

  lemma ReconcileLength(prev: seq<Child>, next: seq<Child>)
    ensures |Reconcile(prev, next)| == |next|
    decreases |next|
  {
    if |next| > 0 {
      ReconcileLength(prev, next[1..]);
    }
  }

  // Injectivity: distinct unique-keyed next children never reuse the same previous child's stateId.
  lemma ReconcilePreventsStateCrossContamination(prev: seq<Child>, next: seq<Child>, i: nat, j: nat)
    requires UniqueKeys(prev)
    requires UniqueKeys(next)
    requires i < |next| && j < |next| && i != j
    requires FindMatch(prev, next[i].key, next[i].kind) >= 0
    requires FindMatch(prev, next[j].key, next[j].kind) >= 0
    ensures FindMatch(prev, next[i].key, next[i].kind) != FindMatch(prev, next[j].key, next[j].kind)
  {
    FindMatchSound(prev, next[i].key, next[i].kind);
    FindMatchSound(prev, next[j].key, next[j].kind);
  }

  // Duplicate keys fail UniqueKeys and expose ambiguous identity.
  lemma DuplicateKeyViolatesUniqueness(k: nat, kind1: nat, kind2: nat, s1: nat, s2: nat)
    ensures !UniqueKeys([Child(k, kind1, s1), Child(k, kind2, s2)])
  {
    var cs := [Child(k, kind1, s1), Child(k, kind2, s2)];
    assert cs[0].key == cs[1].key;
    assert 0 < 1 < |cs|;
  }

  // 2. <Activity mode="hidden"> state and lifetime retention.
  datatype ActivityMode = Visible | Hidden

  datatype ActivityState = ActivityState(
    mode: ActivityMode,
    preservedState: int,
    effectsActive: bool,
    mounted: bool
  )

  predicate ActivityInv(s: ActivityState)
  {
    s.mounted && (s.effectsActive <==> s.mode == Visible)
  }

  function ToggleActivity(s: ActivityState, nextMode: ActivityMode): ActivityState
  {
    ActivityState(nextMode, s.preservedState, nextMode == Visible, s.mounted)
  }

  predicate ResourcePaused(s: ActivityState, target: ActivityMode, owned: nat, liveAfterCleanup: set<nat>)
  {
    var next := ToggleActivity(s, target);
    ActivityInv(s) && ActivityInv(next) && (next.effectsActive || owned !in liveAfterCleanup)
  }

  function RunActivityToggles(s: ActivityState, modes: seq<ActivityMode>): ActivityState
    decreases |modes|
  {
    if |modes| == 0 then s
    else RunActivityToggles(ToggleActivity(s, modes[0]), modes[1..])
  }

  lemma ActivityPreservesStateAndEffects(s: ActivityState, modes: seq<ActivityMode>)
    requires ActivityInv(s)
    ensures var end := RunActivityToggles(s, modes);
      ActivityInv(end) &&
      end.mounted &&
      end.preservedState == s.preservedState
    decreases |modes|
  {
    if |modes| > 0 {
      ActivityPreservesStateAndEffects(ToggleActivity(s, modes[0]), modes[1..]);
    }
  }

  // 3. Hydration determinism.
  datatype VNode = Text(val: int) | Elem(tag: nat, children: seq<VNode>)

  predicate CanHydrateList(server: seq<VNode>, client: seq<VNode>)
    decreases server, client
  {
    |server| == |client| &&
    (|server| == 0 || (CanHydrate(server[0], client[0]) && CanHydrateList(server[1..], client[1..])))
  }

  predicate CanHydrate(server: VNode, client: VNode)
    decreases server, client
  {
    match (server, client) {
      case (Text(a), Text(b)) => a == b
      case (Elem(t1, c1), Elem(t2, c2)) => t1 == t2 && CanHydrateList(c1, c2)
      case _ => false
    }
  }

  lemma HydrationSoundAndComplete(server: VNode, client: VNode)
    ensures CanHydrate(server, client) <==> server == client
    decreases server, client
  {
    match (server, client) {
      case (Text(_), Text(_)) =>
      case (Elem(_, c1), Elem(_, c2)) => HydrationListSoundAndComplete(c1, c2);
      case _ =>
    }
  }

  lemma HydrationListSoundAndComplete(c1: seq<VNode>, c2: seq<VNode>)
    ensures CanHydrateList(c1, c2) <==> c1 == c2
    decreases c1, c2
  {
    if |c1| == |c2| && |c1| > 0 {
      HydrationSoundAndComplete(c1[0], c2[0]);
      HydrationListSoundAndComplete(c1[1..], c2[1..]);
    }
  }

  // Environment-dependent render (e.g. Date.now() / Math.random()) can fail hydration.
  function RenderEnvNode(envVal: int): VNode
  {
    Text(envVal)
  }

  lemma EnvDependentRenderMismatches(serverEnv: int, clientEnv: int)
    requires serverEnv != clientEnv
    ensures !CanHydrate(RenderEnvNode(serverEnv), RenderEnvNode(clientEnv))
  {
  }

  // 4. Flight value algebra. Scalar payloads are interned by the front end.
  // This models structured values and reference tokens, independent of chunk
  // order and the spelling/compression of bytes on the transport.
  datatype WireToken = UndefinedToken | BigIntToken | DateToken | NumberToken
                     | RegistryToken | ActionToken | BinaryToken | BackReference
  datatype WireVal =
    | WNull
    | WBool(b: bool)
    | WInt(i: int)
    | WString(s: int)
    | WToken(ty: WireToken, id: int)
    | WArray(elems: seq<WireVal>)
    | WObject(keys: seq<int>, vals: seq<WireVal>)
    | WSet(members: seq<WireVal>)
    | WMap(domain: seq<WireVal>, range: seq<WireVal>)
    | WFunction(fnId: nat)
    | WClassInst(clsId: nat)
    | WSymbol(symId: nat)

  predicate AllSerializable(vs: seq<WireVal>)
    decreases vs
  {
    |vs| == 0 || (IsSerializable(vs[0]) && AllSerializable(vs[1..]))
  }

  predicate IsSerializable(v: WireVal)
    decreases v
  {
    match v {
      case WArray(es) => AllSerializable(es)
      case WObject(ks, vs) => |ks| == |vs| && AllSerializable(vs)
      case WSet(es) => AllSerializable(es)
      case WMap(ks, vs) => |ks| == |vs| && AllSerializable(ks) && AllSerializable(vs)
      case WFunction(_) => false
      case WClassInst(_) => false
      case WSymbol(_) => false
      case _ => true
    }
  }

  datatype Packet =
    | PNull
    | PBit(bit: int)
    | PInteger(num: int)
    | PText(text: int)
    | PToken(kind: WireToken, ident: int)
    | PList(unique: bool, items: seq<Packet>)
    | PFields(names: seq<int>, fields: seq<Packet>)
    | PTable(indices: seq<Packet>, entries: seq<Packet>)
    | PUnsupported

  function EncodeValues(vs: seq<WireVal>): seq<Packet>
    decreases vs
  {
    if |vs| == 0 then [] else [EncodeValue(vs[0])] + EncodeValues(vs[1..])
  }

  function EncodeValue(v: WireVal): Packet
    decreases v
  {
    match v {
      case WNull => PNull
      case WBool(b) => PBit(if b then 1 else 0)
      case WInt(i) => PInteger(i)
      case WString(s) => PText(s)
      case WToken(t, i) => PToken(t, i)
      case WArray(es) => PList(false, EncodeValues(es))
      case WSet(es) => PList(true, EncodeValues(es))
      case WObject(ks, vs) => PFields(ks, EncodeValues(vs))
      case WMap(ks, vs) => PTable(EncodeValues(ks), EncodeValues(vs))
      case _ => PUnsupported
    }
  }

  predicate ValidPackets(ps: seq<Packet>)
    decreases ps
  {
    |ps| == 0 || (ValidPacket(ps[0]) && ValidPackets(ps[1..]))
  }

  predicate ValidPacket(p: Packet)
    decreases p
  {
    match p {
      case PUnsupported => false
      case PBit(i) => i == 0 || i == 1
      case PList(_, ps) => ValidPackets(ps)
      case PFields(names, ps) => |names| == |ps| && ValidPackets(ps)
      case PTable(ks, vs) => |ks| == |vs| && ValidPackets(ks) && ValidPackets(vs)
      case _ => true
    }
  }

  function DecodeValues(ps: seq<Packet>): seq<WireVal>
    decreases ps
  {
    if |ps| == 0 then [] else [DeserializeFlight(ps[0])] + DecodeValues(ps[1..])
  }

  function DeserializeFlight(p: Packet): WireVal
    decreases p
  {
    match p {
      case PNull => WNull
      case PBit(i) => WBool(i == 1)
      case PInteger(i) => WInt(i)
      case PText(s) => WString(s)
      case PToken(t, i) => WToken(t, i)
      case PList(u, ps) => if u then WSet(DecodeValues(ps)) else WArray(DecodeValues(ps))
      case PFields(ks, vs) => WObject(ks, DecodeValues(vs))
      case PTable(ks, vs) => WMap(DecodeValues(ks), DecodeValues(vs))
      case PUnsupported => WNull
    }
  }

  datatype FlightResult = FlightOk(payload: Packet) | FlightRejected

  function SerializeFlight(v: WireVal): FlightResult
  {
    var p := EncodeValue(v);
    if ValidPacket(p) then FlightOk(p) else FlightRejected
  }

  lemma FlightSequenceRoundTrip(vs: seq<WireVal>)
    ensures |EncodeValues(vs)| == |vs|
    ensures ValidPackets(EncodeValues(vs)) <==> AllSerializable(vs)
    ensures AllSerializable(vs) ==> DecodeValues(EncodeValues(vs)) == vs
    decreases vs
  {
    if |vs| > 0 {
      FlightValueRoundTrip(vs[0]);
      FlightSequenceRoundTrip(vs[1..]);
      var ps := EncodeValues(vs);
      assert ps[0] == EncodeValue(vs[0]);
      assert ps[1..] == EncodeValues(vs[1..]);
      assert [vs[0]] + vs[1..] == vs;
    }
  }

  lemma FlightValueRoundTrip(v: WireVal)
    ensures ValidPacket(EncodeValue(v)) <==> IsSerializable(v)
    ensures IsSerializable(v) ==> DeserializeFlight(EncodeValue(v)) == v
    decreases v
  {
    match v {
      case WArray(es) => FlightSequenceRoundTrip(es);
      case WSet(es) => FlightSequenceRoundTrip(es);
      case WObject(ks, vs) => FlightSequenceRoundTrip(vs);
      case WMap(ks, vs) => FlightSequenceRoundTrip(ks); FlightSequenceRoundTrip(vs);
      case _ =>
    }
  }

  lemma FlightBoundarySound(v: WireVal)
    ensures SerializeFlight(v).FlightOk? <==> IsSerializable(v)
    ensures IsSerializable(v) ==> DeserializeFlight(SerializeFlight(v).payload) == v
  {
    FlightValueRoundTrip(v);
  }

  // Nesting a function at any depth inside arrays/objects is always rejected.
  function NestInArrays(inner: WireVal, depth: nat): WireVal
    decreases depth
  {
    if depth == 0 then inner
    else WArray([NestInArrays(inner, depth - 1)])
  }

  lemma NestedFunctionAlwaysRejected(fnId: nat, depth: nat)
    ensures !IsSerializable(NestInArrays(WFunction(fnId), depth))
    ensures SerializeFlight(NestInArrays(WFunction(fnId), depth)) == FlightRejected
    decreases depth
  {
    FlightBoundarySound(NestInArrays(WFunction(fnId), depth));
    if depth > 0 {
      NestedFunctionAlwaysRejected(fnId, depth - 1);
    }
  }

  // A checked value controls a checkbox or radio. Other input types
  // and text fields take their control mode from the value property.
  datatype FieldKind = ValueField | CheckField
  datatype Presence = Missing | Supplied
  datatype FormInput = FormInput(kind: FieldKind, value: Presence, checked: Presence)
  function BindingOf(input: FormInput): Presence
  {
    if input.kind.CheckField? then input.checked else input.value
  }

  predicate StableBinding(previous: FormInput, following: FormInput)
  {
    BindingOf(previous) == BindingOf(following)
  }

  lemma ValueDoesNotControlChecks(left: Presence, right: Presence, checked: Presence)
    ensures StableBinding(FormInput(CheckField,left,checked),FormInput(CheckField,right,checked))
    ensures !StableBinding(FormInput(CheckField,left,Missing),FormInput(CheckField,right,Supplied))
  {
  }

  predicate PairwiseKeys(left: Child, right: Child)
  {
    left.key != right.key
  }

  lemma PairwiseUnique(left: Child, right: Child)
    ensures PairwiseKeys(left,right) <==> UniqueKeys([left,right])
  {
    var siblings := [left,right];
    if PairwiseKeys(left,right) {
      forall i,j | 0 <= i < j < |siblings|
        ensures siblings[i].key != siblings[j].key
      {
        assert i == 0 && j == 1;
      }
    } else if UniqueKeys(siblings) {
      assert siblings[0].key != siblings[1].key;
    }
  }
}
