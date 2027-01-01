// Exact pure UI machine induction theorem, deterministic replay equivalence,
// command isolation, and safe two-machine product composition.
module ExactUiMachineKernel {
  datatype Phase = Idle | Loading | Ready | ErrorState

  datatype State = State(
    phase: Phase,
    count: int,
    pendingReq: int,
    errorCode: int
  )

  datatype Msg =
    | Submit(reqId: int)
    | Succeed(reqId: int, value: int)
    | Fail(reqId: int, code: int)
    | Retry(reqId: int)
    | Reset

  datatype Cmd =
    | NoCmd
    | SendRequest(reqId: int)
    | LogError(code: int)

  predicate Valid(s: State)
  {
    s.count >= 0 &&
    match s.phase {
      case Idle => s.pendingReq == -1 && s.errorCode == 0
      case Loading => s.pendingReq >= 0 && s.errorCode == 0
      case Ready => s.pendingReq == -1 && s.errorCode == 0
      case ErrorState => s.pendingReq == -1 && s.errorCode > 0
    }
  }

  function Init(): (State, Cmd)
  {
    (State(Idle, 0, -1, 0), NoCmd)
  }

  function Step(s: State, m: Msg): (State, Cmd)
  {
    match m {
      case Submit(reqId) =>
        if s.phase == Idle && reqId >= 0 then
          (State(Loading, s.count, reqId, 0), SendRequest(reqId))
        else
          (s, NoCmd)
      case Succeed(reqId, value) =>
        if s.phase == Loading && reqId == s.pendingReq && value >= 0 then
          (State(Ready, value, -1, 0), NoCmd)
        else
          (s, NoCmd)
      case Fail(reqId, code) =>
        if s.phase == Loading && reqId == s.pendingReq && code > 0 then
          (State(ErrorState, s.count, -1, code), LogError(code))
        else
          (s, NoCmd)
      case Retry(reqId) =>
        if s.phase == ErrorState && reqId >= 0 then
          (State(Loading, s.count, reqId, 0), SendRequest(reqId))
        else
          (s, NoCmd)
      case Reset =>
        (State(Idle, 0, -1, 0), NoCmd)
    }
  }

  function RunTrace(s: State, trace: seq<Msg>): (State, seq<Cmd>)
    decreases |trace|
  {
    if |trace| == 0 then (s, [])
    else
      var (s1, c1) := Step(s, trace[0]);
      var (sf, rest) := RunTrace(s1, trace[1..]);
      (sf, [c1] + rest)
  }

  // ---- Induction theorem ----

  lemma InitEstablishesValid()
    ensures Valid(Init().0)
    ensures Init().1 == NoCmd
  {
  }

  lemma StepPreservesValid(s: State, m: Msg)
    requires Valid(s)
    ensures Valid(Step(s, m).0)
  {
  }

  lemma TraceInductionPreservesValid(s: State, trace: seq<Msg>)
    requires Valid(s)
    ensures Valid(RunTrace(s, trace).0)
    ensures |RunTrace(s, trace).1| == |trace|
    decreases |trace|
  {
    if |trace| > 0 {
      var (s1, _) := Step(s, trace[0]);
      StepPreservesValid(s, trace[0]);
      TraceInductionPreservesValid(s1, trace[1..]);
    }
  }

  lemma InitTracePreservesValid(trace: seq<Msg>)
    ensures Valid(RunTrace(Init().0, trace).0)
  {
    InitEstablishesValid();
    TraceInductionPreservesValid(Init().0, trace);
  }

  // ---- Deterministic replay equivalence ----

  function ReplayTail(s: State, trace: seq<Msg>, acc: seq<Cmd>): (State, seq<Cmd>)
    decreases |trace|
  {
    if |trace| == 0 then (s, acc)
    else
      var (s1, c1) := Step(s, trace[0]);
      ReplayTail(s1, trace[1..], acc + [c1])
  }

  lemma ReplayTailEquivalence(s: State, trace: seq<Msg>, acc: seq<Cmd>)
    ensures ReplayTail(s, trace, acc) == (RunTrace(s, trace).0, acc + RunTrace(s, trace).1)
    decreases |trace|
  {
    if |trace| == 0 {
      assert acc + [] == acc;
    } else {
      var (s1, c1) := Step(s, trace[0]);
      ReplayTailEquivalence(s1, trace[1..], acc + [c1]);
      var (_, rest) := RunTrace(s1, trace[1..]);
      assert (acc + [c1]) + rest == acc + ([c1] + rest);
    }
  }

  lemma DeterministicReplay(s: State, trace: seq<Msg>)
    ensures ReplayTail(s, trace, []) == RunTrace(s, trace)
  {
    ReplayTailEquivalence(s, trace, []);
    assert [] + RunTrace(s, trace).1 == RunTrace(s, trace).1;
  }

  lemma TraceConcatComposition(s: State, t1: seq<Msg>, t2: seq<Msg>)
    ensures RunTrace(s, t1 + t2) ==
            (RunTrace(RunTrace(s, t1).0, t2).0, RunTrace(s, t1).1 + RunTrace(RunTrace(s, t1).0, t2).1)
    decreases |t1|
  {
    if |t1| == 0 {
      assert t1 + t2 == t2;
      assert [] + RunTrace(s, t2).1 == RunTrace(s, t2).1;
    } else {
      assert (t1 + t2)[0] == t1[0];
      assert (t1 + t2)[1..] == t1[1..] + t2;
      var (s1, c1) := Step(s, t1[0]);
      TraceConcatComposition(s1, t1[1..], t2);
      var r1Rest := RunTrace(s1, t1[1..]);
      var r2 := RunTrace(r1Rest.0, t2);
      assert [c1] + (r1Rest.1 + r2.1) == ([c1] + r1Rest.1) + r2.1;
    }
  }

  // ---- Command isolation ----

  lemma StaleResponseIsolated(s: State, reqId: int, value: int, code: int)
    requires Valid(s)
    requires s.phase != Loading || reqId != s.pendingReq
    ensures Step(s, Succeed(reqId, value)) == (s, NoCmd)
    ensures Step(s, Fail(reqId, code)) == (s, NoCmd)
  {
  }

  lemma CommandsOnlyOnAuthorizedTransitions(s: State, m: Msg)
    requires Valid(s)
    ensures Step(s, m).1 != NoCmd ==> (
      (Step(s, m).1.SendRequest? && Step(s, m).0.phase == Loading &&
       Step(s, m).0.pendingReq == Step(s, m).1.reqId &&
       (s.phase == Idle || s.phase == ErrorState)) ||
      (Step(s, m).1.LogError? && s.phase == Loading &&
       Step(s, m).0.phase == ErrorState &&
       Step(s, m).0.errorCode == Step(s, m).1.code)
    )
  {
  }

  // ---- Safe two-machine product composition ----

  datatype ModalPhase = Closed | Open

  datatype ModalState = ModalState(
    phase: ModalPhase,
    depth: int
  )

  datatype ModalMsg = OpenModal | CloseModal

  predicate ModalValid(ms: ModalState)
  {
    match ms.phase {
      case Closed => ms.depth == 0
      case Open => ms.depth >= 1
    }
  }

  function ModalInit(): ModalState
  {
    ModalState(Closed, 0)
  }

  function ModalStep(ms: ModalState, rm: ModalMsg): ModalState
  {
    match rm {
      case OpenModal => ModalState(Open, ms.depth + 1)
      case CloseModal =>
        if ms.depth > 1 then ModalState(Open, ms.depth - 1)
        else ModalState(Closed, 0)
    }
  }

  datatype ProductState = ProductState(left: State, right: ModalState)
  datatype ProductMsg = LeftMsg(m: Msg) | RightMsg(rm: ModalMsg)

  predicate ProductValid(ps: ProductState)
  {
    Valid(ps.left) && ModalValid(ps.right)
  }

  function ProductInit(): ProductState
  {
    ProductState(Init().0, ModalInit())
  }

  function ProductStep(ps: ProductState, pm: ProductMsg): (ProductState, Cmd)
  {
    match pm {
      case LeftMsg(m) =>
        var (l', c) := Step(ps.left, m);
        (ProductState(l', ps.right), c)
      case RightMsg(rm) =>
        (ProductState(ps.left, ModalStep(ps.right, rm)), NoCmd)
    }
  }

  function RunProductTrace(ps: ProductState, trace: seq<ProductMsg>): (ProductState, seq<Cmd>)
    decreases |trace|
  {
    if |trace| == 0 then (ps, [])
    else
      var (ps1, c1) := ProductStep(ps, trace[0]);
      var (psf, rest) := RunProductTrace(ps1, trace[1..]);
      (psf, [c1] + rest)
  }

  lemma ProductInitValid()
    ensures ProductValid(ProductInit())
  {
  }

  lemma ModalStepPreservesValid(ms: ModalState, rm: ModalMsg)
    requires ModalValid(ms)
    ensures ModalValid(ModalStep(ms, rm))
  {
    match rm {
      case OpenModal =>
        match ms.phase {
          case Closed => assert ms.depth == 0;
          case Open => assert ms.depth >= 1;
        }
      case CloseModal =>
        if ms.depth > 1 {
          assert ms.depth - 1 >= 1;
        }
    }
  }

  lemma ProductStepPreservesValid(ps: ProductState, pm: ProductMsg)
    requires ProductValid(ps)
    ensures ProductValid(ProductStep(ps, pm).0)
  {
    match pm {
      case LeftMsg(m) => StepPreservesValid(ps.left, m);
      case RightMsg(rm) => ModalStepPreservesValid(ps.right, rm);
    }
  }

  lemma ProductFrameIsolation(ps: ProductState, m: Msg, rm: ModalMsg)
    requires ProductValid(ps)
    ensures ProductStep(ps, LeftMsg(m)).0.right == ps.right
    ensures ProductStep(ps, RightMsg(rm)).0.left == ps.left
    ensures ProductStep(ps, RightMsg(rm)).1 == NoCmd
  {
  }

  lemma ProductTracePreservesValid(ps: ProductState, trace: seq<ProductMsg>)
    requires ProductValid(ps)
    ensures ProductValid(RunProductTrace(ps, trace).0)
    decreases |trace|
  {
    if |trace| > 0 {
      var (ps1, _) := ProductStep(ps, trace[0]);
      ProductStepPreservesValid(ps, trace[0]);
      ProductTracePreservesValid(ps1, trace[1..]);
    }
  }
  // Scalar and dispatch relations used by extracted reducer and contract models.
  datatype ExactScalar =
    ExactUndefined | ExactNull | ExactBoolean(boolean: bool) | ExactText(text: string) |
    ExactNumber(bits: int) | ExactBigInt(integer: int)

  function MagnitudeBits(bits: int): int { if bits >= 9223372036854775808 then bits - 9223372036854775808 else bits }

  predicate ExactNaN(bits: int) { MagnitudeBits(bits) > 9218868437227405312 }

  predicate ExactNullish(value: ExactScalar) { value.ExactNull? || value.ExactUndefined? }

  predicate ExactTruth(value: ExactScalar) {
    match value {
      case ExactUndefined => false
      case ExactNull => false
      case ExactBoolean(b) => b
      case ExactText(t) => |t| != 0
      case ExactNumber(n) => MagnitudeBits(n) != 0 && !ExactNaN(n)
      case ExactBigInt(n) => n != 0
    }
  }

  predicate ExactEqual(left: ExactScalar, right: ExactScalar) {
    if left.ExactNumber? && right.ExactNumber? then
      !ExactNaN(left.bits) && !ExactNaN(right.bits) &&
      (left.bits == right.bits || (MagnitudeBits(left.bits) == 0 && MagnitudeBits(right.bits) == 0))
    else left == right
  }

  predicate ExactLess(left: ExactScalar, right: ExactScalar) {
    if left.ExactNumber? && right.ExactNumber? then
      var l := left.bits;
      var r := right.bits;
      !ExactNaN(l) && !ExactNaN(r) &&
      !(MagnitudeBits(l) == 0 && MagnitudeBits(r) == 0) &&
      (if l >= 9223372036854775808 then r < 9223372036854775808 || l > r
       else r < 9223372036854775808 && l < r)
    else if left.ExactBigInt? && right.ExactBigInt? then left.integer < right.integer
    else false
  }

  datatype ExactDispatch = ExactDispatch(target: string, command: string, changed: bool, modifiesPeer: bool)

  predicate InsideModel(states: set<string>, step: ExactDispatch) { step.target in states }

  predicate AuthorizedExactDispatch(step: ExactDispatch, authorized: bool) { step.command == "" || authorized }

  predicate FreshExactDispatch(step: ExactDispatch, origin: string, request: ExactScalar, pending: ExactScalar) {
    (!ExactNullish(pending) && ExactEqual(request, pending)) || (step.target == origin && step.command == "" && !step.changed)
  }

  predicate TracksExactRequest(request: ExactScalar, previous: ExactScalar, pending: ExactScalar) {
    ExactNullish(previous) && !ExactNullish(request) && ExactEqual(request, pending)
  }

  predicate ProductFrameUnchanged(step: ExactDispatch) { !step.modifiesPeer }

}
