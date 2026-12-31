// Verified core TypeScript prelude for Screenproof's native TS-to-Dafny compiler.
// Models Option, Result, safe-integer arithmetic, arrays (seq), strings, and Math helpers.

module TsPrelude {
  // IEEE-754 double safe integer bounds (2^53 - 1).
  const MIN_SAFE_INT: int := -9007199254740991
  const MAX_SAFE_INT: int := 9007199254740991

  datatype Option<T> = None | Some(value: T)
  datatype Result<T, E> = Ok(value: T) | Err(error: E)

  predicate IsSafeInt(x: int)
  {
    MIN_SAFE_INT <= x && x <= MAX_SAFE_INT
  }

  predicate IsNat(x: int)
  {
    x >= 0
  }

  // Option helpers
  function OptionGetOr<T>(o: Option<T>, fallback: T): T
  {
    match o {
      case Some(v) => v
      case None => fallback
    }
  }

  predicate OptionIsSome<T>(o: Option<T>)
  {
    o.Some?
  }

  // Safe arithmetic helpers
  function MathMin(a: int, b: int): int
  {
    if a <= b then a else b
  }

  function MathMax(a: int, b: int): int
  {
    if a >= b then a else b
  }

  function MathAbs(a: int): int
  {
    if a < 0 then -a else a
  }

  function MathClamp(x: int, lo: int, hi: int): int
    requires lo <= hi
    ensures lo <= MathClamp(x, lo, hi) && MathClamp(x, lo, hi) <= hi
  {
    if x < lo then lo else if x > hi then hi else x
  }

  function MathFloor(x: real): int
  {
    x.Floor
  }

  function MathCeil(x: real): int
  {
    -((-x).Floor)
  }

  function MathTrunc(x: real): int
  {
    if x >= 0.0 then x.Floor else -((-x).Floor)
  }

  function SafeDiv(a: int, b: int): int
    requires b != 0
  {
    a / b
  }

  function SafeMod(a: int, b: int): int
    requires b != 0
  {
    a % b
  }

  // Sequence / Array helpers matching JS semantics
  function SeqClampIndex(len: int, idx: int): int
    requires len >= 0
    ensures 0 <= SeqClampIndex(len, idx) && SeqClampIndex(len, idx) <= len
  {
    var raw := if idx < 0 then len + idx else idx;
    if raw < 0 then 0 else if raw > len then len else raw
  }

  function SeqSlice<T>(s: seq<T>, start: int, end: int): seq<T>
    ensures |SeqSlice(s, start, end)| <= |s|
  {
    var lo := SeqClampIndex(|s|, start);
    var hi := SeqClampIndex(|s|, end);
    if lo >= hi then [] else s[lo..hi]
  }

  function SeqTake<T>(s: seq<T>, n: int): seq<T>
    ensures |SeqTake(s, n)| <= |s|
  {
    if n <= 0 then [] else if n >= |s| then s else s[..n]
  }

  function SeqDrop<T>(s: seq<T>, n: int): seq<T>
    ensures |SeqDrop(s, n)| <= |s|
  {
    if n <= 0 then s else if n >= |s| then [] else s[n..]
  }

  function SeqConcat<T>(a: seq<T>, b: seq<T>): seq<T>
    ensures |SeqConcat(a, b)| == |a| + |b|
  {
    a + b
  }

  function SeqAt<T>(s: seq<T>, i: int): Option<T>
  {
    if 0 <= i && i < |s| then Some(s[i]) else None
  }

  predicate SeqIncludes<T(==)>(s: seq<T>, x: T)
  {
    x in s
  }

  function SeqIndexOfFrom<T(==)>(s: seq<T>, x: T, from: nat): int
    requires from <= |s|
    ensures SeqIndexOfFrom(s, x, from) == -1 || (from <= SeqIndexOfFrom(s, x, from) && SeqIndexOfFrom(s, x, from) < |s|)
    ensures SeqIndexOfFrom(s, x, from) >= 0 ==> s[SeqIndexOfFrom(s, x, from)] == x
    decreases |s| - from
  {
    if from == |s| then -1
    else if s[from] == x then from
    else SeqIndexOfFrom(s, x, from + 1)
  }

  function SeqIndexOf<T(==)>(s: seq<T>, x: T): int
    ensures SeqIndexOf(s, x) == -1 || (0 <= SeqIndexOf(s, x) && SeqIndexOf(s, x) < |s|)
    ensures SeqIndexOf(s, x) >= 0 ==> s[SeqIndexOf(s, x)] == x
  {
    SeqIndexOfFrom(s, x, 0)
  }

  function SeqLastIndexOfAt<T(==)>(s: seq<T>, x: T, idx: int): int
    requires idx < |s|
    ensures SeqLastIndexOfAt(s, x, idx) == -1 || (0 <= SeqLastIndexOfAt(s, x, idx) && SeqLastIndexOfAt(s, x, idx) <= idx)
    ensures SeqLastIndexOfAt(s, x, idx) >= 0 ==> s[SeqLastIndexOfAt(s, x, idx)] == x
    decreases if idx < 0 then 0 else idx + 1
  {
    if idx < 0 then -1
    else if s[idx] == x then idx
    else SeqLastIndexOfAt(s, x, idx - 1)
  }

  function SeqLastIndexOf<T(==)>(s: seq<T>, x: T): int
    ensures SeqLastIndexOf(s, x) == -1 || (0 <= SeqLastIndexOf(s, x) && SeqLastIndexOf(s, x) < |s|)
  {
    SeqLastIndexOfAt(s, x, |s| - 1)
  }

  // String helpers (string == seq<char> in Dafny)
  predicate StrStartsWith(s: string, prefix: string)
  {
    |prefix| <= |s| && s[..|prefix|] == prefix
  }

  predicate StrEndsWith(s: string, suffix: string)
  {
    |suffix| <= |s| && s[|s| - |suffix|..] == suffix
  }

  function StrIndexOfFrom(s: string, sub: string, from: nat): int
    requires from <= |s|
    ensures StrIndexOfFrom(s, sub, from) == -1 || (from <= StrIndexOfFrom(s, sub, from) && StrIndexOfFrom(s, sub, from) + |sub| <= |s|)
    decreases |s| - from
  {
    if from + |sub| > |s| then -1
    else if s[from..from + |sub|] == sub then from
    else StrIndexOfFrom(s, sub, from + 1)
  }

  function StrIndexOf(s: string, sub: string): int
    ensures StrIndexOf(s, sub) == -1 || (0 <= StrIndexOf(s, sub) && StrIndexOf(s, sub) + |sub| <= |s|)
  {
    StrIndexOfFrom(s, sub, 0)
  }

  predicate StrIncludes(s: string, sub: string)
  {
    StrIndexOf(s, sub) >= 0
  }

  predicate IsWsChar(c: char)
  {
    c == ' ' || c == '\t' || c == '\n' || c == '\r'
  }

  function StrTrimLeft(s: string): string
    ensures |StrTrimLeft(s)| <= |s|
    decreases |s|
  {
    if |s| == 0 then ""
    else if IsWsChar(s[0]) then StrTrimLeft(s[1..])
    else s
  }

  function StrTrimRight(s: string): string
    ensures |StrTrimRight(s)| <= |s|
    decreases |s|
  {
    if |s| == 0 then ""
    else if IsWsChar(s[|s| - 1]) then StrTrimRight(s[..|s| - 1])
    else s
  }

  function StrTrim(s: string): string
    ensures |StrTrim(s)| <= |s|
  {
    StrTrimRight(StrTrimLeft(s))
  }

  function StrSlice(s: string, start: int, end: int): string
    ensures |StrSlice(s, start, end)| <= |s|
  {
    SeqSlice(s, start, end)
  }

  function StrJoin(parts: seq<string>, sep: string): string
    decreases |parts|
  {
    if |parts| == 0 then ""
    else if |parts| == 1 then parts[0]
    else parts[0] + sep + StrJoin(parts[1..], sep)
  }

  function StrSplitNonEmpty(s: string, sep: string): seq<string>
    requires |sep| > 0
    ensures |StrSplitNonEmpty(s, sep)| >= 1
    decreases |s|
  {
    var idx := StrIndexOf(s, sep);
    if idx < 0 then [s]
    else [s[..idx]] + StrSplitNonEmpty(s[idx + |sep|..], sep)
  }

  function StrSplit(s: string, sep: string): seq<string>
  {
    if |sep| == 0 then []
    else StrSplitNonEmpty(s, sep)
  }

  function CharToLower(c: char): char
  {
    if 'A' <= c && c <= 'Z' then ((c as int) + 32) as char else c
  }

  function CharToUpper(c: char): char
  {
    if 'a' <= c && c <= 'z' then ((c as int) - 32) as char else c
  }

  function StrToLower(s: string): string
    ensures |StrToLower(s)| == |s|
    decreases |s|
  {
    if |s| == 0 then "" else [CharToLower(s[0])] + StrToLower(s[1..])
  }

  function StrToUpper(s: string): string
    ensures |StrToUpper(s)| == |s|
    decreases |s|
  {
    if |s| == 0 then "" else [CharToUpper(s[0])] + StrToUpper(s[1..])
  }

  // Verified prelude sanity lemmas (non-vacuity + core algebraic properties)
  lemma SafeIntBoundsValid()
    ensures IsSafeInt(0)
    ensures IsSafeInt(MAX_SAFE_INT)
    ensures IsSafeInt(MIN_SAFE_INT)
    ensures !IsSafeInt(MAX_SAFE_INT + 1)
    ensures !IsSafeInt(MIN_SAFE_INT - 1)
  {
  }

  lemma MathMinMaxConsistent(a: int, b: int)
    ensures MathMin(a, b) <= MathMax(a, b)
    ensures MathAbs(a) >= 0
    ensures MathMin(a, b) == a || MathMin(a, b) == b
    ensures MathMax(a, b) == a || MathMax(a, b) == b
  {
  }

  lemma SeqSlicePreservesBounds<T>(s: seq<T>, start: int, end: int)
    ensures |SeqSlice(s, start, end)| <= |s|
    ensures |SeqSlice(s, 0, |s|)| == |s|
  {
  }

  lemma SeqIndexOfSound<T>(s: seq<T>, x: T)
    ensures SeqIndexOf(s, x) >= 0 ==> x in s && s[SeqIndexOf(s, x)] == x
  {
  }

  lemma StrTrimMonotone(s: string)
    ensures |StrTrim(s)| <= |s|
    ensures StrTrim("") == ""
  {
  }

  lemma StrPrefixSuffixSelf(s: string)
    ensures StrStartsWith(s, s)
    ensures StrEndsWith(s, s)
    ensures StrStartsWith(s, "")
    ensures StrEndsWith(s, "")
  {
  }
}
