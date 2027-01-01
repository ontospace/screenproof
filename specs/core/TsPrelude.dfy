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

  function MathRound(x: real): int
  {
    (x + 0.5).Floor
  }

  function MathSign(x: int): int
    ensures MathSign(x) == -1 || MathSign(x) == 0 || MathSign(x) == 1
  {
    if x > 0 then 1 else if x < 0 then -1 else 0
  }

  function MathSignReal(x: real): int
    ensures MathSignReal(x) == -1 || MathSignReal(x) == 0 || MathSignReal(x) == 1
  {
    if x > 0.0 then 1 else if x < 0.0 then -1 else 0
  }

  function IntPow(base: int, exp: int): int
    requires exp >= 0
    decreases exp
  {
    if exp == 0 then 1 else base * IntPow(base, exp - 1)
  }

  function JsIntDiv(a: int, b: int): int
    requires b != 0
  {
    var q := (if a < 0 then -a else a) / (if b < 0 then -b else b);
    if (a < 0) != (b < 0) then -q else q
  }

  function JsMod(a: int, b: int): int
    requires b != 0
  {
    a - JsIntDiv(a, b) * b
  }

  function SafeDiv(a: int, b: int): int
    requires b != 0
  {
    JsIntDiv(a, b)
  }

  function SafeMod(a: int, b: int): int
    requires b != 0
  {
    JsMod(a, b)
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

  function MapGet<K, V>(m: map<K, V>, k: K): Option<V>
    ensures (k in m) ==> MapGet(m, k) == Some(m[k])
    ensures (k !in m) ==> MapGet(m, k) == None
  {
    if k in m then Some(m[k]) else None
  }

  function SeqReverse<T>(s: seq<T>): seq<T>
    ensures |SeqReverse(s)| == |s|
    ensures forall i :: 0 <= i < |s| ==> SeqReverse(s)[i] == s[|s| - 1 - i]
    decreases |s|
  {
    if |s| == 0 then [] else SeqReverse(s[1..]) + [s[0]]
  }

  function SeqIndexOfFrom<T(==)>(s: seq<T>, x: T, from: nat): int
    requires from <= |s|
    ensures SeqIndexOfFrom(s, x, from) == -1 || (from <= SeqIndexOfFrom(s, x, from) && SeqIndexOfFrom(s, x, from) < |s|)
    ensures SeqIndexOfFrom(s, x, from) >= 0 ==> s[SeqIndexOfFrom(s, x, from)] == x
    ensures SeqIndexOfFrom(s, x, from) == -1 ==> !(x in s[from..])
    decreases |s| - from
  {
    if from == |s| then -1
    else if s[from] == x then from
    else SeqIndexOfFrom(s, x, from + 1)
  }

  function SeqIndexOf<T(==)>(s: seq<T>, x: T): int
    ensures SeqIndexOf(s, x) == -1 || (0 <= SeqIndexOf(s, x) && SeqIndexOf(s, x) < |s|)
    ensures SeqIndexOf(s, x) >= 0 ==> s[SeqIndexOf(s, x)] == x
    ensures SeqIndexOf(s, x) == -1 ==> !(x in s)
  {
    assert s[0..] == s;
    SeqIndexOfFrom(s, x, 0)
  }

  function SeqIndexOfClamp<T(==)>(s: seq<T>, x: T, from: int): int
    ensures SeqIndexOfClamp(s, x, from) == -1 || (0 <= SeqIndexOfClamp(s, x, from) && SeqIndexOfClamp(s, x, from) < |s|)
    ensures SeqIndexOfClamp(s, x, from) >= 0 ==> s[SeqIndexOfClamp(s, x, from)] == x
  {
    var start := SeqClampIndex(|s|, from);
    SeqIndexOfFrom(s, x, start)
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
    var code := c as int;
    c == ' ' || c == '\t' || c == '\n' || c == '\r' || code == 11 || code == 12 ||
    code == 160 || code == 5760 || (8192 <= code && code <= 8202) ||
    code == 8232 || code == 8233 || code == 8239 || code == 8287 || code == 12288 || code == 65279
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

  function StrSubstring(s: string, start: int, end: int): string
    ensures |StrSubstring(s, start, end)| <= |s|
  {
    var a := if start < 0 then 0 else if start > |s| then |s| else start;
    var b := if end < 0 then 0 else if end > |s| then |s| else end;
    if a <= b then s[a..b] else s[b..a]
  }

  function StrStartsWithAt(s: string, prefix: string, pos: int): bool
  {
    var p := if pos < 0 then 0 else if pos > |s| then |s| else pos;
    StrStartsWith(s[p..], prefix)
  }

  function StrEndsWithAt(s: string, suffix: string, endPos: int): bool
  {
    var e := if endPos < 0 then 0 else if endPos > |s| then |s| else endPos;
    StrEndsWith(s[..e], suffix)
  }

  function StrIndexOfClamp(s: string, sub: string, from: int): int
    ensures StrIndexOfClamp(s, sub, from) == -1 || (0 <= StrIndexOfClamp(s, sub, from) && StrIndexOfClamp(s, sub, from) + |sub| <= |s|)
  {
    var p := if from < 0 then 0 else if from > |s| then |s| else from;
    StrIndexOfFrom(s, sub, p)
  }

  function StrCharAt(s: string, i: int): string
    ensures |StrCharAt(s, i)| <= 1
    ensures (0 <= i && i < |s|) ==> |StrCharAt(s, i)| == 1 && StrCharAt(s, i) == s[i..i + 1]
    ensures (i < 0 || i >= |s|) ==> StrCharAt(s, i) == ""
  {
    if 0 <= i && i < |s| then s[i..i + 1] else ""
  }

  function StrRepeat(s: string, n: int): string
    requires n >= 0
    ensures |StrRepeat(s, n)| == |s| * n
    decreases n
  {
    if n == 0 then "" else s + StrRepeat(s, n - 1)
  }

  function StrFillTo(fill: string, len: nat): string
    requires |fill| > 0
    ensures |StrFillTo(fill, len)| == len
    decreases len
  {
    if len == 0 then ""
    else if len <= |fill| then fill[..len]
    else fill + StrFillTo(fill, len - |fill|)
  }

  function StrPadStart(s: string, targetLen: int, fill: string): string
    ensures targetLen <= |s| ==> StrPadStart(s, targetLen, fill) == s
    ensures |fill| == 0 ==> StrPadStart(s, targetLen, fill) == s
    ensures |fill| > 0 && targetLen > |s| ==> |StrPadStart(s, targetLen, fill)| == targetLen
  {
    if targetLen <= |s| || |fill| == 0 then s
    else StrFillTo(fill, targetLen - |s|) + s
  }

  function StrPadEnd(s: string, targetLen: int, fill: string): string
    ensures targetLen <= |s| ==> StrPadEnd(s, targetLen, fill) == s
    ensures |fill| == 0 ==> StrPadEnd(s, targetLen, fill) == s
    ensures |fill| > 0 && targetLen > |s| ==> |StrPadEnd(s, targetLen, fill)| == targetLen
  {
    if targetLen <= |s| || |fill| == 0 then s
    else s + StrFillTo(fill, targetLen - |s|)
  }

  function DigitToString(d: nat): string
    requires d < 10
    ensures |DigitToString(d)| == 1
  {
    if d == 0 then "0" else if d == 1 then "1" else if d == 2 then "2" else if d == 3 then "3"
    else if d == 4 then "4" else if d == 5 then "5" else if d == 6 then "6" else if d == 7 then "7"
    else if d == 8 then "8" else "9"
  }

  function NatToString(n: nat): string
    ensures |NatToString(n)| >= 1
    decreases n
  {
    if n < 10 then DigitToString(n) else NatToString(n / 10) + DigitToString(n % 10)
  }

  function IntToString(n: int): string
    ensures |IntToString(n)| >= 1
  {
    if n < 0 then "-" + NatToString(-n) else NatToString(n)
  }

  function BoolToString(b: bool): string
  { if b then "true" else "false" }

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

  function StrSplitChars(s: string): seq<string>
    ensures |StrSplitChars(s)| == |s|
    decreases |s|
  {
    if |s| == 0 then [] else [s[..1]] + StrSplitChars(s[1..])
  }

  function StrSplit(s: string, sep: string): seq<string>
  {
    if |sep| == 0 then StrSplitChars(s)
    else StrSplitNonEmpty(s, sep)
  }

  // Case conversion is uninterpreted because Unicode mapping can change string length (e.g. "ß".toUpperCase() == "SS").
  function StrToLower(s: string): string

  function StrToUpper(s: string): string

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

  lemma NewPreludeSanity(s: string, x: int)
    ensures MathSign(0) == 0 && MathSign(5) == 1 && MathSign(-5) == -1
    ensures IntPow(x, 0) == 1 && IntPow(x, 2) == x * x
    ensures SeqReverse([1, 2, 3]) == [3, 2, 1]
    ensures StrSubstring("hello", 4, 1) == "ell"
    ensures StrSubstring("hello", -3, 2) == "he"
    ensures StrCharAt("abc", 1) == "b" && StrCharAt("abc", 9) == ""
    ensures StrRepeat("ab", 3) == "ababab"
    ensures StrPadStart("7", 3, "0") == "007"
    ensures StrPadEnd("7", 3, "0") == "700"
    ensures IntToString(0) == "0" && IntToString(-42) == "-42"
    ensures BoolToString(true) == "true" && BoolToString(false) == "false"
    ensures |s| == 0 ==> StrCharAt(s, 0) == ""
  {
    assert IntPow(x, 2) == x * IntPow(x, 1);
    assert IntPow(x, 1) == x * IntPow(x, 0);
    assert SeqReverse([1, 2, 3]) == SeqReverse([2, 3]) + [1];
    assert SeqReverse([2, 3]) == SeqReverse([3]) + [2];
    assert SeqReverse([3]) == SeqReverse([]) + [3];
    assert StrRepeat("ab", 3) == "ab" + StrRepeat("ab", 2);
    assert StrRepeat("ab", 2) == "ab" + StrRepeat("ab", 1);
    assert StrRepeat("ab", 1) == "ab" + StrRepeat("ab", 0);
    assert StrFillTo("0", 2) == "0" + StrFillTo("0", 1);
    assert NatToString(42) == NatToString(4) + DigitToString(2);
  }
}
