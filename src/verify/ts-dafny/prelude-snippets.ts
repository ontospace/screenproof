import { JS_VALUE_PRELUDE } from "./js-value-model"
import { RECORD_KEY_PRELUDE } from "./record-key-model"
// Self-contained helpers for the TypeScript model. Bayleaf checks the emitted definitions with the module.
import { lowerCaseDefinition, upperCaseDefinition, UTF16_CASE_DECODER } from "./case-conversion"
import { NUMBER_ORDER_INFINITY, NUMBER_ORDER_UNIT, NUMBER_ORDER_NAN, numberOrderCode } from "./number-order"
import { NATIVE_FLOAT_PRELUDE } from "./native-float"
import { INTEGER_FLOAT_PRELUDE } from "./number-rounding"
import { UTF16_PRELUDE } from "./utf16-model"
// A safe integer has at most 16 decimal digits. Materialize their
// positions directly, so proving a concrete spelling does not depend
// on solver unfolding depth for the unbounded BigInt recursion.
const additionalDigits = String(Number.MAX_SAFE_INTEGER).length - 1
const leadingDigits = Array.from({ length: additionalDigits }, (_, i) => {
  const place = 10 ** (additionalDigits - i)
  return `(if magnitude >= ${place} then DigitToString(magnitude / ${place} % 10) else "") +`
}).join("\n    ")
export const PRELUDE_SNIPPETS: Readonly<Record<string, { readonly deps: readonly string[]; readonly code: string }>> = {
  ...JS_VALUE_PRELUDE,
  ...RECORD_KEY_PRELUDE,
  ...UTF16_PRELUDE,
  ...INTEGER_FLOAT_PRELUDE,
  ...NATIVE_FLOAT_PRELUDE,
  SpZeroRank: { deps: [], code: "function SpZeroRank(x:int):int { if x == -1 then 0 else x }" },
  MIN_SAFE_INT: {
    deps: [],
    code: "const MIN_SAFE_INT: int := -9007199254740991",
  },
  MAX_SAFE_INT: {
    deps: [],
    code: "const MAX_SAFE_INT: int := 9007199254740991",
  },
  IsSafeInt: {
    deps: ["MIN_SAFE_INT", "MAX_SAFE_INT"],
    code: "predicate IsSafeInt(x: int) { MIN_SAFE_INT <= x && x <= MAX_SAFE_INT }",
  },
  IsNat: {
    deps: [],
    code: "predicate IsNat(x: int) { x >= 0 }",
  },
  SpBigIntOfNumber: {
    deps: ["IsSafeInt"],
    code: "function SpBigIntOfNumber(x: int): int requires IsSafeInt(x) { x }",
  },
  SpNumberOfBigInt: {
    deps: ["IsSafeInt"],
    code: "function SpNumberOfBigInt(x: int): int requires IsSafeInt(x) { x }",
  },
  SpOrderMeasure: {
    deps: [],
    code: `function SpOrderMeasure(n: int): int
  requires n != ${NUMBER_ORDER_NAN} && -${NUMBER_ORDER_INFINITY} < n < ${NUMBER_ORDER_INFINITY}
  { n }`,
  },
  // Euclidean division rounds toward minus infinity, including fractions
  // in the interval (-1,0). The signed order reserves code -1 for -0.
  SpOrderFloor: {
    deps: [],
    code: `function SpOrderFloor(n: int, signedZero: bool): int {
    if n == ${NUMBER_ORDER_NAN} || n == ${NUMBER_ORDER_INFINITY} || n == -${NUMBER_ORDER_INFINITY} || (signedZero && n == -1) then n
    else (n / ${NUMBER_ORDER_UNIT}) * ${NUMBER_ORDER_UNIT}
  }`,
  },
  SpFloorQuotient: {
    deps: ["IsSafeInt"],
    code: "function SpFloorQuotient(a:int,b:int): int requires IsSafeInt(a) && IsSafeInt(b) && 0 < b { a / b }",
  },
  SpTruncFiniteOrder: {
    deps: ["SpUtf16OrderTrunc"],
    code: `function SpTruncFiniteOrder(n: int): int
  requires n != ${NUMBER_ORDER_NAN} && -${NUMBER_ORDER_INFINITY} < n < ${NUMBER_ORDER_INFINITY}
  { SpUtf16OrderTrunc(n) }`,
  },
  SpBigIntOfRank: {
    deps: ["IsSafeInt", "JsMod"],
    code: `function SpBigIntOfRank(r: int): (v: int)
  requires r != ${NUMBER_ORDER_NAN} && -${numberOrderCode(Number.MAX_SAFE_INTEGER)} <= r <= ${numberOrderCode(Number.MAX_SAFE_INTEGER)}
  requires JsMod(r, ${NUMBER_ORDER_UNIT}) == 0
  ensures IsSafeInt(v) && v * ${NUMBER_ORDER_UNIT} == r
  { JsIntDiv(r, ${NUMBER_ORDER_UNIT}) }`,
  },
  JsIntDiv: {
    deps: [],
    code: "function JsIntDiv(a: int, b: int): int requires b != 0 { var q := (if a < 0 then -a else a) / (if b < 0 then -b else b); if (a < 0) != (b < 0) then -q else q }",
  },
  JsMod: {
    deps: ["JsIntDiv"],
    code: "function JsMod(a: int, b: int): int requires b != 0 { a - JsIntDiv(a, b) * b }",
  },
  MathRound: {
    deps: [],
    code: "function MathRound(x: real): int { (x + 0.5).Floor }",
  },
  MathSign: {
    deps: [],
    code: "function MathSign(x: int): int ensures MathSign(x) == -1 || MathSign(x) == 0 || MathSign(x) == 1 { if x > 0 then 1 else if x < 0 then -1 else 0 }",
  },
  MathSignReal: {
    deps: [],
    code: "function MathSignReal(x: real): int ensures MathSignReal(x) == -1 || MathSignReal(x) == 0 || MathSignReal(x) == 1 { if x > 0.0 then 1 else if x < 0.0 then -1 else 0 }",
  },
  IntPow: {
    deps: [],
    code: "function IntPow(base: int, exp: int): int requires exp >= 0 decreases exp { if exp == 0 then 1 else base * IntPow(base, exp - 1) }",
  },
  SeqTake: {
    deps: [],
    code: "function SeqTake<T>(s: seq<T>, n: int): seq<T> ensures |SeqTake(s, n)| <= |s| { if n <= 0 then [] else if n >= |s| then s else s[..n] }",
  },
  SeqDrop: {
    deps: [],
    code: "function SeqDrop<T>(s: seq<T>, n: int): seq<T> ensures |SeqDrop(s, n)| <= |s| { if n <= 0 then s else if n >= |s| then [] else s[n..] }",
  },
  SeqConcat: {
    deps: [],
    code: "function SeqConcat<T>(a: seq<T>, b: seq<T>): seq<T> ensures |SeqConcat(a, b)| == |a| + |b| { a + b }",
  },
  SeqReverse: {
    deps: [],
    code: "function SeqReverse<T>(s: seq<T>): seq<T> ensures |SeqReverse(s)| == |s| ensures forall i :: 0 <= i < |s| ==> SeqReverse(s)[i] == s[|s| - 1 - i] decreases |s| { if |s| == 0 then [] else SeqReverse(s[1..]) + [s[0]] }",
  },
  Option: {
    deps: [],
    code: "datatype Option<T> = None | Null | Some(value: T)",
  },
  Result: {
    deps: [],
    code: "datatype Result<T, E> = Ok(value: T) | Err(error: E)",
  },
  OptionGetOr: {
    deps: ["Option"],
    code: "function OptionGetOr<T>(o: Option<T>, fallback: T): T { if o.Some? then o.value else fallback }",
  },
  OptionIsSome: {
    deps: ["Option"],
    code: "predicate OptionIsSome<T>(o: Option<T>) { o.Some? }",
  },
  SpReadSlot: {
    deps: ["Option"],
    code: "function SpReadSlot<T>(slot: Option<Option<T>>): Option<T> { if slot.Some? then slot.value else None }",
  },
  SpReadSlots: {
    deps: ["SpReadSlot"],
    code: `function SpReadSlots<T>(items: seq<Option<Option<T>>>): seq<Option<T>>
    ensures |SpReadSlots(items)| == |items|
    ensures forall i :: 0 <= i < |items| ==> SpReadSlots(items)[i] == SpReadSlot(items[i])
  { seq(|items|, i requires 0 <= i < |items| => SpReadSlot(items[i])) }`,
  },
  SpWrapSlots: {
    deps: ["Option"],
    code: `function SpWrapSlots<T>(items: seq<T>): seq<Option<T>>
    ensures |SpWrapSlots(items)| == |items|
    ensures forall i :: 0 <= i < |items| ==> SpWrapSlots(items)[i] == Some(items[i])
  { seq(|items|, i requires 0 <= i < |items| => Some(items[i])) }`,
  },
  MapGet: {
    deps: ["Option"],
    code: "function MapGet<K, V>(m: map<K, V>, k: K): Option<V> ensures (k in m) ==> MapGet(m, k) == Some(m[k]) ensures (k !in m) ==> MapGet(m, k) == None { if k in m then Some(m[k]) else None }",
  },
  MapGetOption: {
    deps: ["Option"],
    code: "function MapGetOption<K, V>(m: map<K, Option<V>>, k: K): Option<V> { if k in m then m[k] else None }",
  },
  MapCopy: {
    deps: [],
    code: "function MapCopy<K, V>(m: map<K, V>): map<K, V> { m }",
  },
  SetCopy: {
    deps: [],
    code: "function SetCopy<T>(s: set<T>): set<T> { s }",
  },
  MathMin: {
    deps: [],
    code: "function MathMin(a: int, b: int): int { if a <= b then a else b }",
  },
  MathMax: {
    deps: [],
    code: "function MathMax(a: int, b: int): int { if a >= b then a else b }",
  },
  MathAbs: {
    deps: [],
    code: "function MathAbs(a: int): int { if a < 0 then -a else a }",
  },
  MathClamp: {
    deps: [],
    code: "function MathClamp(x: int, lo: int, hi: int): int requires lo <= hi ensures lo <= MathClamp(x, lo, hi) && MathClamp(x, lo, hi) <= hi { if x < lo then lo else if x > hi then hi else x }",
  },
  MathFloor: {
    deps: [],
    code: "function MathFloor(x: real): int { x.Floor }",
  },
  MathCeil: {
    deps: [],
    code: "function MathCeil(x: real): int { -((-x).Floor) }",
  },
  MathTrunc: {
    deps: [],
    code: "function MathTrunc(x: real): int { if x >= 0.0 then x.Floor else -((-x).Floor) }",
  },
  SeqClampIndex: {
    deps: [],
    code: "function SeqClampIndex(len: int, idx: int): int requires len >= 0 ensures 0 <= SeqClampIndex(len, idx) && SeqClampIndex(len, idx) <= len { var raw := if idx < 0 then len + idx else idx; if raw < 0 then 0 else if raw > len then len else raw }",
  },
  SeqSlice: {
    deps: ["SeqClampIndex"],
    code: "function SeqSlice<T>(s: seq<T>, start: int, end: int): seq<T> ensures |SeqSlice(s, start, end)| <= |s| { var lo := SeqClampIndex(|s|, start); var hi := SeqClampIndex(|s|, end); if lo >= hi then [] else s[lo..hi] }",
  },
  SeqAt: {
    deps: ["Option"],
    code: "function SeqAt<T>(s: seq<T>, i: int): Option<T> { var j := if i < 0 then |s| + i else i; if 0 <= j && j < |s| then Some(s[j]) else None }",
  },
  SeqAtOption: {
    deps: ["Option"],
    code: "function SeqAtOption<T>(s: seq<Option<T>>, i: int): Option<T> { var j := if i < 0 then |s| + i else i; if 0 <= j && j < |s| then s[j] else None }",
  },
  SeqCopy: {
    deps: [],
    code: "function SeqCopy<T>(s: seq<T>): seq<T> { s }",
  },
  SeqAppendJs: {
    deps: [],
    code: "function SeqAppendJs<T>(s: seq<T>, more: seq<T>): seq<T> { s + more }",
  },
  SeqIncludes: {
    deps: [],
    code: "predicate SeqIncludes<T(==)>(s: seq<T>, x: T) { x in s }",
  },
  SeqIncludesFrom: {
    deps: ["SeqClampIndex"],
    code: "predicate SeqIncludesFrom<T(==)>(s: seq<T>, x: T, from: int) { x in s[SeqClampIndex(|s|, from)..] }",
  },
  SeqIndexOfFrom: {
    deps: [],
    code: "function SeqIndexOfFrom<T(==)>(s: seq<T>, x: T, from: nat): int requires from <= |s| ensures SeqIndexOfFrom(s, x, from) == -1 || (from <= SeqIndexOfFrom(s, x, from) && SeqIndexOfFrom(s, x, from) < |s|) ensures SeqIndexOfFrom(s, x, from) >= 0 ==> s[SeqIndexOfFrom(s, x, from)] == x ensures SeqIndexOfFrom(s, x, from) == -1 ==> !(x in s[from..]) decreases |s| - from { if from == |s| then -1 else if s[from] == x then from else SeqIndexOfFrom(s, x, from + 1) }",
  },
  SeqIndexOf: {
    deps: ["SeqIndexOfFrom"],
    code: "function SeqIndexOf<T(==)>(s: seq<T>, x: T): int ensures SeqIndexOf(s, x) == -1 || (0 <= SeqIndexOf(s, x) && SeqIndexOf(s, x) < |s|) ensures SeqIndexOf(s, x) >= 0 ==> s[SeqIndexOf(s, x)] == x ensures SeqIndexOf(s, x) == -1 ==> !(x in s) { assert s[0..] == s; SeqIndexOfFrom(s, x, 0) }",
  },
  SeqIndexOfClamp: {
    deps: ["SeqClampIndex", "SeqIndexOfFrom"],
    code: "function SeqIndexOfClamp<T(==)>(s: seq<T>, x: T, from: int): int ensures SeqIndexOfClamp(s, x, from) == -1 || (0 <= SeqIndexOfClamp(s, x, from) && SeqIndexOfClamp(s, x, from) < |s|) ensures SeqIndexOfClamp(s, x, from) >= 0 ==> s[SeqIndexOfClamp(s, x, from)] == x { var start := SeqClampIndex(|s|, from); SeqIndexOfFrom(s, x, start) }",
  },
  SeqLastIndexOfAt: {
    deps: [],
    code: "function SeqLastIndexOfAt<T(==)>(s: seq<T>, x: T, idx: int): int requires idx < |s| ensures SeqLastIndexOfAt(s, x, idx) == -1 || (0 <= SeqLastIndexOfAt(s, x, idx) && SeqLastIndexOfAt(s, x, idx) <= idx) ensures SeqLastIndexOfAt(s, x, idx) >= 0 ==> s[SeqLastIndexOfAt(s, x, idx)] == x decreases if idx < 0 then 0 else idx + 1 { if idx < 0 then -1 else if s[idx] == x then idx else SeqLastIndexOfAt(s, x, idx - 1) }",
  },
  SeqLastIndexOf: {
    deps: ["SeqLastIndexOfAt"],
    code: "function SeqLastIndexOf<T(==)>(s: seq<T>, x: T): int ensures SeqLastIndexOf(s, x) == -1 || (0 <= SeqLastIndexOf(s, x) && SeqLastIndexOf(s, x) < |s|) { SeqLastIndexOfAt(s, x, |s| - 1) }",
  },
  SeqLastIndexOfClamp: {
    deps: ["SeqLastIndexOfAt"],
    code: "function SeqLastIndexOfClamp<T(==)>(s: seq<T>, x: T, from: int): int { var j := if from < 0 then |s| + from else from; SeqLastIndexOfAt(s, x, if j < |s| then j else |s| - 1) }",
  },
  StrStartsWith: {
    deps: [],
    code: "predicate StrStartsWith(s: string, prefix: string) { |prefix| <= |s| && s[..|prefix|] == prefix }",
  },
  StrStartsWithAt: {
    deps: ["StrSearchClamp", "StrSearchMatch"],
    code: "function StrStartsWithAt(s: string, prefix: string, pos: int): bool { StrSearchMatch(s, prefix, StrSearchClamp(s, pos)) }",
  },
  StrEndsWith: {
    deps: [],
    code: "predicate StrEndsWith(s: string, suffix: string) { |suffix| <= |s| && s[|s| - |suffix|..] == suffix }",
  },
  StrEndsWithAt: {
    deps: ["StrSearchClamp", "StrSearchMatch"],
    code: "function StrEndsWithAt(s: string, suffix: string, endPos: int): bool { StrSearchMatch(s, suffix, StrSearchClamp(s, endPos) - |suffix|) }",
  },
  StrIndexOfFrom: {
    deps: ["StrSearchMatch"],
    code: `function StrIndexOfFrom(s: string, sub: string, from: nat): (found: int)
  requires from <= |s|
  ensures found == -1 || (from <= found && found + |sub| <= |s|)
  ensures found >= 0 ==> StrSearchMatch(s, sub, found)
  ensures forall j :: from <= j && StrSearchMatch(s, sub, j) ==> from <= found <= j
  decreases |s| - from
  { if |sub| == 0 then from else if from + |sub| > |s| then -1 else if StrSearchMatch(s, sub, from) then from else StrIndexOfFrom(s, sub, from + 1) }`,
  },
  StrIndexOf: {
    deps: ["StrIndexOfFrom"],
    code: `function StrIndexOf(s: string, sub: string): (found: int)
  ensures found == -1 || (0 <= found && found + |sub| <= |s|)
  ensures found >= 0 ==> StrSearchMatch(s, sub, found)
  ensures forall j :: StrSearchMatch(s, sub, j) ==> 0 <= found <= j
  ensures |sub| == 1 ==> forall j :: 0 <= j < |s| && s[j] == sub[0] ==> 0 <= found <= j
  { var pos := StrIndexOfFrom(s, sub, 0);
    assert |sub| == 1 ==> forall j :: 0 <= j < |s| && s[j] == sub[0] ==> StrSearchMatch(s, sub, j);
    pos }`,
  },
  StrIndexOfClamp: {
    deps: ["StrIndexOfFrom", "StrSearchClamp"],
    code: `function StrIndexOfClamp(s: string, sub: string, from: int): (found: int)
  ensures found == -1 || (StrSearchClamp(s, from) <= found && found + |sub| <= |s|)
  ensures found >= 0 ==> StrSearchMatch(s, sub, found)
  ensures forall j :: StrSearchClamp(s, from) <= j && StrSearchMatch(s, sub, j) ==> StrSearchClamp(s, from) <= found <= j
  { StrIndexOfFrom(s, sub, StrSearchClamp(s, from)) }`,
  },
  StrIncludes: {
    deps: ["StrIndexOf"],
    code: "predicate StrIncludes(s: string, sub: string) { StrIndexOf(s, sub) >= 0 }",
  },
  IsWsChar: {
    deps: [],
    code: "predicate IsWsChar(c: char) { var code := c as int; c == ' ' || c == '\\t' || c == '\\n' || c == '\\r' || code == 11 || code == 12 || code == 160 || code == 5760 || (8192 <= code && code <= 8202) || code == 8232 || code == 8233 || code == 8239 || code == 8287 || code == 12288 || code == 65279 }",
  },
  StrTrimLeft: {
    deps: ["IsWsChar"],
    code: 'function StrTrimLeft(s: string): string ensures |StrTrimLeft(s)| <= |s| decreases |s| { if |s| == 0 then "" else if IsWsChar(s[0]) then StrTrimLeft(s[1..]) else s }',
  },
  StrTrimRight: {
    deps: ["IsWsChar"],
    code: 'function StrTrimRight(s: string): string ensures |StrTrimRight(s)| <= |s| decreases |s| { if |s| == 0 then "" else if IsWsChar(s[|s| - 1]) then StrTrimRight(s[..|s| - 1]) else s }',
  },
  StrTrim: {
    deps: ["StrTrimLeft", "StrTrimRight"],
    code: "function StrTrim(s: string): string ensures |StrTrim(s)| <= |s| { StrTrimRight(StrTrimLeft(s)) }",
  },
  StrSlice: {
    deps: ["SeqSlice"],
    code: "function StrSlice(s: string, start: int, end: int): string ensures |StrSlice(s, start, end)| <= |s| { SeqSlice(s, start, end) }",
  },
  StrSubstring: {
    deps: [],
    code: "function StrSubstring(s: string, start: int, end: int): string ensures |StrSubstring(s, start, end)| <= |s| { var a := if start < 0 then 0 else if start > |s| then |s| else start; var b := if end < 0 then 0 else if end > |s| then |s| else end; var lo := if a <= b then a else b; var hi := if a <= b then b else a; if hi == lo + 1 then [s[lo]] else s[lo..hi] }",
  },
  StrCharAt: {
    deps: [],
    code: 'function StrCharAt(s: string, i: int): string ensures |StrCharAt(s, i)| <= 1 ensures (0 <= i && i < |s|) ==> |StrCharAt(s, i)| == 1 && StrCharAt(s, i) == s[i..i + 1] ensures (i < 0 || i >= |s|) ==> StrCharAt(s, i) == "" { if 0 <= i && i < |s| then s[i..i + 1] else "" }',
  },
  StrRepeat: {
    deps: [],
    code: 'function StrRepeat(s: string, n: int): string requires n >= 0 && |s| * n <= 9007199254740991 ensures |StrRepeat(s, n)| == |s| * n decreases n { if n == 0 then "" else s + StrRepeat(s, n - 1) }',
  },
  StrFillTo: {
    deps: [],
    code: 'function StrFillTo(fill: string, len: nat): string requires |fill| > 0 ensures |StrFillTo(fill, len)| == len decreases len { if len == 0 then "" else if len <= |fill| then fill[..len] else fill + StrFillTo(fill, len - |fill|) }',
  },
  StrPadStart: {
    deps: ["StrFillTo"],
    code: "function StrPadStart(s: string, targetLen: int, fill: string): string ensures targetLen <= |s| ==> StrPadStart(s, targetLen, fill) == s ensures |fill| == 0 ==> StrPadStart(s, targetLen, fill) == s ensures |fill| > 0 && targetLen > |s| ==> |StrPadStart(s, targetLen, fill)| == targetLen { if targetLen <= |s| || |fill| == 0 then s else StrFillTo(fill, targetLen - |s|) + s }",
  },
  StrPadEnd: {
    deps: ["StrFillTo"],
    code: "function StrPadEnd(s: string, targetLen: int, fill: string): string ensures targetLen <= |s| ==> StrPadEnd(s, targetLen, fill) == s ensures |fill| == 0 ==> StrPadEnd(s, targetLen, fill) == s ensures |fill| > 0 && targetLen > |s| ==> |StrPadEnd(s, targetLen, fill)| == targetLen { if targetLen <= |s| || |fill| == 0 then s else s + StrFillTo(fill, targetLen - |s|) }",
  },
  DigitToString: {
    deps: [],
    code: "function DigitToString(d: nat): string requires d < 10 ensures |DigitToString(d)| == 1 { [(48 + d) as char] }",
  },
  NatToString: {
    deps: ["DigitToString"],
    code: "function NatToString(n: nat): string ensures |NatToString(n)| >= 1 decreases n { if n < 10 then DigitToString(n) else NatToString(n / 10) + DigitToString(n % 10) }",
  },
  IntToString: {
    deps: ["NatToString"],
    code: 'function IntToString(n: int): string ensures |IntToString(n)| >= 1 { if n < 0 then "-" + NatToString(-n) else NatToString(n) }',
  },
  SpSafeIntegerText: {
    deps: ["DigitToString", "IsSafeInt"],
    code: `function SpSafeIntegerText(n:int): (s:string)
  requires IsSafeInt(n)
  ensures 1 <= |s| <= 17
  ensures (|s| == 1) <==> 0 <= n < 10
  {
    var magnitude := if n < 0 then -n else n;
    (if n < 0 then "-" else "") +
    ${leadingDigits}
    DigitToString(magnitude % 10)
  }`,
  },
  // ECMAScript spells both zeros "0". Only digits 0..9 take one code
  // unit. The caller passes an arbitrary table for the other finite
  // spellings. The fallback totalizes partial or malformed tables.
  SpNumberText: {
    deps: ["SpSafeIntegerText"],
    code: `function SpNumberText(n:int, spellings:map<int,string>): (s:string)
  ensures |s| >= 1
  ensures (|s| == 1) <==> 0 <= n < ${10n * NUMBER_ORDER_UNIT} && n % ${NUMBER_ORDER_UNIT} == 0
  {
    if n == ${NUMBER_ORDER_NAN} then "NaN"
    else if n == ${NUMBER_ORDER_INFINITY} then "Infinity"
    else if n == -${NUMBER_ORDER_INFINITY} then "-Infinity"
    else if n % ${NUMBER_ORDER_UNIT} == 0 && IsSafeInt(n / ${NUMBER_ORDER_UNIT}) then SpSafeIntegerText(n / ${NUMBER_ORDER_UNIT})
    else if n in spellings && 2 <= |spellings[n]| <= MAX_SAFE_INT then spellings[n]
    else ".."
  }`,
  },
  BoolToString: {
    deps: [],
    code: 'function BoolToString(b: bool): string { if b then "true" else "false" }',
  },
  StrJoin: {
    deps: [],
    code: `function StrJoin(parts: seq<string>, sep: string): string
    ensures |parts| == 1 ==> StrJoin(parts, sep) == parts[0]
    decreases |parts|
  {
    if |parts| == 0 then "" else if |parts| == 1 then parts[0]
    else parts[0] + sep + parts[1] + (if |parts| == 2 then "" else sep + StrJoin(parts[2..], sep))
  }`,
  },
  SpJoinItem: {
    deps: ["Option"],
    code: 'function SpJoinItem(part: Option<string>): string { if part.Some? then part.value else "" }',
  },
  SpJoinSeparator: {
    deps: ["Option"],
    code: 'function SpJoinSeparator(s: Option<string>): string { if s.Some? then s.value else if s.Null? then "null" else "," }',
  },
  StrJoinSlots: {
    deps: ["SpJoinItem"],
    // Expose two slots per unfolding. Empty payloads still contribute a
    // separator, including at the boundary of the remaining suffix.
    code: `function StrJoinSlots(parts: seq<Option<string>>, sep: string): string
    ensures |parts| == 1 ==> StrJoinSlots(parts, sep) == SpJoinItem(parts[0])
    decreases |parts|
  {
    if |parts| == 0 then "" else if |parts| == 1 then SpJoinItem(parts[0])
    else SpJoinItem(parts[0]) + sep + SpJoinItem(parts[1]) + (if |parts| == 2 then "" else sep + StrJoinSlots(parts[2..], sep))
  }`,
  },
  StrSplitNonEmpty: {
    deps: ["StrIndexOf"],
    code: "function StrSplitNonEmpty(s: string, sep: string): seq<string> requires |sep| > 0 ensures |StrSplitNonEmpty(s, sep)| >= 1 decreases |s| { var idx := StrIndexOf(s, sep); if idx < 0 then [s] else [s[..idx]] + StrSplitNonEmpty(s[idx + |sep|..], sep) }",
  },
  StrSplitChars: {
    deps: [],
    code: "function StrSplitChars(s: string): seq<string> ensures |StrSplitChars(s)| == |s| decreases |s| { if |s| == 0 then [] else [s[..1]] + StrSplitChars(s[1..]) }",
  },
  StrSplit: {
    deps: ["StrSplitNonEmpty", "StrSplitChars"],
    code: "function StrSplit(s: string, sep: string): seq<string> { if |sep| == 0 then StrSplitChars(s) else StrSplitNonEmpty(s, sep) }",
  },
  StrSplitMaybe: {
    deps: ["StrSplit", "Option"],
    code: 'function StrSplitMaybe(s: string, sep: Option<string>): seq<string> { if sep.None? then [s] else StrSplit(s, if sep.Some? then sep.value else "null") }',
  },
  StrToLower: {
    deps: ["StrCodeUnits"],
    get code() {
      return lowerCaseDefinition()
    },
  },
  StrToUpper: {
    deps: ["StrCodeUnits"],
    get code() {
      return upperCaseDefinition()
    },
  },
  StrCodeUnits: {
    deps: [],
    code: UTF16_CASE_DECODER,
  },
}
