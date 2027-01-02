import type { IrType } from "./types"
import { UTF16_FLOAT_PRELUDE } from "./utf16-fp"
import { NUMBER_ORDER_INFINITY, NUMBER_ORDER_NAN, NUMBER_ORDER_UNIT } from "./number-order"

export const UTF16_NUMBER: IrType = { kind: "named", name: "SpUtf16Number" }
const INT: IrType = { kind: "prim", name: "int" }
const BOOL: IrType = { kind: "prim", name: "bool" }
const STRING: IrType = { kind: "prim", name: "string" }
const MAYBE_STRING: IrType = { kind: "option", inner: STRING, absence: "undefined" }

export const UTF16_RETURN_TYPES: Readonly<Record<string, IrType>> = {
  SpUtf16IndexInput: INT,
  SpUtf16Index: MAYBE_STRING,
  SpUtf16At: MAYBE_STRING,
  SpUtf16CharCodeAt: UTF16_NUMBER,
  SpUtf16CodePointAt: { kind: "option", inner: INT, absence: "undefined" },
  SpUtf16NumberFromInt: UTF16_NUMBER,
  SpUtf16NumberNaN: UTF16_NUMBER,
  SpUtf16Exact: INT,
  SpUtf16ExactReal: { kind: "prim", name: "real" },
  SpUtf16ExactString: STRING,
  SpUtf16StringEq: BOOL,
  SpUtf16StringOrder: BOOL,
  SpUtf16MaybeStringEq: BOOL,
  SpUtf16NumberIsFinite: BOOL,
  SpUtf16NumberIsTruthy: BOOL,
  SpUtf16NumberEq: BOOL,
  SpUtf16NumberLt: BOOL,
  SpUtf16NumberLe: BOOL,
  SpUtf16NumberAdd: UTF16_NUMBER,
  SpUtf16NumberSub: UTF16_NUMBER,
  SpUtf16IndexFromNumber: INT,
  SpUtf16LastPosFromNumber: INT,
  SpUtf16KeyFromNumber: INT,
  SpUtf16FromCodeNumber: STRING,
  SpUtf16FromCharCode: STRING,
  SpUtf16Iterator: { kind: "seq", elem: STRING },
  StrLastIndexOf: INT,
  StrLastIndexOfClamp: INT,
  StrCharAt: STRING,
  StrStartsWithAt: BOOL,
  StrEndsWithAt: BOOL,
  StrSlice: STRING,
  StrIndexOf: INT,
  StrIndexOfClamp: INT,
}

export const UTF16_PRELUDE: Readonly<Record<string, { readonly deps: readonly string[]; readonly code: string }>> = {
  ...UTF16_FLOAT_PRELUDE,
  SpUtf16IndexInput: {
    deps: [],
    code: "function SpUtf16IndexInput(i: int): int { i }",
  },
  SpUtf16OrderTrunc: {
    deps: [],
    code: `function SpUtf16OrderTrunc(n: int): int { if n < 0 then -((-n) / ${NUMBER_ORDER_UNIT}) else n / ${NUMBER_ORDER_UNIT} }`,
  },
  SpUtf16OrderKey: {
    deps: [],
    code: `function SpUtf16OrderKey(n: int): int {
  if n == ${NUMBER_ORDER_NAN} || n == ${NUMBER_ORDER_INFINITY} || n == -${NUMBER_ORDER_INFINITY} || n % ${NUMBER_ORDER_UNIT} != 0 then -1
  else n / ${NUMBER_ORDER_UNIT}
}`,
  },
  SpUtf16OrderPosition: {
    deps: ["SpUtf16OrderTrunc"],
    code: `function SpUtf16OrderPosition(n: int, len: int, infinityOutside: bool, nanAtEnd: bool): int {
  if n == ${NUMBER_ORDER_NAN} then (if nanAtEnd then len else 0)
  else if n == ${NUMBER_ORDER_INFINITY} then len
  else if n == -${NUMBER_ORDER_INFINITY} then (if infinityOutside then len else 0)
  else SpUtf16OrderTrunc(n)
}`,
  },
  SpUtf16OrderCharCode: {
    deps: ["SpUtf16OrderTrunc"],
    code: `function SpUtf16OrderCharCode(n: int): int {
  if n == ${NUMBER_ORDER_NAN} || n == ${NUMBER_ORDER_INFINITY} || n == -${NUMBER_ORDER_INFINITY} then 0 else SpUtf16OrderTrunc(n)
}`,
  },
  SpUtf16Index: {
    deps: ["Option", "StrCharAt"],
    code: `function SpUtf16Index(s: string, i: int): (unit: Option<string>)
  ensures 0 <= i < |s| ==> unit == Some(s[i..i + 1])
  ensures i < 0 || |s| <= i ==> unit == None
  { if 0 <= i < |s| then Some(StrCharAt(s, i)) else None }`,
  },
  SpUtf16At: {
    deps: ["SpUtf16Index"],
    code: `function SpUtf16At(s: string, i: int): (unit: Option<string>)
  ensures 0 <= i < |s| ==> unit == Some(s[i..i + 1])
  ensures -|s| <= i < 0 ==> unit == Some(s[|s| + i..|s| + i + 1])
  ensures i < -|s| || |s| <= i ==> unit == None
  { SpUtf16Index(s, if i < 0 then |s| + i else i) }`,
  },
  SpUtf16Number: {
    deps: [],
    code: "datatype SpUtf16Number = SpUtf16NaN | SpUtf16Int(utf16Value: int)",
  },
  SpUtf16NumberRank: {
    deps: ["SpUtf16Number"],
    code: `function SpUtf16NumberRank(n: SpUtf16Number): int { if n.SpUtf16Int? then n.utf16Value * ${NUMBER_ORDER_UNIT} else ${NUMBER_ORDER_NAN} }`,
  },
  SpUtf16CharCodeAt: {
    deps: ["SpUtf16Number"],
    code: `function SpUtf16CharCodeAt(s: string, i: int): (n: SpUtf16Number)
  ensures 0 <= i < |s| ==> n == SpUtf16Int(s[i] as int)
  ensures i < 0 || |s| <= i ==> n == SpUtf16NaN
  ensures n.SpUtf16Int? ==> 0 <= n.utf16Value < 65536
  { if 0 <= i < |s| then SpUtf16Int(s[i] as int) else SpUtf16NaN }`,
  },
  SpUtf16Width: {
    deps: [],
    code: `function SpUtf16Width(s: string, i: int): (width: int)
  requires 0 <= i < |s|
  ensures 1 <= width <= 2 && i + width <= |s|
  { if i + 1 < |s| && 55296 <= (s[i] as int) < 56320 && 56320 <= (s[i + 1] as int) < 57344 then 2 else 1 }`,
  },
  SpUtf16CodePointAt: {
    deps: ["Option", "SpUtf16Width"],
    code: `function SpUtf16CodePointAt(s: string, i: int): Option<int> {
  if 0 <= i < |s| then
    var first := s[i] as int;
    if SpUtf16Width(s, i) == 2 then Some(65536 + (first - 55296) * 1024 + (s[i + 1] as int) - 56320)
    else Some(first)
  else None
}`,
  },
  SpUtf16Exact: {
    deps: ["SpUtf16Number"],
    code: "function SpUtf16Exact(n: SpUtf16Number): int requires n.SpUtf16Int? { n.utf16Value }",
  },
  SpUtf16ExactReal: {
    deps: ["SpUtf16Number"],
    code: "function SpUtf16ExactReal(n: SpUtf16Number): real requires n.SpUtf16Int? { n.utf16Value as real }",
  },
  SpUtf16ExactString: {
    deps: ["Option"],
    code: "function SpUtf16ExactString(s: Option<string>): string requires s.Some? { s.value }",
  },
  // Dafny sequence comparison is prefix order. JavaScript uses the first
  // differing unsigned code unit, or the shorter prefix if all units agree.
  SpUtf16Precedes: {
    deps: [],
    code: `predicate SpUtf16Precedes(a: string, b: string) {
  if |a| == 0 then |b| != 0
  else if |b| == 0 || a == b then false
  else if a[0] != b[0] then (a[0] as int) < (b[0] as int)
  else if |a| == 1 || |b| == 1 then |a| < |b|
  else (|a| < |b| && b[..|a|] == a) ||
    (exists k: int :: 1 <= k < |a| && k < |b| && a[..k] == b[..k] && (a[k] as int) < (b[k] as int))
}`,
  },
  SpUtf16StringOrder: {
    deps: ["Option", "SpUtf16Precedes"],
    code: `predicate SpUtf16StringOrder(a: Option<string>, b: Option<string>, reverse: bool, inclusive: bool)
  requires !a.Null? && !b.Null?
{
  a.Some? && b.Some? && (if a.value == b.value then inclusive
    else if reverse then SpUtf16Precedes(b.value,a.value) else SpUtf16Precedes(a.value,b.value))
}`,
  },
  SpUtf16StringEq: {
    deps: ["Option"],
    code: "predicate SpUtf16StringEq(s: Option<string>, expected: string) { s.Some? && s.value == expected }",
  },
  SpUtf16MaybeStringEq: {
    deps: ["Option"],
    code: `predicate SpUtf16MaybeStringEq(a: Option<string>, b: Option<string>, strict: bool) {
  if a.Some? && b.Some? then a.value == b.value
  else if a.Some? || b.Some? then false
  else !strict || a.None? == b.None?
}`,
  },
  SpUtf16NumberFromInt: {
    deps: ["SpUtf16Number"],
    code: "function SpUtf16NumberFromInt(i: int): SpUtf16Number { SpUtf16Int(i) }",
  },
  SpUtf16NumberNaN: {
    deps: ["SpUtf16Number"],
    code: "function SpUtf16NumberNaN(): SpUtf16Number { SpUtf16NaN }",
  },
  SpUtf16NumberIsFinite: {
    deps: ["SpUtf16Number"],
    code: "predicate SpUtf16NumberIsFinite(n: SpUtf16Number) { n.SpUtf16Int? }",
  },
  SpUtf16NumberIsTruthy: {
    deps: ["SpUtf16Number"],
    code: "predicate SpUtf16NumberIsTruthy(n: SpUtf16Number) { n.SpUtf16Int? && n.utf16Value != 0 }",
  },
  SpUtf16NumberEq: {
    deps: ["SpUtf16Number"],
    code: "predicate SpUtf16NumberEq(a: SpUtf16Number, b: SpUtf16Number) { a.SpUtf16Int? && b.SpUtf16Int? && a.utf16Value == b.utf16Value }",
  },
  SpUtf16NumberLt: {
    deps: ["SpUtf16Number"],
    code: "predicate SpUtf16NumberLt(a: SpUtf16Number, b: SpUtf16Number) { a.SpUtf16Int? && b.SpUtf16Int? && a.utf16Value < b.utf16Value }",
  },
  SpUtf16NumberLe: {
    deps: ["SpUtf16Number"],
    code: "predicate SpUtf16NumberLe(a: SpUtf16Number, b: SpUtf16Number) { a.SpUtf16Int? && b.SpUtf16Int? && a.utf16Value <= b.utf16Value }",
  },
  SpUtf16NumberAdd: {
    deps: ["SpUtf16Number", "IsSafeInt"],
    code: `function SpUtf16NumberAdd(a: SpUtf16Number, b: SpUtf16Number): SpUtf16Number
  requires a.SpUtf16Int? && b.SpUtf16Int? ==> IsSafeInt(a.utf16Value + b.utf16Value)
  { if a.SpUtf16Int? && b.SpUtf16Int? then SpUtf16Int(a.utf16Value + b.utf16Value) else SpUtf16NaN }`,
  },
  SpUtf16NumberSub: {
    deps: ["SpUtf16Number", "IsSafeInt"],
    code: `function SpUtf16NumberSub(a: SpUtf16Number, b: SpUtf16Number): SpUtf16Number
  requires a.SpUtf16Int? && b.SpUtf16Int? ==> IsSafeInt(a.utf16Value - b.utf16Value)
  { if a.SpUtf16Int? && b.SpUtf16Int? then SpUtf16Int(a.utf16Value - b.utf16Value) else SpUtf16NaN }`,
  },
  SpUtf16IndexFromNumber: {
    deps: ["SpUtf16Number"],
    code: "function SpUtf16IndexFromNumber(n: SpUtf16Number): int { if n.SpUtf16Int? then n.utf16Value else 0 }",
  },
  SpUtf16LastPosFromNumber: {
    deps: ["SpUtf16Number"],
    code: "function SpUtf16LastPosFromNumber(s: string, n: SpUtf16Number): int { if n.SpUtf16Int? then n.utf16Value else |s| }",
  },
  SpUtf16KeyFromNumber: {
    deps: ["SpUtf16Number"],
    code: "function SpUtf16KeyFromNumber(n: SpUtf16Number): int { if n.SpUtf16Int? then n.utf16Value else -1 }",
  },
  SpUtf16FromCharCode: {
    deps: [],
    code: `function SpUtf16FromCharCode(i: int): (s: string)
  ensures |s| == 1 && (s[0] as int) == i % 65536
  { [(i % 65536) as char] }`,
  },
  SpUtf16FromCodeNumber: {
    deps: ["SpUtf16FromCharCode", "SpUtf16IndexFromNumber"],
    code: `function SpUtf16FromCodeNumber(n: SpUtf16Number): (s: string)
  ensures |s| == 1
  { SpUtf16FromCharCode(SpUtf16IndexFromNumber(n)) }`,
  },
  SpUtf16Iterator: {
    deps: ["SpUtf16Width"],
    code: `function SpUtf16Iterator(s: string): seq<string> decreases |s| {
  if |s| == 0 then [] else
    var width := SpUtf16Width(s, 0);
    [s[..width]] + SpUtf16Iterator(s[width..])
}`,
  },
  StrSearchMatch: {
    deps: [],
    // Compare code units directly on short prefixes. This exposes overlapping
    // matches to the solver without relying on extensionality of nested slices.
    // The suffix equality handles arbitrary UTF-16 lengths.
    code: `predicate StrSearchMatch(s: string, needle: string, i: int) {
  0 <= i && i + |needle| <= |s|
  && (|needle| < 1 || s[i] == needle[0])
  && (|needle| < 2 || s[i + 1] == needle[1])
  && (|needle| < 3 || s[i + 2] == needle[2])
  && (|needle| < 4 || s[i + 3] == needle[3])
  && (|needle| <= 4 || s[i + 4..i + |needle|] == needle[4..])
}`,
  },
  StrSearchClamp: {
    deps: [],
    code: `function StrSearchClamp(s: string, position: int): (clamped: nat)
  ensures clamped <= |s|
  { if position < 0 then 0 else if position > |s| then |s| else position }`,
  },
  StrLastIndexOfAt: {
    deps: ["StrSearchMatch"],
    code: `function {:opaque} {:isolate_assertions} StrLastIndexOfAt(s: string, needle: string, start: int): (found: int)
  requires start <= |s|
  ensures found == -1 || (0 <= found <= start && found + |needle| <= |s|)
  ensures found >= 0 ==> StrSearchMatch(s, needle, found)
  ensures StrSearchMatch(s, needle, start) ==> found == start
  ensures forall j :: 0 <= j <= start && StrSearchMatch(s, needle, j) ==> j <= found
  decreases if start < 0 then 0 else start + 1
  { if start < 0 then -1 else if StrSearchMatch(s, needle, start) then start else StrLastIndexOfAt(s, needle, start - 1) }`,
  },
  StrLastIndexOf: {
    deps: ["StrLastIndexOfAt"],
    code: `function StrLastIndexOf(s: string, needle: string): (found: int)
  ensures found == -1 || (0 <= found && found + |needle| <= |s|)
  ensures found >= 0 ==> StrSearchMatch(s, needle, found)
  ensures forall j :: 0 <= j <= |s| && StrSearchMatch(s, needle, j) ==> j <= found
  { StrLastIndexOfAt(s, needle, |s| - |needle|) }`,
  },
  StrLastIndexOfClamp: {
    deps: ["StrSearchClamp", "StrLastIndexOfAt"],
    code: `function StrLastIndexOfClamp(s: string, needle: string, pos: int): (found: int)
  ensures found == -1 || (0 <= found <= StrSearchClamp(s, pos) && found + |needle| <= |s|)
  ensures found >= 0 ==> StrSearchMatch(s, needle, found)
  ensures forall j :: 0 <= j <= StrSearchClamp(s, pos) && StrSearchMatch(s, needle, j) ==> j <= found
  { var end := StrSearchClamp(s, pos);
    var start := if end > |s| - |needle| then |s| - |needle| else end;
    if start < 0 then -1 else if StrSearchMatch(s, needle, start) then start
    else if StrSearchMatch(s, needle, start - 1) then start - 1
    else StrLastIndexOfAt(s, needle, start - 2) }`,
  },
}
