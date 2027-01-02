// ECMAScript OrdinaryOwnPropertyKeys. An array index has at most ten ASCII
// digits. 2^32 - 1 is the common rank of all non-index strings, whose order
// is the creation order, including after deletion and recreation.
const decimalSteps = Array.from(
  { length: 10 },
  (_, i) => `
    var d${i} := if ${i} < |s| then (s[${i}] as int) - 48 else 0;
    var n${i + 1} := if ${i} >= |s| then n${i} else if n${i} < 0 || d${i} < 0 || d${i} > 9 then -1 else n${i} * 10 + d${i};`
).join("")

export const RECORD_KEY_PRELUDE = {
  SpKeyRank: {
    deps: [],
    code: `function SpKeyRank(s: string): int {
    if |s| == 0 || |s| > 10 || (|s| > 1 && s[0] == '0') then 4294967295 else
    var n0 := 0;${decimalSteps}
    if n10 < 0 || n10 >= 4294967295 then 4294967295 else n10
  }`,
  },
  SpKeySnapshot: {
    deps: ["SpKeyRank"],
    code: `ghost predicate SpKeySnapshot<T>(data: map<string,T>, keys: seq<string>) {
    |keys| == |data| &&
    (forall k: string :: (k in keys) <==> (k in data)) &&
    (forall i: int :: 0 <= i < |keys| ==> keys[i] in data) &&
    (forall i, j: int :: 0 <= i < j < |keys| ==> keys[i] != keys[j] && SpKeyRank(keys[i]) <= SpKeyRank(keys[j]))
  }`,
  },
  SpObjectKeys: {
    deps: [],
    code: "function SpObjectKeys<T>(data: map<string,T>, keys: seq<string>): seq<string> { keys }",
  },
  SpLiteralKeys: {
    deps: [],
    code: "function SpLiteralKeys(keys: seq<string>): seq<string> { keys }",
  },
  SpFromEntries: {
    deps: [],
    code: "function SpFromEntries<T>(entries: map<string,T>): map<string,T> { entries }",
  },
  SpInsertKey: {
    deps: ["SpKeyRank"],
    code: `function SpInsertKey(keys: seq<string>, key: string): seq<string>
    ensures |SpInsertKey(keys, key)| == |keys| + (if key in keys then 0 else 1)
    decreases |keys|
  {
    if key in keys then keys
    else if |keys| == 0 || SpKeyRank(key) < SpKeyRank(keys[0]) then [key] + keys
    else [keys[0]] + SpInsertKey(keys[1..], key)
  }`,
  },
  SpDeleteKey: {
    deps: [],
    code: `function SpDeleteKey(keys: seq<string>, key: string): seq<string>
    decreases |keys|
  {
    if |keys| == 0 then keys else if key == keys[0] then keys[1..]
    else [keys[0]] + SpDeleteKey(keys[1..], key)
  }`,
  },
}
