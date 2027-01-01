import { expect, test } from "bun:test"
import { captureShape } from "../src/verify/auto-proof/float-regexp-shape"
import { concreteMatch } from "../src/verify/auto-proof/float-regexp-match"
import { runAutoProofs } from "../src/verify/auto-proof"

test("must and may capture sets compose through choices, assertions, and repetition", () => {
  const shapes: readonly [RegExp, number[], number[]][] = [
    [/((x)|(y))+(z)?/, [1], [1, 2, 3, 4]],
    [/(?!a(b))(?=(.))(.)/, [2, 3], [2, 3]],
    [/(?<=(a))(?<!(b))c/, [1], [1]],
    [/(a){0}(b){1,3}((c)?){0,2}/, [2], [2, 3, 4]],
    [/(?:(a)|(b(c)))(d)?/, [], [1, 2, 3, 4]],
    [/(\()([()\\])(?:\x29)(a)\3/, [1, 2, 3], [1, 2, 3]],
    [/(?<label>[\p{Alphabetic}]+)(?<tail>\d+)?/u, [1], [1, 2]],
  ]
  const samples = ["", "a", "aa", "a(c)", "(()aa", "abab", "ac", "abc", "b", "bbc", "bc", "xxz", "xyz", "α", "α1", "A", "1"]
  for (const [re, must, may] of shapes) {
    const shape = captureShape(re.source, re.flags)!
    expect([...shape.required].sort()).toEqual(must)
    expect([...shape.possible].sort()).toEqual(may)
    let matches = 0
    for (const text of samples) {
      const matched = re.exec(text)
      if (!matched) continue
      matches++
      expect(matched.length).toBe(shape.groups + 1)
      for (let i = 1; i < matched.length; i++) {
        if (shape.required.has(i)) expect(matched[i]).toBeDefined()
        if (!shape.possible.has(i)) expect(matched[i]).toBeUndefined()
      }
    }
    expect(matches).toBeGreaterThan(0)
  }
  expect(captureShape("[", "u")).toBeUndefined()
  expect(captureShape("(a)", "uv")).toBeUndefined()
})

test("names and UTF-16 offsets retain their own slots across unsuccessful alternatives", () => {
  const re = /(?<first>😀)?(?<word>[a-z]+)|(\d+)/d
  const shape = captureShape(re.source, re.flags)!
  expect([...shape.names]).toEqual([
    ["first", [1]],
    ["word", [2]],
  ])
  for (const text of ["!😀ab", "33", "😀", "x", "x1"]) {
    const ref = re.exec(text)
    expect(concreteMatch(text, re.source, re.flags)).toEqual(ref ? { index: ref.index, fields: Array.from(ref), indices: Array.from(ref.indices!) } : null)
  }
})

test("a required named capture and its index tuple are present, omitted slots stay undefined", async () => {
  const code = String.raw`export function read(input:string){
  const hit=/(?<name>[a-z]+)(?!(x))(z){0}/d.exec(input)
  if(!hit)return ""
  const required=hit[1]!
  const offset=hit.indices![1]![0]
  const first=hit.groups!.name!
  const absent=hit[2]!
  const zero=hit[3]!
  return required+first+offset+absent+zero
 }`
  const result = await runAutoProofs([{ path: "src/fields.ts", code }])
  const checks = result.findings.filter((f) => f.code === "ts/unsafe-non-null-assertion")
  expect(checks.map((f) => f.location)).toEqual(["src/fields.ts:7", "src/fields.ts:8"])
})

test("Unicode atoms consume code points and keep UTF-16 match positions", () => {
  const patterns = [
    /[\w\p{L}\p{N}]/u,
    /\p{M}/u,
    /[\p{Script=Han}]/u,
    /[\p{Script=Latin}]/u,
    /^(.)(.)$/du,
    /\b(\w+)\b/diu,
    /^(.)$/dmu,
    /^(.+)$/dmsu,
    /(\ud83d\ude00)(.?)$/du,
    /[\ud800-\udfff]/du,
    /\u{1F600}/u,
  ]
  const inputs = ["", "x", " ", "e\u0301", "é", "1", "😀😀", "xKſ", "𠀋", "😶\n𠀋", "😀x", "\ud83d", "\ude00", "a\r\nb", "\u2028𐐀\u2029"]
  for (const re of patterns)
    for (const input of inputs) {
      const ref = re.exec(input)
      expect(concreteMatch(input, re.source, re.flags)).toEqual(
        ref ? { index: ref.index, fields: Array.from(ref), ...(ref.indices ? { indices: Array.from(ref.indices) } : {}) } : null
      )
    }
})
