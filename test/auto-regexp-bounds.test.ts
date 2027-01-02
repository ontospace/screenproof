import { expect, test } from "bun:test"
import { concreteMatch } from "../src/verify/auto-proof/float-regexp-match"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

test("bounded atoms and groups preserve alternatives, priority and UTF-16 captures", () => {
  const patterns = [
    /^([a-z]{2,3}(?:[-_][a-z\d]{1,8}){0,3})$/di,
    /^([a-z]{2,3})(?:-[A-Z][a-z]{3})?-(?:[A-Z]{2}|\d{3})$/d,
    /((?:ab|a){1,3})(b?)/d,
    /((?:a|ab){1,3}?)(b?)/d,
    /(a{0,3}?)(a{1,2})/d,
    /(a{0})(a{0,1})/d,
    /(a{2,3})?([bc]{1,3})/d,
    /((?:.{2}|b){0,2}?)(.)$/dsu,
    /(.{1,2})(.{1,2})/ds,
    /(?:(a)|b){2}/d,
    /(a){1,2}/d,
    /(a){2,}?(b*)/d,
    /((a(b)?){1,3})(b)?/d,
    /((a)|(b)){1,4}a/d,
    /(b)((?:(a)|b){1,3})(b)/d,
    /(?:(a)|((b)+)){2,}?(ab|ba)/d,
    /((?:(a)|(b)){1,2}){2,3}/d,
    /((?:.(.)){1,})$/dsu,
  ]
  for (const expression of patterns) {
    for (const text of [
      "abba",
      "baab",
      "baabbab",
      "aaaaba",
      "aa",
      "abb",
      "bab",
      "aba",
      "bbb",
      "aaba",
      "ababa",
      "ababaa",
      "",
      "a",
      "ab",
      "abab",
      "abaabc",
      "aaab",
      "ab-b_C-d",
      "ab-b_C-d-4",
      "abc-123",
      "abc-Latn-US",
      "de-DE",
      "a\n",
      "🦊",
      "🦊🐤b",
      "\udbffx",
    ]) {
      const hit = expression.exec(text)
      expect(concreteMatch(text, expression.source, expression.flags)).toEqual(hit ? { index: hit.index, fields: [...hit], indices: [...hit.indices!] } : null)
    }
  }
})
test("over-budget expansions, backreferences and nullable bodies remain unsupported", () => {
  for (const re of [/x{100000000}/, /(?:(?:x{8}){8}){8}/, /(a){10000000,}/, /(?:a|b?){1,2}/, /(a)\1{1,2}/, /(?:a?){1,3}/]) {
    expect(concreteMatch("aa", re.source, re.flags)).toBeUndefined()
  }
})
test("a bounded grammar determines both source branches during replay", async () => {
  const path = "src/grammar.ts"
  const code = String.raw`export function validate(token:string) {
 if (/^[a-z]{1,2}(?:-[0-9]{2,4}){0,2}$/.test(token)) return 1
 return 0
}`
  const args = ["a-12-1234", "ab-12-1", "ab-12-12-12"]
  const records = await replayBranchInputs(
    [{ path, code }],
    args.map((token) => ({ file: path, exportName: "validate", args: [token] }))
  )
  expect(records.map((r) => r.completion)).toEqual(["returned", "returned", "returned"])
  expect(records.map((r) => r.reached.filter((v) => v.location === path + ":2").map((v) => [v.arm, v.level]))).toEqual([
    [["then", "static-ir-proved"]],
    [["else", "static-ir-proved"]],
    [["else", "static-ir-proved"]],
  ])
})
