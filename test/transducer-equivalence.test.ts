import { expect, test } from "bun:test"
import { applyTransducer, verifySanitizer, type SanitizerSpec, type RewriteRule } from "../src/check/sanitizer"
import { compilePattern } from "../src/check/sanitizer/patterns"
import { Derivatives } from "../src/check/sanitizer/language"
import { alphabetPartition } from "../src/check/sanitizer/alphabet"
import { matches } from "../src/check/sanitizer/product"
import { runPlugin, corePlugin } from "../src/authoring"

const inputs = (letters: readonly string[], length: number): string[] => {
  const words = [""]
  for (const word of words) if (word.length < length) for (const letter of letters) words.push(word + letter)
  return words
}
const interpret = (rules: readonly RewriteRule[], text: string): string => {
  let output = ""
  for (let i = 0; i < text.length;) {
    let longest: RewriteRule | undefined
    for (const pair of rules) {
      if (pair.from.length > (longest?.from.length ?? 0) && text.startsWith(pair.from, i)) longest = pair
    }
    if (longest) {
      output += longest.to
      i += longest.from.length
    } else output += text.charAt(i++)
  }
  return output
}

test("the product finds a forbidden word formed by three dependent rewrite steps", () => {
  const rules = [..."abc".split("").map((from) => ({ from, to: "" })), { from: "x", to: "a" }, { from: "y", to: "b" }, { from: "z", to: "c" }]
  const spec = { name: "map", kind: "escaper", rules, forbiddenSubstrings: ["abc"] } as const
  const result = verifySanitizer(spec)
  expect(result.findings).toMatchObject([{ witness: "xyz", output: "abc" }])
  expect(result.exploredStates).toBeGreaterThan(2)
  expect(result.proofLevel).toBe("model-checked")
  const clean = verifySanitizer({ ...spec, rules: rules.slice(0, -1) })
  expect(clean.ok).toBe(true)
  expect(clean.transitions).toBeGreaterThan(0)
})

test("universal idempotence agrees with an independent interpreter on short words and replays every counterexample", () => {
  const corpus = inputs(["a", "b", "x"], 4)
  const atoms = ["", "a", "b", "aa", "ab", "ba", "bbb", "aba"]
  let state = 18
  const choose = () => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0
    return atoms[(state >>> 10) % atoms.length]!
  }
  let proved = 0
  for (let i = 0; i < 48; i++) {
    const rules = Array.from({ length: 4 }, () => ({ from: choose(), to: choose() }))
    const spec: SanitizerSpec = { name: "norm", kind: "normalizer", rules }
    const result = verifySanitizer(spec)
    expect(result.inconclusive).toBe(false)
    for (const word of corpus) {
      const once = interpret(rules, word)
      expect(applyTransducer(spec, word)).toBe(once)
      if (result.ok) expect(interpret(rules, once)).toBe(once)
    }
    if (result.ok) proved++
    else {
      const once = interpret(rules, result.idempotence.witness!)
      expect(once).not.toBe(interpret(rules, once))
    }
  }
  expect(proved).toBeGreaterThan(0)
  expect(proved).toBeLessThan(48)
}, 15000)

test("derivatives match native alternation, quantification, intersection and complement", () => {
  for (const expression of [/ab?c|b{2,4}/, /^(?:a|b)*c$/, /a(?!(?:ba|a)c)/, /b(?=a)c?/, /[^a-c]+$/i, /a.*b/s, /^b$/, /^(a+)?b(?=c|$)/, /a/y, /^(?:a|b)+/m]) {
    const d = new Derivatives()
    const tree = compilePattern(expression, d, alphabetPartition(false))
    for (const text of inputs(["a", "b", "c", "Z", "\n"], 4)) {
      expression.lastIndex = 0
      expect(matches(d, tree, false, text), expression + " on " + JSON.stringify(text)).toBe(expression.test(text))
    }
  }
})

test("exact extension across UTF-16 boundaries and unknowns for nonregular expressions", () => {
  const spec: SanitizerSpec = {
    name: "map",
    kind: "escaper",
    rules: [
      { from: "A", to: "\ud83d" },
      { from: "B", to: "\ude03" },
      { from: "😃", to: "Q" },
    ],
    forbiddenPatterns: [/😃/u],
  }
  const result = verifySanitizer(spec)
  expect(result.findings[0]?.output).toContain("😃")
  expect(interpret(spec.rules, result.findings[0]!.witness)).toBe(result.findings[0]!.output)
  expect(verifySanitizer({ ...spec, rules: [{ from: "😃", to: "Q" }] }).ok).toBe(true)
  const unknown = verifySanitizer({ ...spec, forbiddenPatterns: [/(a+)\1/] })
  expect(unknown).toMatchObject({ ok: false, inconclusive: true, proofLevel: "unverified" })
  expect(verifySanitizer({ name: "empty", kind: "escaper", rules: [] })).toMatchObject({ ok: false, inconclusive: true, checkedCount: 0 })
})

test("a Unicode allowlist covers more than the printable subset", () => {
  const rules = Array.from({ length: 256 }, (_, i) => ({ from: String.fromCharCode(i), to: "a" }))
  const r = verifySanitizer({ name: "latin", kind: "escaper", rules, allowedOutputChars: ["a"] })
  expect(r.ok).toBe(false)
  expect(r.findings[0]!.witness.charCodeAt(0)).toBeGreaterThan(255)
  expect(applyTransducer({ name: "fold", kind: "normalizer", caseInsensitive: true, rules: [{ from: "a", to: "X" }] }, "İaA")).toBe("İXX")
})

test("authored rewrite models return evidence only for replayable checks", async () => {
  const id = "core/sanitizer-safety"
  const run = async (pair: string) =>
    runPlugin(
      corePlugin,
      { "demo.sanitizer.json": JSON.stringify({ name: "fold", kind: "normalizer", rules: [{ from: "b", to: pair }], forbiddenSubstrings: ["b"] }) },
      { config: { extends: [], rules: { [id]: "error" } } }
    )
  const safe = await run("a")
  expect(safe.findings).toEqual([])
  expect(safe.proved).toMatchObject([{ ruleId: id, receipt: { engine: "model-checker", status: "verified" } }])
  const failed = await run("b")
  expect(failed.proved).toEqual([])
  expect(failed.findings).toMatchObject([{ code: id, level: "model-checked", receipt: { status: "sat" } }])
})
