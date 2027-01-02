import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"
import type { TsDafnyVerifyOptions, TsDafnyVerifyResult } from "../src/verify/ts-dafny/types"

const check = async (name: string, code: string, opts: TsDafnyVerifyOptions = {}) =>
  verifyTsModuleWithBayleaf(code, { filePath: `${name}.ts`, resolveImports: false, timeoutMs: 12_000, ...opts })

const proof = (result: TsDafnyVerifyResult, subject: string): void => {
  expect(result.status).toBe("verified")
  expect(result.verifiedFunctions).toContain(subject)
  expect(result.verifiedCount).toBe(1)
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(result.findings).toEqual([])
}

const refutation = (result: TsDafnyVerifyResult, subject: string): string | undefined => {
  expect(result.status).toBe("sat")
  const finding = result.findings.find((x) => x.ruleId === "ts/contract-violation")
  expect(finding).toMatchObject({ ruleId: "ts/contract-violation", functionName: subject, filePath: result.filePath, severity: "error", level: "smt-proved" })
  return finding?.counterexample
}

describe("UTF-16 lowering through Bayleaf", () => {
  it("reads UTF-16 code units, including both surrogate kinds and the highest unit", async () => {
    const source = String.raw`
      //@ requires text === "\uD83D\uDE00\uD800\uFFFF"
      //@ ensures text.length === 4 && \result === 0xde00
      //@ ensures text.charCodeAt(0) === 0xd83d && text.charCodeAt(2) === 0xd800 && text.charCodeAt(3) === 65535
      export function second(text: string): number { return text.charCodeAt(1); }
    `
    const safe = await check("surrogate-units", source)
    proof(safe, "second")
    expect(safe.dfySource).toContain(String.raw`"\ud83d\ude00\ud800`)
    expect(safe.dfySource).toContain("SpUtf16Int(s[i] as int)")
    expect(safe.dfySource).toContain("SpUtf16Exact(SpUtf16CharCodeAt(text, 1))")
    const bad = await check("surrogate-position", source.replace("return text.charCodeAt(1)", "return text.charCodeAt(2)"))
    expect(refutation(bad, "second")).toMatch(/result = 55296|text = /)
    const text = "\uD83D\uDE00\uD800\uFFFF"
    expect(text.charCodeAt(2)).toBe(55296)
    expect(text.charCodeAt(1)).toBe(56832)
  }, 30_000)

  it("distinguishes NaN from zero, finite values, and undefined across a typed alias and a guard", async () => {
    const source = String.raw`
      const nanCheck = Number["isNaN"]
      //@ requires Number.isSafeInteger(position)
      //@ ensures \result <==> (position < 0 || position >= input.length)
      export function missing(input: string, position: number): boolean {
        const unit: number = input.charCodeAt(position);
        const copy = unit;
        return nanCheck(copy) && copy !== copy && !(copy < 0) && !(copy >= 0) && copy !== undefined;
      }
    `
    const safe = await check("nan-code-units", source)
    proof(safe, "missing")
    expect(safe.dfySource).toContain("else SpUtf16NaN")
    expect(safe.dfySource).toContain("SpUtf16NumberEq(copy, copy)")
    const bad = await check("nan-is-not-reflexive", source.replace("copy !== copy", "copy === copy"))
    expect(refutation(bad, "missing")).toMatch(/result = false|position =/)
    const missing = "".charCodeAt(0)
    expect(Number.isNaN(missing)).toBe(true)
    expect(Object.is(missing, undefined)).toBe(false)
    expect(Object.is(missing, 0)).toBe(false)
    expect(Object.is(missing, NaN)).toBe(true)
  }, 30_000)

  it("uses Number truthiness and SameValue for NaN and a zero code unit", async () => {
    const source = String.raw`
      //@ ensures text.length === 0 ==> \result === 3
      //@ ensures text.length > 0 && text.charCodeAt(0) === 0 ==> \result === 2
      //@ ensures text.length > 0 && text.charCodeAt(0) !== 0 ==> \result === 1
      export function classify(text: string): number {
        const unit = text.charCodeAt(0);
        if (unit) return 1;
        return Object.is(unit, 0) && !Object.is(unit, -0) ? 2 : 3;
      }
    `
    const result = await check("numeric-code-unit-truthiness", source)
    proof(result, "classify")
    expect(result.dfySource).toContain("if SpUtf16NumberIsTruthy(unit)")
  }, 18_000)

  it("keeps bracket access, codePointAt, and charAt distinct out of range", async () => {
    const source = String.raw`
      //@ requires Number.isSafeInteger(index)
      //@ ensures \result <==> (index < 0 || index >= text.length)
      export function misses(text: string, index: number): boolean {
        return text[index] === undefined && text.charAt(index) === "" && text.codePointAt(index) === undefined;
      }
    `
    const safe = await check("undefined-versus-empty", source)
    proof(safe, "misses")
    expect(safe.dfySource).toContain("SpUtf16Index(text, index)")
    expect(safe.dfySource).toContain("StrCharAt(text, index)")
    expect(safe.dfySource).toContain("SpUtf16CodePointAt(text, index)")

    const literalMethods = String.raw`
      //@ ensures \result
      export function fractionalRead(): boolean {
        const s = "\uD83D\uDE00";
        return s[0.75] === undefined && s.charAt(0.75) === "\uD83D"
          && s.codePointAt(0) === 128512 && s.codePointAt(1) === 56832
          && s.at(-1) === "\uDE00" && s.at(-Infinity) === undefined
          && Number.isNaN(s.charCodeAt(Infinity)) && s.charCodeAt(NaN) === 55357;
      }
    `
    proof(await check("fractional-and-relative", literalMethods), "fractionalRead")
  }, 30_000)

  it("resolves lexically aliased fromCharCode in source and contract text", async () => {
    const source = String.raw`
      const { fromCharCode: make } = String
      //@ requires Number.isSafeInteger(index)
      //@ ensures \result.length === 1
      //@ ensures \result.charCodeAt(0) === text.charCodeAt(index) || (Number.isNaN(text.charCodeAt(index)) && \result.charAt(0) === make(0))
      export function decoded(text: string, index: number): string {
        const unit = text.charCodeAt(index);
        return make(unit);
      }
    `
    const safe = await check("aliased-round-trip", source)
    proof(safe, "decoded")
    expect(safe.dfySource).toContain("SpUtf16FromCodeNumber(unit)")

    const constants = String.raw`
      //@ ensures \result === "\uFFFF\u0001\uD83D\uDE00\u0000\u0041"
      export function units(): string { return String.fromCharCode(-1.5, 65537.75, 55357, 56832, -Infinity, "65"); }
    `
    const result = await check("wrapped-code-units", constants)
    proof(result, "units")
    expect(result.dfySource).toContain("i % 65536")
    expect(result.dfySource).toContain("SpUtf16FromCharCode(-1)")
    expect(String.fromCharCode(-1.5, 65537.75, 55357, 56832, -Infinity, Number("65"))).toBe("\uffff\u0001😀\u0000A")
  }, 30_000)

  it("verifies loop guards, quantified contracts, and invariant updates against code units", async () => {
    const source = String.raw`
      //@ ensures \result <==> (forall i:int :: 0 <= i && i < text.length ==> text.charCodeAt(i) === 120)
      export function eachX(text: string): boolean {
        for (let i = 0; i < text.length; i++) {
          //@ invariant 0 <= i && i <= text.length
          //@ invariant forall j:int :: 0 <= j && j < i ==> text.charCodeAt(j) === 120
          if (text.charCodeAt(i) !== 120) return false;
        }
        return true;
      }
    `
    const safe = await check("quantified-code-units", source)
    proof(safe, "eachX")
    expect(safe.dfySource).toContain("forall j: int")
    expect(safe.dfySource).toContain("i := (i + 1)")
    const renamed = source.replaceAll("eachX", "onlyY").replaceAll("text", "content").replaceAll("120", "121").replaceAll(".charCodeAt", '["charCodeAt"]')
    proof(await check("renamed-code-units", renamed), "onlyY")
    const bad = source
      .replace("if (text.charCodeAt(i) !== 120) return false", "if (text.charCodeAt(i) !== 120) return true")
      .replace("      //@ ensures", '      //@ requires text === "a"\n      //@ ensures')
    const failed = await check("loop-returns-on-wrong-unit", bad)
    refutation(failed, "eachX")
    expect(failed.members).toContainEqual(expect.objectContaining({ name: expect.stringContaining(".eachX"), outcome: "Errors" }))
    expect("a".charCodeAt(0) === 120).toBe(false)
  }, 42_000)

  it("compares optional string values symmetrically by presence and UTF-16 contents", async () => {
    const source = String.raw`
      //@ requires text === "😀"
      //@ requires absent === null
      //@ ensures \result
      export function match(text: string, absent: string | null): boolean {
        const missing = text.at(2);
        return text[0] === "\uD83D" && "\uDE00" === text.at(-1)
          && text[0] === text.at(0) && text[0] !== text.at(1)
          && missing == absent && missing !== absent && missing !== "undefined";
      }
    `
    const safe = await check("optional-string-values", source)
    proof(safe, "match")
    expect(safe.dfySource).toContain("a.value == b.value")
    expect(safe.dfySource).toContain("else !strict || a.None? == b.None?")
    const bad = await check("unequal-optional-string-values", source.replace("text[0] !== text.at(1)", "text[0] === text.at(1)"))
    refutation(bad, "match")
    expect("😀"[0]).not.toBe("😀".at(1))
    expect("😀".at(2) === null).toBe(false)
    expect("😀".at(2) == null).toBe(true)
  }, 30_000)

  it("proves that only in-bounds reads can reach a numeric helper or typed string return", async () => {
    const helper = String.raw`
      function isDigit(code: number): boolean { return 48 <= code && code <= 57; }
      //@ ensures \result <==> (text.length > 0 && isDigit(text.charCodeAt(0)))
      export function startsWithDigit(text: string): boolean {
        const code = text.charCodeAt(0);
        if (Number.isNaN(code)) return false;
        return isDigit(code);
      }
    `
    const checked = await check("finite-unit-helper", helper)
    proof(checked, "startsWithDigit")
    expect(checked.dfySource).toMatch(/isDigit\(\(?SpUtf16Exact\(code\)/)
    expect(checked.dfySource).toMatch(/isDigit\(\(?SpUtf16Exact\(SpUtf16CharCodeAt\(text, 0\)\)/)

    const text = String.raw`
      //@ requires source.length > 0
      //@ ensures \result === source.charAt(0)
      export function firstUnit(source: string): string { return source[0]; }
    `
    proof(await check("present-string-unit", text), "firstUnit")
    const missing = await check("unguarded-string-unit", text.replace("      //@ requires source.length > 0", ""))
    expect(missing.status).toBe("unknown")
    expect(missing.findings).toContainEqual(expect.objectContaining({ functionName: "firstUnit", severity: "inconclusive" }))
  }, 42_000)

  it("tracks in-bounds code-unit comparisons through loop conditions and back edges", async () => {
    const source = String.raw`
      //@ ensures \result <= text.length && text.charCodeAt(\result) !== 97
      //@ ensures forall(k, 0 <= k && k < \result ==> text.charCodeAt(k) === 97)
      export function prefixLength(text: string): number {
        let i = 0;
        while (text.charCodeAt(i) === 97) {
          //@ invariant 0 <= i && i <= text.length
          //@ invariant forall(k, 0 <= k && k < i ==> text.charCodeAt(k) === 97)
          //@ decreases text.length - i
          i += 1;
        }
        return i;
      }
    `
    const result = await check("finite-code-unit-loop-guard", source)
    proof(result, "prefixLength")
    expect(result.dfySource).toContain("while SpUtf16NumberEq(SpUtf16CharCodeAt(text, SpUtf16IndexInput(i)), SpUtf16NumberFromInt(97))")
  }, 25_000)

  it("preserves code-unit length while shifting only uppercase ASCII units in a loop", async () => {
    const source = String.raw`
      //@ ensures \result.length === text.length
      export function foldAscii(text: string): string {
        let out = "";
        for (let i = 0; i < text.length; i++) {
          //@ invariant 0 <= i && i <= text.length
          //@ invariant out.length === i
          const unit = text.charCodeAt(i);
          if (65 <= unit && unit <= 90) out = out + String.fromCharCode(unit + 32);
          else out = out + text.slice(i, i + 1);
        }
        return out;
      }
    `
    const result = await check("ascii-code-unit-loop", source)
    proof(result, "foldAscii")
    expect(result.dfySource).toContain("SpUtf16NumberAdd(unit, SpUtf16NumberFromInt(32))")
    expect(result.dfySource).toContain("SpUtf16IndexInput((i + 1))")
  }, 20_000)

  it("keeps code-point iteration separate from string length and bracket indexing", async () => {
    const source = String.raw`
      //@ ensures \result === 3
      export function points(): number { return [..."\uD800a\u{1F600}"].length; }
    `
    proof(await check("string-spread-iteration", source), "points")
    const first = String.raw`
      //@ requires source === "\u{1F600}x"
      //@ ensures \result === "\u{1F600}"
      export function first(source: string): string {
        for (const point of source) return point;
        return "";
      }
    `
    proof(await check("string-for-of-first", first), "first")
    expect([..."\uD800a\u{1F600}"]).toEqual(["\uD800", "a", "😀"])
  }, 30_000)

  it("does not treat a shadowed local String as the built-in or leak binding into a quantifier", async () => {
    const quantified = String.raw`
      //@ ensures forall String:string :: String.length > 0 ==> Number.isSafeInteger(String.charCodeAt(0))
      export function binder(): boolean { return true; }
    `
    proof(await check("string-quantifier-binding", quantified), "binder")

    const shadowed = String.raw`
      //@ ensures \result === "A"
      export function custom(): string {
        const String = { fromCharCode: (_code: number) => "z" };
        return String.fromCharCode(65);
      }
    `
    const result = await check("string-local-shadow", shadowed)
    expect(result.status).toBe("unknown")
    expect(result.receipt).toBeUndefined()
    expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "custom", severity: "inconclusive" }))
  }, 30_000)

  it("refutes or proves fractional UTF-16 indexing under Float64 and withholds proof when Float64 fallback is unavailable", async () => {
    const unguarded = String.raw`
      //@ ensures \result
      export function sibling(): boolean { return "😀".length === 2; }

      //@ ensures \result === "a"
      export function firstUnit(text: string, index: number, changed: boolean): string {
        let position = 0;
        if (changed) position = index;
        return text.charAt(position);
      }
    `
    const result = await check("fractional-write-reaches-index", unguarded)
    expect(result.status).toBe("sat")
    expect(result.verifiedFunctions).toEqual(["sibling"])
    expect(result.receipt).toBeUndefined()
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        functionName: "firstUnit",
        ruleId: "ts/contract-violation",
        severity: "error",
      })
    )

    const charAtSafe = String.raw`
      //@ requires text === "abc" && index >= 0 && index < 1
      //@ ensures \result === "a"
      export function firstUnitBounded(text: string, index: number, changed: boolean): string {
        let position = 0;
        if (changed) position = index;
        return text.charAt(position);
      }
    `
    const bounded = await check("fractional-charat-bounded", charAtSafe)
    expect(bounded.status).toBe("verified")
    expect(bounded.verifiedFunctions).toContain("firstUnitBounded")
    expect(bounded.verifiedCount).toBe(1)
    expect(bounded.findings).toEqual([])
    expect(bounded.receipt).toMatchObject({ engine: "smt", ruleId: "ts-dafny/fp-probe", status: "verified" })

    const bracketBad = String.raw`
      //@ requires text === "abc" && index >= 0 && index < 1
      //@ ensures \result === "a"
      export function firstBracketBounded(text: string, index: number, changed: boolean): string | undefined {
        let position = 0;
        if (changed) position = index;
        return text[position];
      }
    `
    const refuted = await check("fractional-bracket-bounded", bracketBad)
    expect(refuted.status).toBe("sat")
    expect(refuted.findings).toContainEqual(
      expect.objectContaining({
        ruleId: "ts/contract-violation",
        functionName: "firstBracketBounded",
        filePath: refuted.filePath,
        severity: "error",
        level: "property-checked",
        counterexample: expect.stringContaining("result = undefined"),
      })
    )

    const unsupported = String.raw`
      //@ requires out.length > 0 && text === "abc" && index >= 0 && index < 1
      //@ ensures \result === "a"
      export function mutateAndRead(out: number[], text: string, index: number, changed: boolean): string {
        out[0] = 1;
        let position = 0;
        if (changed) position = index;
        return text.charAt(position);
      }
    `
    const fallback = await check("fractional-write-unsupported-heap", unsupported)
    expect(fallback.status).toBe("unknown")
    expect(fallback.receipt).toBeUndefined()
    expect(fallback.findings).toContainEqual(
      expect.objectContaining({
        functionName: "mutateAndRead",
        severity: "inconclusive",
        message: expect.stringContaining("outside the established safe-integer domain"),
      })
    )
    expect("abc".charAt(0.75)).toBe("a")
    expect("abc"[0.75]).toBeUndefined()
  }, 30_000)

  it("leaves unguarded projection of NaN to an integer and interrupted checking inconclusive", async () => {
    const source = String.raw`
      //@ ensures \result >= 0
      export function unguarded(text: string): number { return text.charCodeAt(0); }
    `
    const result = await check("unproved-finite-projection", source)
    expect(result.status).toBe("unknown")
    expect(result.receipt).toBeUndefined()
    expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "unguarded", severity: "inconclusive" }))

    const aborted = await check(
      "cancelled-utf16",
      String.raw`
      //@ ensures \result === "x"
      export function unit(): string { return String.fromCharCode(120); }
    `,
      { signal: AbortSignal.abort() }
    )
    expect(aborted.status).toBe("timeout")
    expect(aborted.receipt).toBeUndefined()
    expect(aborted.verifiedCount).toBe(0)
  }, 25_000)
})
