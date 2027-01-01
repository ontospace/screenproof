import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"
import type { TsDafnyVerifyResult } from "../src/verify/ts-dafny/types"

const check = async (name: string, code: string) => verifyTsModuleWithBayleaf(code, { filePath: `${name}.ts`, resolveImports: false, timeoutMs: 12_000 })

const proof = (result: TsDafnyVerifyResult, name: string): void => {
  expect(result.status).toBe("verified")
  expect(result.verifiedFunctions).toEqual([name])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(result.findings).toEqual([])
}

describe("UTF-16 string search and computed cursors", () => {
  it("lowers a symbolic fractional index as a missing property and a truncated method position", async () => {
    const source = String.raw`
      //@ requires text === "Q"
      //@ requires 0 < i && i < 1
      //@ ensures \result
      export function fractional(text: string, i: number): boolean {
        return text[i] === undefined && text.charAt(i) === "Q";
      }
    `
    const checked = await check("number-order-fractional-index", source)
    proof(checked, "fractional")
    expect(checked.dfySource).toContain("SpUtf16OrderKey(i)")
    expect(checked.dfySource).toContain("SpUtf16OrderPosition(i, |text|, true, false)")
    const bad = await check("fractional-mutation", source.replace("text[i] === undefined", 'text[i] === "Q"'))
    expect(bad.status).toBe("sat")
    const failure = bad.findings.find((x) => x.ruleId === "ts/contract-violation")
    expect(failure).toMatchObject({ functionName: "fractional", level: "smt-proved" })
    expect(failure?.counterexample).toMatch(/text = "Q", i = (?:0\.\d+|5e-324), result = false/)
    expect("Q"[0.5]).toBeUndefined()
    expect("Q".charAt(0.5)).toBe("Q")
  }, 30_000)

  it("does not replace an overflowing increment with unbounded integer arithmetic on order fallback", async () => {
    const source = String.raw`
      //@ requires Number.isSafeInteger(n)
      //@ requires n === Number.MAX_SAFE_INTEGER
      //@ requires guard >= 0
      //@ ensures \result === "\u0001"
      export function wrap(n: number, guard: number): string {
        if (guard < 0) return "";
        const next = n + 2;
        return String.fromCharCode(next);
      }
    `
    const result = await check("order-index-overflow", source)
    expect(result.status, result.reason).toBe("sat")
    expect(result.receipt).toBeUndefined()
    expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "wrap", ruleId: "ts/contract-violation", severity: "error" }))
    expect(result.counterexamples[0]).toMatchObject({ replayed: true, bindings: expect.stringContaining('result = "\\u0000"') })
    proof(await check("rounded-code-unit", source.replace("\\u0001", "\\u0000")), "wrap")
    expect(String.fromCharCode(Number.MAX_SAFE_INTEGER + 2)).toBe("\0")
  }, 18_000)

  it("retains distinct NaN and infinity conversions in symbolic string calls", async () => {
    const source = String.raw`
      //@ requires i === Infinity || i === -Infinity
      //@ ensures \result
      export function infinities(text: string, i: number): boolean {
        return text[i] === undefined && text.charAt(i) === "" && text.at(i) === undefined
          && Number.isNaN(text.charCodeAt(i)) && String.fromCharCode(i).charCodeAt(0) === 0;
      }
    `
    const result = await check("number-order-infinite-positions", source)
    proof(result, "infinities")
    expect(result.dfySource).toContain("SpUtf16OrderCharCode(i)")
    const nan = String.raw`
      //@ requires Number.isNaN(i)
      //@ ensures \result
      export function nan(text: string, i: number): boolean {
        return text[i] === undefined && text.lastIndexOf("", i) === text.length
          && text.charAt(i) === text.charAt(0) && String.fromCharCode(i).charCodeAt(0) === 0;
      }
    `
    proof(await check("number-order-nan-positions", nan), "nan")
  }, 30_000)

  it("proves that substring searches produce exact integer slice positions", async () => {
    const source = String.raw`
      //@ ensures \result.length <= raw.length
      //@ ensures raw.lastIndexOf(".") < 0 ==> \result === raw
      //@ ensures raw.lastIndexOf(".") >= 0 ==> \result === raw.slice(raw.lastIndexOf(".") + 1)
      export function tail(raw: string): string {
        const dot = raw.lastIndexOf(".");
        if (dot < 0) return raw;
        return raw.slice(dot + 1);
      }
    `
    const result = await check("substring-search-cursor", source)
    proof(result, "tail")
    expect(result.dfySource).toContain("StrLastIndexOfAt(s, needle, start - 1)")
    expect(result.dfySource).toContain("StrSlice(raw, SpUtf16IndexInput((dot + 1)), |raw|)")

    const first = String.raw`
      //@ ensures query.indexOf("::") < 0 ==> \result === query
      //@ ensures query.indexOf("::") >= 0 ==> \result === query.slice(0, query.indexOf("::"))
      export function head(query: string): string {
        const delimiter = query.indexOf("::");
        return delimiter < 0 ? query : query.slice(0, delimiter);
      }
    `
    proof(await check("first-search-cursor", first), "head")
  }, 30_000)

  it("handles overlapping matches, surrogate units, and omitted or coerced search positions", async () => {
    const source = String.raw`
      //@ requires text === "abababa"
      //@ ensures \result
      export function overlapping(text: string): boolean {
        return text.lastIndexOf("aba") === 4 && text.lastIndexOf("aba", 3.8) === 2
          && text.lastIndexOf("", -Infinity) === 0 && text.lastIndexOf("", NaN) === 7
          && text.lastIndexOf("a", text.charCodeAt(99)) === 6
          && text.indexOf("aba", -Infinity) === 0 && text.includes("aba", 3.8)
          && !text.includes("aba", 5);
      }
    `
    proof(await check("overlapping-latest-match", source), "overlapping")
    const bad = await check("earlier-match-is-not-last", source.replace('lastIndexOf("aba", 3.8) === 2', 'lastIndexOf("aba", 3.8) === 0'))
    expect(bad.status).toBe("sat")
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        ruleId: "ts/contract-violation",
        functionName: "overlapping",
        level: "smt-proved",
        counterexample: 'text = "abababa", result = false',
      })
    )
    expect("abababa".lastIndexOf("aba", 3.8)).toBe(2)

    const surrogate = String.raw`
      //@ ensures \result === 4
      export function lastLow(): number { return "😀:😀".lastIndexOf("\uDE00"); }
    `
    proof(await check("surrogate-search-unit", surrogate), "lastLow")
  }, 42_000)

  it("uses affine loop bounds and allows the exactly representable endpoint after a double increment", async () => {
    const adjacent = String.raw`
      //@ ensures \result <==> exists(k, 0 <= k && k + 1 < text.length && text[k] === "a" && text[k + 1] === "b")
      export function adjacentAB(text: string): boolean {
        for (let i = 0; i + 1 < text.length; i++) {
          //@ invariant 0 <= i && i <= text.length
          //@ invariant forall(k, 0 <= k && k < i && k + 1 < text.length ==> text[k] !== "a" || text[k + 1] !== "b")
          if (text[i] === "a" && text[i + 1] === "b") return true;
        }
        return false;
      }
    `
    proof(await check("affine-guard-search", adjacent), "adjacentAB")

    const doubled = String.raw`
      //@ ensures text.length <= \result && \result <= text.length + 1
      export function skipEscapes(text: string): number {
        let cursor = 0;
        while (cursor < text.length) {
          //@ invariant 0 <= cursor && cursor <= text.length + 1
          //@ decreases text.length - cursor
          const token = text.slice(cursor, cursor + 1);
          if (token === "\\") cursor += 1;
          cursor += 1;
        }
        return cursor;
      }
    `
    proof(await check("two-step-string-cursor", doubled), "skipEscapes")
  }, 30_000)

  it("keeps a fractional scanner input outside the integer model", async () => {
    const source = String.raw`
      function wordUnit(c: string): boolean { return c.length === 1 && c === "a"; }
      //@ requires 0 <= from && from <= text.length
      //@ ensures from <= \result && \result <= text.length
      export function runEnd(text: string, from: number): number {
        let i = from;
        while (i < text.length && wordUnit(text[i]!)) {
          //@ invariant from <= i && i <= text.length
          i++;
        }
        return i;
      }
    `
    const unsafe = await check("fractional-scanner-offset", source)
    expect(unsafe.status, unsafe.reason).toBe("sat")
    expect(unsafe.receipt).toBeUndefined()
    expect(unsafe.findings).toContainEqual(
      expect.objectContaining({
        functionName: "runEnd",
        ruleId: "ts/contract-violation",
        severity: "error",
        level: "property-checked",
        message: expect.stringContaining("length on undefined"),
      })
    )
    expect(unsafe.counterexamples[0]?.replayed).toBe(true)
    const wordUnit = (c: string): boolean => c.length === 1 && c === "a"
    expect(() => wordUnit("abc"[0.5]!)).toThrow(TypeError)
    proof(await check("integer-scanner-offset", source.replace("0 <= from", "Number.isSafeInteger(from) && 0 <= from")), "runEnd")
  }, 30_000)
})
