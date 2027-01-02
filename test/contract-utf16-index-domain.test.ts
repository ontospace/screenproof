import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { lowerTsModule } from "../src/verify/ts-dafny/lower-stmt"
import type { TsDafnyVerifyOptions, TsDafnyVerifyResult } from "../src/verify/ts-dafny/types"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const verify = async (name: string, code: string, options: TsDafnyVerifyOptions = {}) =>
  verifyTsModuleWithBayleaf(code, { filePath: `${name}.ts`, resolveImports: false, timeoutMs: 9000, ...options })

const proved = (result: TsDafnyVerifyResult, subject: string): void => {
  expect(result.findings).toEqual([])
  expect(result.status).toBe("verified")
  expect(result.verifiedFunctions).toEqual([subject])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
}

const suffix = String.raw`
  //@ ensures \result <==> (suffix.length <= text.length && forall(j: nat, j < suffix.length ==> text.charCodeAt(text.length - suffix.length + j) == suffix.charCodeAt(j)))
  export function suffixMatches(text: string, suffix: string): boolean {
    if (suffix.length > text.length) return false
    const start = text.length - suffix.length
    for (let i = 0; i < suffix.length; i++) {
      //@ invariant 0 <= i && i <= suffix.length
      //@ invariant forall(j: nat, j < i ==> text.charCodeAt(start + j) == suffix.charCodeAt(j))
      if (text.charCodeAt(start + i) !== suffix.charCodeAt(i)) return false
    }
    return true
  }
`

describe("UTF-16 index representation", () => {
  it("preserves the suffix-length relation through a local binding, a loop and a quantifier", async () => {
    const lowered = await lowerTsModule(ts, await parseSource("affine.ts", suffix))
    expect(lowered.trustNotes.filter((note) => note.kind === "utf16-index")).toEqual([])
    const safe = await verify("utf16-affine", suffix)
    proved(safe, "suffixMatches")
    expect(safe.dfySource).toContain("forall j: nat")
    expect(safe.dfySource).toMatch(/SpUtf16CharCodeAt\(text, [^\n]*start \+ j/)

    const renamed = suffix.replaceAll("suffixMatches", "sameTail").replaceAll("text", "body").replaceAll(".charCodeAt", '["charCodeAt"]')
    proved(await verify("utf16-affine-renamed", renamed), "sameTail")

    const changed = suffix
      .replace("  //@ ensures", '  //@ requires text == "ab" && suffix == "a"\n  //@ ensures')
      .replace("if (text.charCodeAt(start + i) !== suffix.charCodeAt(i)) return false", "if (text.charCodeAt(start + i) !== suffix.charCodeAt(i)) return true")
    const broken = await verify("utf16-affine-mutant", changed)
    expect(broken.status).toBe("sat")
    expect(broken.findings).toContainEqual(
      expect.objectContaining({
        ruleId: "ts/contract-violation",
        severity: "error",
        level: "smt-proved",
        functionName: "suffixMatches",
        counterexample: 'text = "ab", suffix = "a", result = true',
      })
    )
    expect(broken.counterexamples).toContainEqual(expect.objectContaining({ confirmedObligation: true, replayed: true }))
    expect("ab".charCodeAt(1)).not.toBe("a".charCodeAt(0))
  }, 40_000)

  it("derives a return range from the resolved helper body after the caller", async () => {
    const source = String.raw`
      //@ requires text == "-0" || text == "0"
      //@ ensures \result == 48
      export function firstDigit(text: string): number {
        return text.charCodeAt(afterSign(text))
      }

      function afterSign(text: string): number {
        return text.startsWith("-") ? 1 : 0
      }
    `
    const lowered = await lowerTsModule(ts, await parseSource("call.ts", source))
    expect(lowered.trustNotes.filter((note) => note.kind === "utf16-index")).toEqual([])
    const result = await verify("utf16-call", source)
    proved(result, "firstDigit")
    expect(result.dfySource).toContain("SpUtf16IndexInput(afterSign(text))")
  }, 20_000)

  it("converts computed binary64 positions and preserves the distinction between reads and property keys", async () => {
    const source = String.raw`
      //@ requires n == 1
      //@ ensures \result
      export function read(n: number): boolean {
        const i = n + 0.5
        return "abc"[i] === undefined && "abc".at(i) === "b"
      }
    `
    const result = await verify("utf16-fp", source)
    proved(result, "read")
    expect(result.dfySource).toContain("SpUtf16FpKey(i)")
    expect(result.dfySource).toContain("SpUtf16FpPosition(i, false)")
    const comparison = await verify(
      "utf16-fp-comparison",
      String.raw`
      //@ requires n == 64
      //@ ensures \result
      export function ordered(n: number): boolean {
        return "A".charCodeAt(0) > n + 0.5
      }
    `
    )
    proved(comparison, "ordered")
    expect(comparison.dfySource).toContain("SpUtf16FpRel")

    const code = await verify(
      "utf16-fp-code",
      String.raw`
      //@ requires n == -1
      //@ ensures \result == "\u0000"
      export function unit(n: number): string {
        return String.fromCharCode(n + 0.5)
      }
    `
    )
    proved(code, "unit")
    expect(code.dfySource).toContain("SpUtf16FpCharCode")
  }, 20_000)

  it("handles positioned prefix, suffix and substring reads with the ordered carrier", async () => {
    const ranked = String.raw`
      //@ requires n == 1
      //@ ensures \result
      export function select(n: number): boolean {
        return "abc".startsWith("b", n) && "abc".endsWith("b", n) === false && "abc".substring(n, 2) === "b"
      }
    `
    const rank = await verify("utf16-clamped-rank", ranked)
    proved(rank, "select")
    expect(rank.dfySource).toContain("SpUtf16OrderPosition")
  }, 20_000)

  it("clamps every nonfinite end in the native binary64 carrier", async () => {
    const ieee = String.raw`
      //@ requires n == -1 || n == 0 || n == 1
      //@ ensures \result
      export function readNonfinite(n: number): boolean {
        const i = n / 0
        return "abc".startsWith(n > 0 ? "" : "a", i) && "abc".endsWith(n > 0 ? "c" : "", i)
          && "abc".substring(i, 2) === (n > 0 ? "c" : "ab") && "abc".endsWith("c", undefined)
      }
    `
    const fp = await verify("utf16-clamped-fp", ieee)
    proved(fp, "readNonfinite")
    expect(fp.dfySource).toContain("SpUtf16FpPosition(i, false)")
    expect(fp.dfySource).toContain("StrSubstring")
  }, 20_000)

  it("reports opaque offsets and interrupted checks without crediting an independent sibling", async () => {
    const source = String.raw`
      //@ ensures \result
      export function sibling(): boolean { return "😀".charCodeAt(0) === 55357 }

      //@ ensures \result === "a"
      export function missing(): string { return "abc".charAt(Date.now()) }
    `
    const unknown = await verify("utf16-opaque-offset", source)
    expect(unknown.status).toBe("unknown")
    expect(unknown.verifiedFunctions).toEqual(["sibling"])
    expect(unknown.receipt).toBeUndefined()
    expect(unknown.findings).toContainEqual(expect.objectContaining({ functionName: "missing", severity: "inconclusive" }))

    const cancelled = await verify("utf16-index-interrupted", suffix, { signal: AbortSignal.abort() })
    expect(cancelled.status).toBe("timeout")
    expect(cancelled.verifiedCount).toBe(0)
    expect(cancelled.receipt).toBeUndefined()
  }, 25_000)
})
