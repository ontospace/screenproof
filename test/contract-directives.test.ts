import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { lowerTsModule, parseContractLines, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { parseContracts } from "../src/verify/ts-dafny/contracts"
import { parseContractExpr } from "../src/verify/ts-dafny/contract-expr"

const ts = (await loadTypeScript())!
const compile = async (source: string) => await lowerTsModule(ts, await parseSource("sample.ts", source))
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { ts, filePath: "unit.ts", resolveImports: false, timeoutMs: 15_000 })

describe("complete contract expressions", () => {
  it("consumes only comment trivia and preserves positions in CRLF files", async () => {
    const code = [
      "const template = " + String.fromCharCode(96) + "line",
      "//@ assume false",
      String.fromCharCode(96),
      "/*",
      "//@ assert false",
      "*/",
      "const child = <div>",
      "//@ assume false",
      "</div>",
      "/** @screenproof-ensures \\result == x * 2 */",
      "function twice(x: number) { return x * 2 }",
      "//@ verify",
    ].join("\r\n")
    const { directives, findings } = parseContracts(ts, await parseSource("sample.tsx", code))
    expect(directives.map((d) => [d.kind, d.expr, d.line])).toEqual([
      ["ensures", "\\result == x * 2", 10],
      ["verify", "", 12],
    ])
    expect(findings).toHaveLength(0)
  })

  it("reads spaced multiplication and a multiline condition up to the next tag", async () => {
    const parsed = await parseContractLines(
      ts,
      [
        "/**",
        " * @screenproof-requires n > 0 &&",
        " *   n < 10",
        " * @screenproof-ensures \\result == n * n",
        " * @returns the square",
        " */",
        "export function square(n: number) { return n * n }",
      ].join("\n")
    )
    expect(parsed.directives.map((d) => d.expr)).toEqual(["n > 0 && n < 10", "\\result == n * n"])
  })

  it("rejects a missing operand, delimiter, or invalid number, even after a true prefix", async () => {
    for (const s of ["", "true &&", "(true", "old(x", "xs[4", "f(x", "true ? false", "forall(, true)", "exists i ::", "0.0.0", "'bad", "'\\u{1234567}'", "result."]) {
      expect(await parseContractExpr(s, { usePrelude() {} })).toMatchObject({ kind: "raw", code: expect.stringContaining("__Unlowerable__") })
    }
    expect(await parseContractExpr("9_007_199_254_740_993n", { usePrelude() {} })).toMatchObject({ kind: "int", raw: "9007199254740993" })
  })

  it("keeps numeric hints inside their own function", async () => {
    const mod = await compile(String.raw`
      export function measured(x: number): number {
        //@ type x real
        //@ type \result real
        //@ ensures \result == x
        return x
      }
      export function plain(x: number): number {
        //@ ensures \result == x
        return x
      }
    `)
    expect(mod.functions.map((f) => [f.params[0]?.type, f.explicitReal === true])).toEqual([
      [{ kind: "prim", name: "real" }, true],
      [{ kind: "prim", name: "int" }, false],
    ])
  })

  it("checks assertions on entry and at the end of otherwise empty blocks", async () => {
    const result = await verify(String.raw`
      function identity(x: boolean): boolean {
        //@ assert x
        return x
      }
      function check(x: boolean): void {
        //@ assert x
      }
    `)
    expect(result.dfySource?.match(/assert x;/g)).toHaveLength(2)
    expect(result.members.filter((member) => member.outcome === "Errors")).toHaveLength(2)
    expect(result.verifiedCount).toBe(0)
  })

  it("lowers ghost state without altering ordinary locals", async () => {
    const safe = String.raw`
      export function read(x: boolean): boolean {
        //@ ensures \result == x
        //@ ghost let seen = !x
        //@ ghost seen = !seen
        //@ assert seen == x
        return x
      }
    `
    const result = await verify(safe)
    expect(result.dfySource).toContain("ghost var seen :=")
    expect(result.status).toBe("verified")
    const changed = await verify(safe.replace("seen = !seen", "seen = seen"))
    expect(changed.members.some((m) => m.outcome === "Errors")).toBe(true)
    const bad = await verify(safe.replace("seen = !seen", "x = true"))
    expect(bad.verifiedCount).toBe(0)
    expect(bad.dfySource).not.toContain("x := true")
  })

  it("submits the full multiplied postcondition to Bayleaf", async () => {
    const code = "/** @screenproof-ensures \\result == x * 2n */\nfunction test(x: bigint): bigint {return x}"
    const bad = await verify(code)
    expect(bad.members.some((m) => m.outcome === "Errors")).toBe(true)
    expect((await verify(code.replace("return x", "return x * 2n"))).status).toBe("verified")
  })
})

it("uses exact BigInt division and remainder for negative and large values", async () => {
  const exact = await verify(String.raw`
    function quotient(): bigint {
      //@ ensures \result == -4503599627370496n
      return -9007199254740993n / 2n
    }
    function remainder(): bigint {
      //@ ensures \result == -1n
      return -9007199254740993n % 2n
    }
  `)
  expect(exact.dfySource).toContain("JsIntDiv")
  expect(exact.dfySource).toContain("9007199254740993")
  expect(exact.status).toBe("verified")
  expect(exact.verifiedCount).toBe(2)
  const invalid = await verify("function f(n: bigint): boolean {\n //@ ensures \\result == (n === 0n)\n return n === 0\n}")
  expect(invalid.status).not.toBe("verified")
})
