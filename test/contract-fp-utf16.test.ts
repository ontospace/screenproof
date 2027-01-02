import { parseSource } from "../src/lang/ts/client"
import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { probeFloat64Contracts } from "../src/verify/ts-dafny/fp-probe"
import { decodeFpText, utf16Term } from "../src/verify/ts-dafny/fp-utf16"

const ts = (await loadTypeScript())!
const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { ts, filePath: "src/mixed.ts", resolveImports: false, backend: "native", timeoutMs: 15_000 })

const equals = String.raw`
export function matches(value: string | undefined, key: string, count: number): boolean {
  //@ ensures \result <==> Number.isNaN(count) && value !== undefined && value === key
  return Number.isNaN(count) && value !== undefined && value === key
}
`

it("proves matching symbolic strings on Float64 paths and replays a changed comparison", async () => {
  const safe = await verify(equals)
  expect(safe.status, safe.findings.map((row) => row.message).join("\n")).toBe("verified")
  expect(safe.verifiedFunctions).toEqual(["matches"])
  expect(safe.receipt?.engine).toBe("smt")
  const wrong = await verify(
    equals.replace("return Number.isNaN(count) && value !== undefined && value === key", "return Number.isNaN(count) && value !== undefined && value !== key")
  )
  expect(wrong.status, wrong.findings.map((row) => row.message).join("\n")).toBe("sat")
  expect(wrong.counterexamples).toContainEqual(expect.objectContaining({ functionName: "matches", confirmedObligation: true, replayed: true }))
}, 45_000)

it("replays a lone surrogate and NUL without changing their UTF-16 units", async () => {
  const code = String.raw`
    export function matches(value: string, counter: number): boolean {
      //@ requires Number.isNaN(counter) && value === "\ud800\u0000"
      //@ ensures \result
      return value === "\udc00\u0000"
    }
  `
  const wrong = await verify(code)
  expect(wrong.status, wrong.findings.map((row) => row.message).join("\n")).toBe("sat")
  expect(wrong.counterexamples).toContainEqual(
    expect.objectContaining({
      functionName: "matches",
      confirmedObligation: true,
      replayed: true,
      bindings: expect.stringContaining('value = "\\ud800\\u0000"'),
    })
  )
  expect(decodeFpText(utf16Term("\ud800\u0000😀"))).toBe("\ud800\u0000😀")
  expect(decodeFpText("(seq.unit (_ bv55296 16))")).toBe("\ud800")
  expect(decodeFpText("(seq.unit (_ bv65536 16))")).toBeUndefined()
  expect(decodeFpText("(seq.unit #x123)")).toBeUndefined()
}, 45_000)

it("keeps symbolic concatenation outside the exact equality model", async () => {
  const code = String.raw`
    export function append(value: string, n: number): string {
      //@ ensures Number.isNaN(n) ==> \result === value + "a"
      //@ ensures !Number.isNaN(n) ==> \result === value
      return Number.isNaN(n) ? value + "a" : value
    }
  `
  const source = await parseSource("src/concat.ts", code)
  const module = await lowerTsModule(ts, source)
  const [result] = await probeFloat64Contracts(module.functions, { module, timeoutMs: 15_000 })
  expect(result?.verdict).toBe("inconclusive")
  expect(result?.reason).toContain("symbolic string concatenation")
}, 45_000)
