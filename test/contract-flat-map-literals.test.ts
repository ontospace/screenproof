import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/flat-map.ts"
const check = async (src: string) => verifyTsModuleWithBayleaf(src, { filePath, resolveImports: false, backend: "native" })
const prove = async (src: string, name: string) => {
  const result = await check(src)
  expect(result.status, result.reason).toBe("verified")
  expect(result.verifiedFunctions).toEqual([name])
  expect(result.receipt).toMatchObject({ status: "verified", engine: "bayleaf" })
  expect(result.receipt?.assertionCount).toBeGreaterThan(0)
  return result.dfySource
}
const refute = async (src: string, name: string, bindings: string) => {
  const result = await check(src)
  expect(result.status, result.reason).toBe("sat")
  expect(result.verifiedFunctions).toEqual([])
  expect(result.findings[0]).toMatchObject({ functionName: name, filePath, ruleId: "ts/contract-violation", level: "property-checked" })
  expect(result.counterexamples[0]).toMatchObject({ functionName: name, replayed: true, confirmedObligation: true, bindings })
}

describe("finite flatMap traversal", () => {
  it("checks the size and arithmetic of every mapped element", async () => {
    const src = String.raw`//@ ensures \result[1]===-6 && \result[3]===9
export function signed():number[] { const source:number[]=[-2,3]; return source.flatMap(x=>[x,x*3]) }`
    const proof = await prove(src, "signed")
    expect(proof).toContain("ensures (|result| == 4)")
    expect(proof).toContain("SpExactNumber((-(2) * 3))")
    await refute(src.replace("-6", "-5"), "signed", "result = [-2, -6, 3, 9]")
  })
  it("proves nearest-even rounding at both signs and ties within one binade", async () => {
    const values = [9007199254740991, -9007199254740991, 9007199254740990, 9007199254740986]
    const outputs = values.flatMap((x) => [x * 3])
    expect(outputs.map((n) => BigInt(n))).toEqual([27021597764222972n, -27021597764222972n, 27021597764222968n, 27021597764222960n])
    const src = String.raw`//@ ensures \result[0]===27021597764222972 && \result[1]===-27021597764222972 && \result[2]===27021597764222968 && \result[3]===27021597764222960
export function nearest():number[] { const xs:number[]=[${values.join(",")}]; return xs.flatMap(item=>[item*3]) }`
    const proof = await prove(src, "nearest")
    expect(proof).toContain("assert (18014398509481984 <= spRoundedMagnitude)")
    expect(proof).toContain("assert (spRoundedMagnitude <= 36028797018963967)")
    expect(proof).toContain("SpNearestEven(spRoundedMagnitude, 4)")
    await refute(src.replace("27021597764222972", "27021597764222976"), "nearest", `result = [${outputs.join(", ")}]`)
  })
  it("preserves a write through a live alias before the traversal", async () => {
    const src = String.raw`//@ ensures \result[0]==="changed" && \result[1]==="b"
export function pick():string[] {
 const values:string[]=["a","b"]
 const alias=values
 alias[0]="changed"
 return values.flatMap(x=>[x])
}`
    expect(await prove(src, "pick")).toContain("spFlatMap_")
    await refute(src.replace('alias[0]="changed"', 'alias[0]="other"'), "pick", 'result = ["other", "b"]')
  })
})
