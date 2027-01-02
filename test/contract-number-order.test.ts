import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { numberOrderCode } from "../src/verify/ts-dafny/number-order"

const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath: "order.ts", resolveImports: false, timeoutMs: 15_000 })
const locate = String.raw`
export function locate(values: readonly number[], need: number): number {
  //@ requires forall(i, forall(j, 0 <= i && i <= j && j < values.length ==> values[i] <= values[j]))
  //@ ensures -1 <= \result && \result < values.length
  //@ ensures \result >= 0 ==> values[\result] >= need && forall(j, 0 <= j && j < values.length && values[j] >= need ==> values[\result] <= values[j])
  //@ ensures \result < 0 ==> forall(j, 0 <= j && j < values.length ==> values[j] < need)
  return values.findIndex(amount => amount >= need)
}`

describe("numeric ordering inside quantified TypeScript contracts", () => {
  it("preserves all four ordered comparisons at every binade transition", () => {
    const data = new DataView(new ArrayBuffer(8))
    const values = new Set<number>([0, Infinity, -Infinity, Number.MAX_VALUE, -Number.MAX_VALUE, Number.MIN_VALUE, -Number.MIN_VALUE])
    for (let exponent = -1074; exponent <= 1023; exponent++) {
      data.setFloat64(0, 2 ** exponent)
      const bits = data.getBigUint64(0)
      for (const step of [-1n, 0n, 1n]) {
        data.setBigUint64(0, bits + step)
        const x = data.getFloat64(0)
        values.add(x)
        values.add(-x)
      }
    }
    const sorted = [...values].sort((x, y) => x - y)
    const ranks = sorted.map(numberOrderCode)
    expect(ranks.every((r, i) => i === 0 || ranks[i - 1]! < r)).toBe(true)
    expect(ranks.includes(numberOrderCode(NaN))).toBe(false)
    expect(numberOrderCode(-0)).toBe(numberOrderCode(0))
    for (const n of [-7, -1, 0, 1, 2, 65535, 2 ** 32 - 1, Number.MAX_SAFE_INTEGER]) expect(numberOrderCode(n)).toBe(BigInt(n) * 2n ** 64n)
  })
  it("checks sorted search at a NaN threshold, and proves the guard over arbitrary lengths", async () => {
    const broken = await verify(locate)
    expect(broken.status).toBe("sat")
    expect(broken.counterexamples[0]).toMatchObject({ functionName: "locate", replayed: true })
    expect(broken.counterexamples[0]?.bindings).toMatch(/values = \[[^\]]+\], need = NaN, result = -1/)
    const valid = await verify(locate.replace("//@ requires", "//@ requires need === need\n  //@ requires"))
    expect(valid.status).toBe("verified")
    expect(valid.receipt?.engine).toBe("bayleaf")
    expect(valid.dfySource).toContain("forall")
    expect(valid.members.some((m) => m.name.includes("spFindIndexFrom") && m.outcome === "Correct")).toBe(true)
  }, 30000)
  it("keeps BigInt comparisons independent of integer sequence indices", async () => {
    const result = await verify(locate.replace("values: readonly number[], need: number", "values: readonly bigint[], need: bigint"))
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["locate"])
    const invalid = await verify(String.raw`
      //@ ensures \result > 0
      function add(a:bigint,b:number):number { return a+b }
    `)
    expect(invalid.receipt).toBeUndefined()
    expect(invalid.status).toBe("unknown")
  }, 30000)
  it("certifies first-match semantics and replays an earlier witness", async () => {
    const source = String.raw`//@ requires a.length > 1 && a[0] === "first" && a[1] === "next"
//@ ensures \result === "next"
function find(a:string[]):string|undefined{return a.find(x=>x.length>0)}`
    const bad = await verify(source)
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples[0]?.bindings).toBe('a = ["first", "next"], result = "first"')
    const good = await verify(source.replace('result === "next"', 'result === "first"'))
    expect(good.status).toBe("verified")
  }, 30000)
  it("uses the actual position and input array of a findIndex callback", async () => {
    const good = String.raw`
      //@ requires items.length > 1
      //@ ensures \result == 1
      export function match(items:string[]):number {return items.findIndex((x,i,all)=> i>0 && all[i]===x)}
    `
    const result = await verify(good)
    expect(result.status).toBe("verified")
    const bad = await verify(good.replace("i>0", "i>=0"))
    expect(bad.status).toBe("sat")
    expect(bad.findings[0]?.counterexample).toContain("result = 0")
  }, 30000)
  it("rejects integer-only unsoundness and does not certify a vacuous gap in the embedding", async () => {
    const partial = await verify(String.raw`
      //@ ensures \result <==> n >= 1
      export function test(n:number){return n>0}
    `)
    expect(partial.status).toBe("sat")
    expect(partial.findings[0]?.counterexample).toContain("n = 0.5")
    const gap = await verify(String.raw`
      //@ requires n > 0 && n < Number.MIN_VALUE
      //@ ensures \result > 0
      export function empty(n:number) { return n }
    `)
    expect(gap.status).toBe("unknown")
    expect(gap.receipt).toBeUndefined()
  }, 30000)
  it("does not drop Float64 obligations when a source parameter is annotated real", async () => {
    const sample = await verify(String.raw`
      //@ type x real
      //@ ensures \result > x
      function step(x:number):number{return x+1}
    `)
    expect(sample.status).toBe("sat")
    expect(sample.findings[0]?.counterexample).toContain("x = ")
  })
})
