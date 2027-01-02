import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const check = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath: "fold.ts", resolveImports: false, timeoutMs: 12000 })

describe("array callback presence", () => {
  it("skips holes without dropping present undefined values", async () => {
    const holes = String.raw`//@ requires xs.length === 1 && xs[0] === undefined
    //@ ensures \result === 42
    function fold(xs:number[]):number { return xs.reduce((acc,x)=>acc + x,42) }`
    const ok = await check(holes)
    expect(ok.status, ok.reason).toBe("verified")
    expect(ok.verifiedFunctions).toEqual(["fold"])
    expect(ok.receipt?.engine).toBe("bayleaf")
    expect(ok.dfySource).toContain("[0].Some?")
    const wrong = await check(holes.replace("=== 42", "=== 40"))
    expect(wrong.status).toBe("sat")
    expect(wrong.counterexamples[0]).toMatchObject({ functionName: "fold", replayed: true, bindings: "xs = Object.assign(new Array(1), {}), result = 42" })
    expect(new Array<number>(1).reduce((acc, x) => acc + x, 42)).toBe(42)
    const present = await check(holes.replace("number[]", "(number|undefined)[]").replace("acc + x", "acc + 1"))
    expect(present.status).toBe("sat")
    expect(present.counterexamples[0]).toMatchObject({ functionName: "fold", replayed: true, bindings: "xs = [undefined], result = 43" })
  }, 30000)
  it("does not call a flatMap callback for a hole", async () => {
    const skip = String.raw`//@ requires xs.length === 1 && xs[0] === undefined
    //@ ensures \result.length === 0
    function flat(xs:number[]):number[]{return xs.flatMap(x=>[x,x])}`
    const ok = await check(skip)
    expect(ok.status, ok.reason).toBe("verified")
    expect(ok.verifiedFunctions).toEqual(["flat"])
    const wrong = await check(skip.replace("=== 0", "=== 2"))
    expect(wrong.status).toBe("sat")
    expect(wrong.counterexamples[0]).toMatchObject({ functionName: "flat", replayed: true, bindings: "xs = Object.assign(new Array(1), {}), result = []" })
    expect(new Array<number>(1).flatMap((x) => [x, x])).toEqual([])
  }, 25000)
})
