import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "counters.ts"
const check = async (code: string, signal?: AbortSignal) => verifyTsModuleWithBayleaf(code, { filePath, resolveImports: false, timeoutMs: 12000, signal })

const count = String.raw`
  //@ ensures \result <= xs.length
  export function count(xs: number[], skip: boolean): number {
    let total = 0
    for (let i = 0; i < xs.length; i++) {
      //@ invariant 0 <= i && i <= xs.length
      if (skip) continue
      total += 1
    }
    return total
  }
`

describe("integral loop counter induction", () => {
  it("checks both back edges and keeps the rounded increment on continue", async () => {
    const ok = await check(count)
    expect(ok.status, ok.reason).toBe("verified")
    expect(ok.verifiedFunctions).toEqual(["count"])
    expect(ok.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    expect(ok.dfySource).toContain("invariant (total <= (spLoopEntry2 + (i - spLoopEntry1)))")
    expect(ok.dfySource).toMatch(/i := SpIntegralNumber\(\(i \+ 1\)\);\s+continue;/)
    for (const [code, bindings] of [
      [count.replace("<= xs.length", "== xs.length"), "xs = [0], skip = true, result = 0"],
      [count.replace("total += 1", "total += 2"), "xs = [0], skip = false, result = 2"],
    ] as const) {
      const bad = await check(code)
      expect(bad.status, bad.reason).toBe("sat")
      expect(bad.receipt).toBeUndefined()
      expect(bad.verifiedFunctions).toEqual([])
      expect(bad.findings).toContainEqual(
        expect.objectContaining({ filePath, functionName: "count", level: "smt-proved", ruleId: "ts/contract-violation", counterexample: bindings })
      )
      expect(bad.counterexamples[0]).toMatchObject({ bindings, replayed: true, confirmedObligation: true })
    }
  }, 40000)
  it("measures progress from the entry value of a descending cursor and avoids local names", async () => {
    const result = await check(String.raw`
      //@ ensures \result === xs.length
      export function countdown(xs: number[]): number {
        let spLoopEntry1 = 0
        for (let p = xs.length; p > 0; p--) {
          //@ invariant 0 <= p && p <= xs.length
          spLoopEntry1 = 1 + spLoopEntry1
        }
        return spLoopEntry1
      }
    `)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["countdown"])
    expect(result.receipt?.engine).toBe("bayleaf")
    expect(result.dfySource).toContain("invariant (spLoopEntry1 == (spLoopEntry3 + (spLoopEntry2 - p)))")
  }, 15000)
  it("keeps an interrupted proof out of the verified set", async () => {
    const stopped = await check(count, AbortSignal.abort())
    expect(stopped.status).not.toBe("verified")
    expect(stopped.verifiedFunctions).toEqual([])
    expect(stopped.receipt).toBeUndefined()
  })
})
