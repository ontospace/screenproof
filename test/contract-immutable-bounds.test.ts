import { describe, expect, test } from "bun:test"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const native = findBayleafBinary() !== undefined
const verify = async (name: string, source: string) => verifyTsModuleWithBayleaf(source, { filePath: name + ".ts", backend: "native", timeoutMs: 4_000, resolveImports: false })

describe("number bounds from resolved immutable module bindings", () => {
  test.skipIf(!native)("proves exact arithmetic with an immutable computed stride", async () => {
    const source = String.raw`
      const offset = 9
      const unit = 3
      const stride = unit * 2
      //@ requires Number.isSafeInteger(n) && 0 <= n && n <= 1000
      //@ ensures 0 <= \result && \result <= n
      //@ ensures n - offset - stride < \result
      export function rounded(n: number): number {
        return n <= offset ? 0 : n - offset - ((n - offset) % stride)
      }
    `
    const result = await verify("computed-stride", source)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["rounded"])
    expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    expect(result.dfySource).toContain("JsMod")
  })

  test.skipIf(!native)("preserves a negative dividend and a negative divisor", async () => {
    const result = await verify(
      "signed-remainder",
      String.raw`
      const divisor = -3
      //@ requires Number.isSafeInteger(n) && -8 <= n && n <= -7
      //@ ensures \result === n + 6
      export function remainder(n: number): number { return n % divisor }
    `
    )
    expect(result.status, result.reason).toBe("verified")
    expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  })

  test.skipIf(!native)("does not erase the sign of a zero remainder", async () => {
    const result = await verify(
      "negative-zero-remainder",
      String.raw`
      const divisor = 3
      //@ ensures Object.is(\result, 0)
      export function negativeZero(): number { return -6 % divisor }
    `
    )
    expect(result.status, result.reason).toBe("sat")
    expect(result.counterexamples).toContainEqual(expect.objectContaining({ functionName: "negativeZero", confirmedObligation: true, replayed: true }))
  })

  test.skipIf(!native)("keeps Float64 rounding for an immutable unsafe integer", async () => {
    const result = await verify(
      "rounded-constant-sum",
      String.raw`
      const limit = 9007199254740992
      //@ requires n === 1
      //@ ensures \result
      export function grows(n: number): boolean { return limit + n > limit }
    `
    )
    expect(result.status, result.reason).toBe("sat")
    expect(result.verifiedFunctions).toEqual([])
    expect(result.counterexamples).toContainEqual(expect.objectContaining({ functionName: "grows", confirmedObligation: true, replayed: true }))
  })
})
