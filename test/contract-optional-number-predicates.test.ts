import { describe, expect, test } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const verify = async (code: string) =>
  verifyTsModuleWithBayleaf(code, {
    filePath: "optional-number-predicates.ts",
    backend: "native",
    timeoutMs: 6_000,
    resolveImports: false,
  })

const permit = String.raw`
  //@ requires maxUses === null || Number.isSafeInteger(maxUses)
  //@ requires Number.isSafeInteger(uses) && 0 <= uses && uses < 9007199254740991
  //@ ensures \result && maxUses !== null ==> uses + 1 <= maxUses
  export function permit(maxUses: number | null, uses: number): boolean {
    return maxUses === null || uses < maxUses
  }
`

const absent = String.raw`
  //@ ensures amount === null || amount === undefined ==> !\result
  export function isCount(amount: number | null | undefined): boolean {
    return Number.isSafeInteger(amount)
  }
`

describe("Number predicates on optional numeric operands", () => {
  test("uses an absent-or-safe-integer contract without a type mismatch", async () => {
    const result = await verify(permit)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["permit"])
    expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    expect(result.dfySource).toContain("maxUses.Some?")
    expect(result.dfySource).toContain("maxUses.value")
  })

  test("rejects absence and detects a fallback that treats it as an integer", async () => {
    const result = await verify(absent)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["isCount"])
    const broken = await verify(absent.replace("Number.isSafeInteger(amount)", "Number.isSafeInteger(amount ?? 0)"))
    expect(broken.status, broken.reason).toBe("sat")
    expect(broken.counterexamples).toContainEqual(
      expect.objectContaining({
        functionName: "isCount",
        confirmedObligation: true,
        replayed: true,
        bindings: expect.stringMatching(/amount = (null|undefined), result = true/),
      })
    )
  })
})
