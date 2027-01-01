import { describe, expect, test } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath: "feasibility-replay.ts", backend: "native", timeoutMs: 10_000, resolveImports: false })

const phases = String.raw`
type Phase = { kind: "idle" } | { kind: "payload"; x: number; y: number } | { kind: "fired" } | { kind: "released" };
//@ requires first.kind === "idle" && second.kind === "fired" && last.kind === "released"
//@ ensures \result <==> n > 1
export function decide(first: Phase, second: Phase, last: Phase, n: number): boolean {
  return n > 1
}
`

const checkpoints = Array.from({ length: 160 }, (_, i) => `const checkpoint${i} = n`).join("\n")
const floating = String.raw`
  //@ ensures Object.is(\result, n * 2)
  export function scale(n: number): number {
    ${checkpoints}
    return n * 2
  }
`

describe("concrete source feasibility", () => {
  test("finds independent required tags before enumerating their payloads", async () => {
    const result = await verify(phases)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["decide"])
    expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })

    const contradictory = await verify(phases.replace('last.kind === "released"', 'last.kind === "released" && last.kind === "idle"'))
    expect(contradictory.status, contradictory.reason).toBe("unknown")
    expect(contradictory.verifiedFunctions).toEqual([])
    expect(contradictory.reason).toContain("contradictory")
  })

  test("keeps a replay budget for feasibility after speculative Float64 search", async () => {
    const result = await verify(floating)
    expect(result.status, result.reason).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["scale"])
    expect(result.receipt).toMatchObject({ engine: "smt", status: "verified" })

    const wrong = await verify(floating.replace("return n * 2", "return n * 3"))
    expect(wrong.status, wrong.reason).toBe("sat")
    expect(wrong.counterexamples).toContainEqual(expect.objectContaining({ functionName: "scale", confirmedObligation: true, replayed: true }))
  })
})
