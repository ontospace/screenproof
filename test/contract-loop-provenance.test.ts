import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const native = findBayleafBinary() !== undefined
const filePath = "src/loop-provenance.ts"
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { ts, filePath, backend: "native", timeoutMs: 12_000 })

const source = (copy: string, active: string, dense = true) => String.raw`
  interface Item { active: boolean; flags?: boolean[] }
  ${dense ? "//@ requires forall(k: nat, k < input.length ==> input[k] !== undefined)" : ""}
  //@ ensures \result !== input
  //@ ensures \result.length === input.length
  //@ ensures forall(j: nat, j < input.length ==> \result[j].flags === input[j].flags && \result[j].active)
  export function activate(input: Item[]): Item[] {
    const output = ${copy}
    for (let i = 0; i < input.length; i++) {
      //@ invariant 0 <= i && i <= input.length && output.length == input.length
      //@ invariant forall(j: nat, j < input.length ==> output[j].flags === input[j].flags)
      //@ invariant forall(j: nat, j < i ==> output[j].active)
      output[i] = { ...output[i]!, active: ${active} }
    }
    return output
  }
`

describe("loop reference provenance", () => {
  it.skipIf(!native)(
    "keeps a shallow-copy identity distinct from objects inside copied elements",
    async () => {
      const verified = await verify(source("[...input]", "true"))
      expect(verified.status, verified.reason).toBe("verified")
      expect(verified.verifiedFunctions).toEqual(["activate"])
      expect(verified.findings).toEqual([])
      expect(verified.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      expect(verified.dfySource).toMatch(/invariant \(spRef\w+\.0 == -4\)/)
      expect(verified.dfySource).toMatch(/invariant .*\.1\[.*\]\.1 >= 0/)
      const renamed = await verify(source("input.slice()", "true").replaceAll("output", "snapshot"))
      expect(renamed.status, renamed.reason).toBe("verified")
      expect(renamed.verifiedFunctions).toEqual(["activate"])
      const wrong = await verify(source("[...input]", "false"))
      expect(wrong.status, wrong.reason).toBe("sat")
      expect(wrong.verifiedFunctions).toEqual([])
      expect(wrong.findings).toContainEqual(
        expect.objectContaining({
          ruleId: "ts/contract-violation",
          functionName: "activate",
          filePath,
          severity: "error",
          level: "smt-proved",
          counterexample: expect.stringContaining("input = ["),
        })
      )
      const input = [{ active: false, flags: [true] }]
      const result = [...input]
      result[0] = { ...result[0]!, active: false }
      expect(result[0]!.flags).toBe(input[0]!.flags)
      expect(result[0]!.active).toBe(false)
    },
    45_000
  )

  it.skipIf(!native)(
    "replays the undefined field access on a sparse input",
    async () => {
      const sparse = await verify(source("[...input]", "true", false))
      expect(sparse.status, sparse.reason).toBe("sat")
      expect(sparse.verifiedFunctions).toEqual([])
      expect(sparse.findings).toContainEqual(
        expect.objectContaining({
          ruleId: "ts/contract-violation",
          functionName: "activate",
          filePath,
          severity: "error",
          level: "property-checked",
          message: expect.stringContaining("property .flags on undefined"),
          counterexample: expect.stringContaining("new Array(1)"),
        })
      )
      const input = new Array<{ active: boolean; flags?: boolean[] }>(1)
      expect(() => input[0]!.flags).toThrow(TypeError)
    },
    30_000
  )
})
