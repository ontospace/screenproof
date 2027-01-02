import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath: "mixed.ts", timeoutMs: 15_000, resolveImports: false })

describe("per-contract dependency closure", () => {
  it("retains the proved sibling without certifying the file when type resolution fails", async () => {
    const result = await verify(String.raw`
      function keep(b:boolean):boolean {
        //@ ensures \result == b
        return b
      }
      function unresolved(b: MissingView):boolean {
        //@ ensures \result == b.ok
        return b.ok
      }
    `)
    expect(result.verifiedFunctions).toEqual(["keep"])
    expect(result.status).toBe("unknown")
    expect(result.receipt).toBeUndefined()
    expect(result.findings.some((f) => f.functionName === "unresolved")).toBe(true)
  })

  it("never claims a caller when the helper postcondition it used was false", async () => {
    const result = await verify(String.raw`
      function flip(x:boolean):boolean {
        //@ ensures \result == x
        return !x
      }
      function caller(x:boolean):boolean {
        //@ ensures \result == x
        return flip(x)
      }
      function unrelated(x:boolean):boolean {
        //@ ensures \result == x
        return x
      }
    `)
    expect(result.verifiedFunctions).toEqual(["unrelated"])
    expect(result.verifiedCount).toBe(1)
    expect(result.receipt).toBeUndefined()
    expect(result.members.some((m) => m.outcome === "Errors")).toBe(true)
  })

  it("isolates the impossible precondition without erasing a failing neighbor", async () => {
    const result = await verify(String.raw`
      function contradiction(b:boolean):boolean {
        //@ requires b
        //@ requires !b
        //@ ensures \result
        return false
      }
      function wrong(b:boolean):boolean {
        //@ ensures \result == b
        return !b
      }
    `)
    expect(result.findings.some((f) => f.message.includes("Vacuous"))).toBe(true)
    expect(result.members.some((m) => m.name.endsWith(".wrong") && m.outcome === "Errors")).toBe(true)
    expect(result.status).toBe("sat")
    expect(result.receipt).toBeUndefined()
  })

  it("checks a generic signature with a typed probe and keeps it out of the proof count", async () => {
    const result = await verify(String.raw`
      function contains<T>(xs: readonly T[]):boolean {
        //@ requires xs.length > 0
        //@ ensures \result
        return xs.length > 0
      }
    `)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["contains"])
    expect(result.members.every((m) => !m.name.includes("spVac_"))).toBe(true)
  })

  it("combines Bayleaf and Z3 evidence only after both discharge all roots", async () => {
    const result = await verify(String.raw`
      function selected(b:boolean):boolean {
        //@ ensures \result == b
        return b
      }
      function self(x:number):number {
        //@ ensures \result === x || Number.isNaN(x)
        return x
      }
    `)
    expect(result.status).toBe("verified")
    expect(result.verifiedCount).toBe(2)
    expect(result.receipt?.status).toBe("verified")
    expect(result.receipt?.assertionCount).toBeGreaterThanOrEqual(2)
  })
})
