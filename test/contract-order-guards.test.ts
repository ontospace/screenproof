import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const check = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath: "numbers.ts", resolveImports: false, timeoutMs: 15_000 })

describe("native numeric domain preservation", () => {
  it("rounds integral operations at the precision boundary even in the order model", async () => {
    const source = String.raw`
      //@ requires Number.isSafeInteger(n)
      //@ ensures \result > n+1
      function plus(n:number, v:number[]):number {
        return (v.length>0 && v[0]!>0)?n+2:n+2
      }
    `
    const result = await check(source)
    expect(result.status).toBe("sat")
    expect(result.findings[0]?.counterexample).toContain("n = 9007199254740991")
    expect(result.findings[0]?.counterexample).toContain("result = 9007199254740992")
    const guarded = await check(source.replace("Number.isSafeInteger(n)", "Number.isSafeInteger(n) && n < Number.MAX_SAFE_INTEGER"))
    expect(guarded.status).toBe("verified")
  }, 30000)
  it("keeps a fractional record payload distinct from its identity across assignments", async () => {
    const source = String.raw`
      type C={n:number}
      //@ ensures \result === (b.n>=1)
      function inspect(a:C,b:C):boolean{a.n=0;return b.n>0}
    `
    const result = await check(source)
    expect(result.status).toBe("sat")
    expect(result.counterexamples[0]?.bindings).toContain('b = {"n": 0.5}')
    const correct = await check(source.replace("b.n>=1", "b.n>0"))
    expect(correct.status).toBe("verified")
    expect(correct.dfySource).toContain("spRef")
  }, 30000)
  it("cannot lose Number semantics when an unrelated string operation enters a method", async () => {
    const source = String.raw`
      //@ ensures \result == (n >= 1)
      function positive(n:number,s:string):boolean {const x=s.trim();return n>0}
    `
    const result = await check(source)
    expect(result.status).toBe("sat")
    expect(result.counterexamples[0]?.bindings).toContain("n = 0.5")
    expect((await check(source.replace("n >= 1", "n > 0"))).status).toBe("verified")
  }, 30000)
  it("tracks truthy length and preserves IEEE values in a slice", async () => {
    const source = String.raw`
      //@ ensures \result
      function total(a:number[]):boolean {
        const b=a.slice(0)
        return !b.length || b[0]!>=1 || b[0]!<=0
      }
    `
    const result = await check(source.replace("//@ ensures", "//@ requires a.length === 1 && Number.isNaN(a[0]!)\n      //@ ensures"))
    expect(result.status).toBe("sat")
    expect(result.counterexamples[0]?.bindings).toContain("a = [NaN]")
    const denseOnly = source.replace("b[0]!>=1", "Number.isNaN(b[0]!) || b[0]!>0")
    const sparse = await check(denseOnly)
    expect(sparse.status).toBe("sat")
    expect(sparse.counterexamples[0]?.replayed).toBe(true)
    expect(sparse.counterexamples[0]?.bindings).toContain("new Array(")
    const corrected = source.replace("b[0]!>=1", "b[0] === undefined || Number.isNaN(b[0]!) || b[0]!>0")
    expect((await check(corrected)).status).toBe("verified")
  }, 30000)
  it("does not silently switch to integers if an aggregate operation is unsupported", async () => {
    const source = String.raw`
      //@ ensures \result == (p >= 1)
      function test(p:number,s:string[]):boolean {
        const n=s.filter(x=> x.length>0)
        return p>0
      }
    `
    const result = await check(source)
    expect(result.status).not.toBe("verified")
    expect(result.receipt).toBeUndefined()
  })
})
