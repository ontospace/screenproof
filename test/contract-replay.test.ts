import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { isSortedAsc } from "../src/predicates"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { memberMeta, translateCounterexamples } from "../src/verify/ts-dafny/contract-findings"
import { createReplay } from "../src/verify/ts-dafny/replay-machine"

const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath: "input.ts", timeoutMs: 15_000, resolveImports: false })
const lower = async (source: string) => await lowerTsModule(ts, await parseSource("input.ts", source))
const stale = async (source: string) => {
  const mod = await lower(source)
  const fn = mod.functions[0]!
  return (
    await translateCounterexamples(
      [
        {
          name: fn.dafnyName,
          kind: "method",
          outcome: "Errors",
          failures: ["a postcondition could not be proved on this return path"],
          counterexample: "v_7__1 = 17\nres_2__1 = false",
        },
      ],
      new Map([[fn.dafnyName, memberMeta(fn)]]),
      mod
    )
  )[0]!
}

describe("replay of failed Bayleaf obligations", () => {
  it("does not treat a stale solver assignment as a source counterexample", async () => {
    const c = await stale(String.raw`
      //@ requires text === "a"
      //@ ensures \result
      function eachX(text:string):boolean { return text.length > 0 }
    `)
    expect(c.hasRawCounterexample).toBe(true)
    expect(c.replayed).toBeUndefined()
    expect(c.bindings).toBeUndefined()
  })
  it("reconstructs actual return values after a loop", async () => {
    const result = await verify(String.raw`
      //@ requires text === "a"
      //@ ensures !\result
      function eachX(text:string):boolean {
        let i=0
        while(i<text.length) {
          //@ invariant 0 <= i && i <= text.length
          i++
        }
        return i === 1
      }
    `)
    expect(result.status).toBe("sat")
    expect(result.counterexamples[0]).toMatchObject({ bindings: 'text = "a", result = true', replayed: true })
  })
  it("replays a failed loop invariant at its source line", async () => {
    const result = await verify(String.raw`
      function sorted(items:readonly number[]):boolean {
        //@ ensures \result == forall(i, 1<=i && i<items.length ==> items[i-1] <= items[i])
        if(items.length<=1)return true
        for(let i=1;i<items.length;i++){
          //@ invariant 1 <= i && i <= items.length
          //@ invariant forall(k, 1<=k && k<i ==> items[k-1] <= items[k])
          if(items[i-1]! > items[i]!)return false
        }
        return true
      }
    `)
    expect(result.status).toBe("sat")
    expect(result.counterexamples[0]).toMatchObject({ line: 7, replayed: true })
    expect(result.counterexamples[0]?.bindings).toContain("NaN")
    expect(result.counterexamples[0]?.message).toContain("after 1 loop iteration")
    expect(isSortedAsc([NaN, NaN])).toBe(false)
    expect(isSortedAsc([Infinity, NaN])).toBe(false)
    expect(isSortedAsc([-Infinity, -0, 0, Infinity])).toBe(true)
    expect(isSortedAsc([NaN])).toBe(true)
  })
  it("checks entry even for a loop with no iterations", async () => {
    const result = await verify(String.raw`
      //@ requires xs.length === 0
      //@ ensures \result
      function scan(xs:string[]):boolean {
        let i=0
        while(i<xs.length){
          //@ invariant 0 < i && i <= xs.length
          i++
        }
        return true
      }
    `)
    expect(result.status).toBe("sat")
    expect(result.counterexamples[0]?.message).toContain("on loop entry")
    expect(result.counterexamples[0]?.bindings).toBe("xs = []")
  })
  it("keeps reference identity and payloads separate through a write", async () => {
    const source = String.raw`
     interface Cell { live:boolean }
     //@ requires !a.live
     //@ ensures old(a) === a
     //@ ensures old(a.live) === false
     //@ ensures a.live === old(a.live)
     export function enable(a:Cell):boolean {
       a.live=true
       return a.live
     }
    `
    const mod = await lower(source)
    const fn = mod.sourceFunctions!.get("enable")!
    expect(createReplay(mod).attempt(fn, [{ live: false }])).toMatchObject({ kind: "postcondition", index: 2, value: true })
    const result = await verify(source)
    expect(result.status).toBe("sat")
    expect(result.counterexamples[0]?.message).toContain("a.live === old(a.live)")
    expect(result.counterexamples[0]?.bindings).toBe('a = {"live": false}, result = true')
  })
  it("prints the shared reference when the two inputs must alias", async () => {
    const result = await stale(String.raw`
     interface Cell { live:boolean }
     //@ requires a === b && !a.live
     //@ ensures !b.live
     function enable(a:Cell,b:Cell):boolean { a.live=true; return b.live }
    `)
    expect(result.replayed).toBe(true)
    expect(result.bindings).toBe('a = {"live": false}, b = a, result = true')
  })

  it("distinguishes signed zero when detecting reachable cycles", async () => {
    const mod = await lower(String.raw`
      //@ ensures \result
      function oscillate(x:number):boolean {
        while (x===0) { x = -x }
        return true
      }
    `)
    const fn = mod.sourceFunctions!.get("oscillate")!
    expect(createReplay(mod).attempt(fn, [0], false, true)).toMatchObject({ kind: "cycle", previousIteration: 0, iteration: 2 })
    expect(createReplay(mod).attempt(fn, [1], false, true)).toBeUndefined()
  })
  it("translates genuine failed helper requirements only after entry is feasible", async () => {
    const mod = await lower(String.raw`
      //@ requires ok
      function inner(ok:boolean):boolean { return true }
      //@ requires flag
      //@ ensures \result
      function outer(flag:boolean):boolean { return inner(!flag) }
    `)
    const fn = mod.sourceFunctions!.get("outer")!
    const machine = createReplay(mod)
    expect(() => machine.attempt(fn, [false])).toThrow()
    expect(machine.attempt(fn, [true])).toMatchObject({ kind: "precondition", callee: "inner", requirement: "ok" })
  })
})
