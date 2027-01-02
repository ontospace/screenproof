import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
const filePath = "lib/own-keys.ts"
const check = async (src: string) => verifyTsModuleWithBayleaf(src, { filePath, backend: "native" })
const prove = async (src: string) => {
  const result = await check(src)
  expect(result.status, result.reason).toBe("verified")
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(result.verifiedFunctions).toEqual(["read"])
  expect(result.findings).toEqual([])
  return result.dfySource
}
const reject = async (src: string) => {
  const result = await check(src)
  expect(result.status, result.reason).toBe("sat")
  expect(result.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", level: "smt-proved", functionName: "read", filePath }))
  expect(result.counterexamples[0]).toMatchObject({ confirmedObligation: true, replayed: true, functionName: "read" })
  return result.counterexamples[0]?.bindings
}
describe("enumerating newly constructed data", () => {
  it("observes getter and setter names without evaluating either body or enumerating prototypes and symbols", async () => {
    const program = String.raw`//@ ensures \result
   function read():boolean{
    const keys=Object.keys({__proto__:{base:1},b:true,get title(){throw 1},set state(v:boolean){throw 2},[Symbol.iterator]:3,[Symbol("name")]:1,["__proto__"]:false,10:5,2:8})
    return keys.length===6 && keys[0]==="2" && keys[1]==="10" && keys[2]==="b" && keys[3]==="title" && keys[4]==="state" && keys[5]==="__proto__"
   }`
    expect(await prove(program)).toContain('SpLiteralKeys(["2", "10", "b", "title", "state", "__proto__"])')
    await reject(program.replace('["__proto__"]:false', "shadow:false"))
    const data = {
      b: true,
      get title() {
        throw new Error("accessed")
      },
      set state(_v: boolean) {
        throw new Error("written")
      },
      [Symbol.iterator]: 3,
      [Symbol("name")]: 1,
      ["__proto__"]: false,
      10: 5,
      2: 8,
    }
    Object.setPrototypeOf(data, { base: 1 })
    expect(Object.keys(data)).toEqual(["2", "10", "b", "title", "state", "__proto__"])
  }, 30000)
  it("distinguishes an absent array element from undefined, including an empty domain", async () => {
    const program = String.raw`//@ ensures \result
  function read():boolean{
    const keys=Object.keys([,undefined,,null])
    return keys.length===2 && keys[0]==="1" && keys[1]==="3" && Object.keys({}).length===0
  }`
    expect(await prove(program)).toContain('SpLiteralKeys(["1", "3"])')
    await reject(program.replace("[,undefined,,null]", "[,,,null]"))
    const input = Array.from<undefined | null>({ length: 4 })
    delete input[0]
    delete input[2]
    input[3] = null
    expect(Object.keys(input)).toEqual(["1", "3"])
    delete input[1]
    expect(Object.keys(input)).toEqual(["3"])
  }, 30000)
  it("detects duplicate computed keys and preserves fresh identities", async () => {
    const program = String.raw`//@ ensures \result
  function read(key:string):boolean{
   const names=Object.keys({name:1,[key]:true})
   return names.length===(key==="name"?1:2) && names!==Object.keys({name:1,[key]:true})
  }`
    expect(await prove(program)).toContain("SpInsertKey(")
    expect(await reject(program.replace('key==="name"?1:2', "2"))).toContain('key = "name"')
  }, 30000)
  it("retains initializer and computed-key preconditions even when only the allocation identity is used", async () => {
    const program = String.raw`//@ requires ok
   function key(ok:boolean):string{return "field"}
   //@ ensures \result
   function read(ok:boolean):boolean{return Object.keys({[key(ok)]:true})!==Object.keys({})}`
    expect(await reject(program)).toContain("ok = false")
    expect(await reject(program.replace("[key(ok)]:true", "x:key(ok)"))).toContain("ok = false")
  }, 30000)
  it("requires a resolved Symbol and a closed own-key domain", async () => {
    for (const fn of [
      'function read(Symbol:(name:string)=>string):boolean{return Object.keys({[Symbol("k")]:true}).length===0}',
      "function read(xs:number[]):boolean{return Object.keys(xs).length===xs.length}",
    ]) {
      const result = await check(String.raw`//@ ensures \result
    ${fn}`)
      expect(result.status, result.reason).toBe("unknown")
      expect(result.verifiedFunctions).toEqual([])
      expect(result.findings[0]).toMatchObject({ functionName: "read", filePath, severity: "inconclusive" })
    }
    const xs = Object.assign([true], { tag: "not an index" })
    expect(Object.keys(xs).length).not.toBe(xs.length)
  }, 30000)
})
