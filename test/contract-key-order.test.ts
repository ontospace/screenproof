import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/key-order.ts"
const prove = async (source: string) => {
  const r = await verifyTsModuleWithBayleaf(source, { filePath, backend: "native" })
  expect(r.status, r.reason).toBe("verified")
  expect(r.verifiedFunctions).toEqual(["check"])
  expect(r.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(r.findings).toEqual([])
  return r.dfySource
}
const fail = async (source: string) => {
  const r = await verifyTsModuleWithBayleaf(source, { filePath, backend: "native" })
  expect(r.status, r.reason).toBe("sat")
  expect(r.findings[0]).toMatchObject({ level: "smt-proved", ruleId: "ts/contract-violation", functionName: "check", filePath })
  expect(r.counterexamples[0]).toMatchObject({ replayed: true, confirmedObligation: true })
  return r.counterexamples[0]?.bindings
}

describe("JavaScript dictionary enumeration", () => {
  it("keeps all nested record refinements when projecting a map's keys", async () => {
    const source = String.raw`interface Item { kind: "draft"|"live"; visible?:boolean }
    //@ requires Object.keys(items).includes("selected")
    //@ ensures \result
    function check(items:Record<string,Item>):boolean {
      const selected=items["selected"]
      return (selected.kind==="draft"||selected.kind==="live") && selected.visible!==null
    }`
    const model = await prove(source)
    expect(model).toContain("SpKeySnapshot(items")
    expect(model).toContain("forall spTypeItem")
    expect(await fail(source.replace('selected.kind==="draft"||', ""))).toContain('"selected"')
  }, 30000)

  it("retains __proto__ and first insertion, last value and canonical array indices", async () => {
    const program = String.raw`//@ ensures \result
    function check():boolean{
      const m:Map<string,boolean>=new Map([["z",false],["10",true],["01",true],["__proto__",false],["4294967295",true],["2",false],["4294967294",true],["-0",true],["__proto__",true]])
      const data=Object.fromEntries(m)
      const names=Object.keys(data)
      return data.__proto__ && names.length===8 && names[0]==="2" && names[1]==="10" && names[2]==="4294967294" &&
        names[3]==="z" && names[4]==="01" && names[5]==="__proto__" && names[6]==="4294967295" && names[7]==="-0"
    }`
    expect(await prove(program)).toContain('["2", "10", "4294967294", "z", "01", "__proto__", "4294967295", "-0"]')
    await fail(program.replace('["__proto__",true]', '["__proto__",false]'))
    const keys = ["z", "10", "01", "__proto__", "4294967295", "2", "4294967294", "-0", "__proto__"]
    const out = Object.fromEntries(keys.map((key, i) => [key, i]))
    expect(Object.keys(out)).toEqual(["2", "10", "4294967294", "z", "01", "__proto__", "4294967295", "-0"])
    expect(Object.getOwnPropertyDescriptor(out, "__proto__")?.value).toBe(8)
  }, 30000)

  it("orders computed keys before strings only when they are array indices", async () => {
    const program = String.raw`//@ requires key === "4294967294" || key === "4294967295"
    //@ ensures \result
    function check(key:string):boolean{
      const data:Map<string,boolean>=new Map([["first",true]])
      data.set(key,true)
      const names=Object.keys(Object.fromEntries(data))
      return names[0] === (key==="4294967294"?key:"first")
    }`
    expect(await prove(program)).toContain("SpInsertKey(")
    expect(await fail(program.replace('?key:"first"', "?key:key"))).toContain('key = "4294967295"')
  }, 30000)

  it("separates a copied key snapshot from a live alias after delete and reinsertion", async () => {
    const program = String.raw`//@ ensures \result
    function check():boolean{
      const data: Map<string,boolean> = new Map([["a",true],["b",false]])
      const before=Object.fromEntries(data)
      const alias=data
      alias.delete("a")
      data.set("a",true)
      const after=Object.fromEntries(alias)
      return Object.keys(before)[0]==="a" && Object.keys(after)[0]==="b"
    }`
    expect(await prove(program)).toContain("SpDeleteKey(")
    await fail(program.replace('alias.delete("a")', 'alias.set("a",false)'))
    const data = new Map([
      ["a", true],
      ["b", false],
    ])
    const before = Object.fromEntries(data)
    const alias = data
    alias.delete("a")
    data.set("a", true)
    expect([Object.keys(before), Object.keys(Object.fromEntries(alias))]).toEqual([
      ["a", "b"],
      ["b", "a"],
    ])
  }, 30000)

  it("does not identify enumeration with inherited lookup, nonenumerable ownership or a shadowed intrinsic", async () => {
    const subject = String.raw`//@ ensures \result
      function inherited(x:Record<string,boolean>):boolean{return ("toString" in x)===Object.keys(x).includes("toString")}
      //@ ensures \result
      function hidden(x:Record<string,boolean>):boolean{return Object.hasOwn(x,"a")===Object.keys(x).includes("a")}
      //@ ensures \result
      function forged(Object:{keys:(x:Record<string,boolean>)=>string[]},x:Record<string,boolean>):boolean{return Object.keys(x).length===0}`
    const r = await verifyTsModuleWithBayleaf(subject, { filePath, backend: "native" })
    expect(r.status, r.reason).toBe("unknown")
    expect(r.verifiedFunctions).toEqual([])
    expect(
      r.findings
        .filter((f) => f.severity === "inconclusive")
        .map((f) => f.functionName)
        .sort()
    ).toEqual(["forged", "hidden", "inherited"])
    expect(r.receipt).toBeUndefined()
    const own = Object.defineProperty({}, "a", { value: true, enumerable: false })
    expect(["toString" in own, Object.hasOwn(own, "a"), Object.keys(own)]).toEqual([true, true, []])
  }, 20000)
})
