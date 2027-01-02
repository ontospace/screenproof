import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "lib/select.ts"
const files = new Map([
  ["lib/entries.ts", "export const columns=<T>(table:Record<string,T>):string[]=>Object.keys(table)"],
  [
    "lib/options.ts",
    String.raw`import {columns} from "./entries"
 export function fields<T>(table:Record<string,T>|undefined):string[]{
   //@ ensures table===undefined ==> \result.length===0
   return table===undefined || table===null ? [] : columns(table)
 }`,
  ],
])
const verify = async (src: string) => verifyTsModuleWithBayleaf(src, { ts, files, filePath, backend: "native", timeoutMs: 15000 })
const filter = String.raw`import {fields as namesOf} from "./options"
interface Cell {visible?:boolean; extra?:Record<string,string>}
interface Shape { entries?:Record<string,Cell>; score?:number }

function matches(label:string):boolean{
  //@ ensures label.length>2 && label.endsWith("Id") ==> \result
  const tails=["Id","Owner"]
  for(let i=0;i<tails.length;i++){
    //@ invariant 0<=i && i<=tails.length
    //@ invariant i>=1 ==> !(label.length>2 && label.endsWith("Id"))
    const tail=tails[i]!
    if(label.length>tail.length && label.endsWith(tail))return true
  }
  return false
}
function select(data: Shape):string[]{
  //@ ensures \result.length<=namesOf(data.entries).length
  //@ ensures forall(i:nat,i<\result.length ==> namesOf(data.entries).includes(\result[i]))
  const names=namesOf(data.entries)
  const resultNames:string[]=[]
  for(let index=0;index<names.length;index++){
    //@ invariant 0<=index && index<=names.length
    //@ invariant resultNames.length<=index
    //@ invariant forall(i:nat,i<resultNames.length ==> names.includes(resultNames[i]))
    if(matches(names[index]!))resultNames.push(names[index]!)
  }
  return resultNames
}`

describe("loops over keys", () => {
  it("checks a method predicate, nested generic calls and separation of the output array", async () => {
    const ok = await verify(filter)
    expect(ok.status, ok.reason).toBe("verified")
    expect(ok.verifiedFunctions).toEqual(["matches", "select"])
    expect(ok.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    expect(ok.findings).toEqual([])
    expect(ok.trustBoundary).toEqual([])
    expect(ok.dfySource).toContain("SpKeySnapshot(data.entries.value")
    expect(ok.dfySource).toMatch(/spCallResult_\d+ := SpObjectKeys\(spCallArg_\d+, spRef_\d+\.\d+\)/)
    expect(ok.dfySource).toMatch(/var spPredicate_\d+: bool := matches\(/)
    expect(ok.dfySource).toMatch(/assert \(spRef_\d+ != spRef_\d+\)/)
    expect(ok.dfySource).toContain("forall spTypeItem")
    const bad = await verify(filter.replace("const resultNames", 'if(names.length===0)return ["unexpected"]\n const resultNames'))
    expect(bad.status, bad.reason).toBe("sat")
    expect(bad.verifiedFunctions).toEqual(["matches"])
    expect(bad.findings).toContainEqual(expect.objectContaining({ functionName: "select", filePath, ruleId: "ts/contract-violation", level: "smt-proved" }))
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "select", confirmedObligation: true, replayed: true })
    expect(bad.counterexamples[0]?.bindings).toContain('result = ["unexpected"]')
    const replay = (entries?: Record<string, boolean>) => (Object.keys(entries ?? {}).length === 0 ? ["unexpected"] : [])
    expect(replay().length).toBeGreaterThan(Object.keys({}).length)
  }, 45000)
  it("reads child key metadata when a map value becomes the receiver", async () => {
    const source = String.raw`//@ requires Object.keys(rows).includes("one")
   //@ ensures \result.length===Object.keys(rows["one"]).length
   function nested(rows:Record<string,Record<string,boolean>>):string[]{
      const entry=rows["one"]
      return Object.keys(entry)
   }`
    const ok = await verify(source)
    expect(ok.status, ok.reason).toBe("verified")
    expect(ok.verifiedFunctions).toEqual(["nested"])
    expect(ok.dfySource).toMatch(/SpKeySnapshot\(rows\[spRef_\d+\]/)
  }, 30000)
})
