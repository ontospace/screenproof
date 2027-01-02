import { describe, it, expect } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
const filePath = "lib/rows.ts"
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath, backend: "native", timeoutMs: 15000 })
const source = String.raw`interface Row{ label?:string; parts?:string[]; groups?:boolean[]; order?:number }
interface Query{ rows?:Record<string,Row>; extra?:Record<string,string> }
const fallback=<T>(entry:T|undefined,other:T):T=>entry===undefined?other:entry
const keys=<T>(data:Record<string,T>|undefined):string[]=>data===undefined?[]:Object.keys(data)
function size(entry:Row):number{
  //@ ensures \result>=0
  const selected=fallback(entry.parts,[])
  const rest=fallback(entry.groups,[])
  return selected.length+rest.length
}
function count(query:Query):number{
  //@ ensures \result>=0 && \result<=keys(query.rows).length
  //@ ensures query.rows===undefined ==> \result===0
  const names=keys(query.rows)
  const rows=query.rows
  if(rows===undefined)return 0
  let groups=0
  for(let n=0;n<names.length;n++){
    //@ invariant 0<=n && n<=names.length
    //@ invariant 0<=groups && groups<=n
    const entry=rows[names[n]!]
    if(size(entry)>0)groups=groups+1
  }
  return groups
}`
describe("counting dictionary values", () => {
  it("proves the key and payload bounds of each iteration, including the absent branch", async () => {
    const ok = await verify(source)
    expect(ok.status, ok.reason).toBe("verified")
    expect(ok.verifiedFunctions).toEqual(["size", "count"])
    expect(ok.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    expect(ok.findings).toEqual([])
    expect(ok.trustBoundary).toEqual([])
    expect(ok.dfySource).toContain("keys[i] in data")
    expect(ok.dfySource).toMatch(/rows\.value\[SpUtf16ExactString\(names\[n\]\)\]/)
    expect(ok.dfySource).toMatch(/query\.rows\.value\[query_spKey\d+\]\.parts\.value\| <= 4294967295/)
    expect(ok.dfySource).toMatch(/:= \(\(2 \* spRef_\d+\) - 1\)/)
    expect(ok.dfySource).not.toMatch(/SpIntegralNumber\(\(\(2 \* spRef_/)
    const bad = await verify(source.replace("if(rows===undefined)return 0", "if(rows===undefined)return 1"))
    expect(bad.status, bad.reason).toBe("sat")
    expect(bad.verifiedFunctions).toEqual(["size"])
    expect(bad.findings).toContainEqual(expect.objectContaining({ functionName: "count", filePath, ruleId: "ts/contract-violation", level: "smt-proved" }))
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "count", confirmedObligation: true, replayed: true })
    expect(bad.counterexamples[0]?.bindings).toContain("result = 1")
    const rows = undefined
    expect(rows === undefined ? 1 : 0).toBeGreaterThan(Object.keys(rows ?? {}).length)
  }, 45000)
  it("preserves the effect on a later alias and distinguishes a separate allocation", async () => {
    const code = String.raw`//@ ensures \result===1
   function echo():number {
     const source:string[]=[]
     const alias=source
     for(let i=0;i<1;i++){
       //@ invariant 0<=i && i<=1
       //@ invariant source.length===i
       //@ invariant alias.length===i
       source.push("tag")
     }
     return alias.length
   }`
    const ok = await verify(code)
    expect(ok.status, ok.reason).toBe("verified")
    expect(ok.verifiedFunctions).toEqual(["echo"])
    expect(ok.dfySource).toMatch(/if \(spRef_\d+ == spRef_\d+\) then/)
    const bad = await verify(code.replace("const alias=source", "const alias:string[]=[]"))
    expect(bad.status, bad.reason).toBe("sat")
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "echo", confirmedObligation: true, replayed: true })
  }, 30000)
})
