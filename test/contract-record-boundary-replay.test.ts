import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/textual.ts"
const check = (code: string) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false })
const select = String.raw`type Item = {title:string,year:string,id:string,author:string,url:string,start:number,duration:number}
export function selected(items:readonly Item[],ready:boolean,paused:boolean):Item[] {
  //@ ensures \result.length <= items.length
  //@ ensures forall(k, 0<=k && k<\result.length ==> \result[k].duration <= Number.MAX_SAFE_INTEGER)
  const acc:Item[]=[]
  if (!ready || paused) return acc
  for (let i=0;i<items.length;i++){
    //@ invariant 0<=i && i<=items.length
    //@ invariant acc.length <= i
    //@ invariant forall(k, 0<=k && k<acc.length ==> acc[k].duration <= Number.MAX_SAFE_INTEGER)
    //@ decreases items.length-i
    const next=items[i]
    if(next!==undefined && next.duration>0 && next.duration<=Number.MAX_SAFE_INTEGER)acc.push(next)
  }
  return acc
}`

it("proves the bound on all emitted records even across holes and early returns", async () => {
  const proof = await check(select)
  expect(proof.status, proof.reason).toBe("verified")
  expect(proof.verifiedFunctions).toEqual(["selected"])
  expect(proof.receipt).toMatchObject({ status: "verified", engine: "bayleaf", ruleId: "ts-dafny/contract" })
  expect(proof.members).toContainEqual(expect.objectContaining({ name: "SP_Textual_Order.selected", kind: "correctness", outcome: "Correct" }))
})
it("replays a nonfinite numeric field on the enabled path of a wide-record filter", async () => {
  const wrong = select.replace(" && next.duration<=Number.MAX_SAFE_INTEGER", "")
  const failure = await check(wrong)
  expect(failure.status, failure.reason).toBe("sat")
  expect(failure.verifiedFunctions).toEqual([])
  expect(failure.receipt).toBeUndefined()
  const item = { title: "ß", year: "ß", id: "ß", author: "ß", url: "ß", start: Infinity, duration: Infinity }
  const bindings = 'items = [{"title": "ß", "year": "ß", "id": "ß", "author": "ß", "url": "ß", "start": Infinity, "duration": Infinity}], ready = true, paused = false'
  expect(failure.findings[0]).toMatchObject({ functionName: "selected", filePath, line: 10, ruleId: "ts/contract-violation", level: "smt-proved", counterexample: bindings })
  expect(failure.counterexamples[0]).toMatchObject({ functionName: "selected", filePath, line: 10, replayed: true, confirmedObligation: true, bindings })
  const replay = async (source: string) => {
    const js = await ts.transpileModule(source.replace("export function", "function"), filePath, { target: ts.ScriptTarget.ESNext })
    const out: unknown = new Function("item", `${js}\nreturn selected([item],true,false)`)(item)
    return out
  }
  expect(await replay(select)).toEqual([])
  expect(await replay(wrong)).toEqual([item])
})
