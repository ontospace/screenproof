import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "lib/labels.ts"
const verify = async (text: string, files?: Map<string, string>) => verifyTsModuleWithBayleaf(text, { ts, filePath, backend: "native", ...(files ? { files } : {}) })
const proved = async (source: string, name: string, files?: Map<string, string>) => {
  const r = await verify(source, files)
  expect(r.status, r.reason).toBe("verified")
  expect(r.verifiedFunctions).toEqual([name])
  expect(r.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(r.findings).toEqual([])
  return r.dfySource
}
const rejected = async (source: string, name: string) => {
  const r = await verify(source)
  expect(r.status, r.reason).toBe("sat")
  expect(r.receipt).toBeUndefined()
  expect(r.verifiedFunctions).toEqual([])
  expect(r.findings[0]).toMatchObject({ ruleId: "ts/contract-violation", functionName: name, filePath, level: "property-checked" })
  expect(r.counterexamples[0]).toMatchObject({ functionName: name, confirmedObligation: true, replayed: true })
  return r.counterexamples[0]?.bindings
}

const labels = String.raw`export type Label = "quiet" | "alert"
export type Cell = {label?:Label; content:string; position:number}
export const annotate=(cells:Cell[],labels:Map<number,Label>): Cell[]=>{
  //@ ensures \result.length == cells.length
  return cells.map((item, offset)=>{
    const tag = labels.get(offset)
    return tag === undefined ? item : {...item,label:tag}
  })
}`

describe("indexed array transformations", () => {
  it("checks a lexical map lookup, guarded record copy and the imported call", async () => {
    const dfy = await proved(labels, "annotate")
    expect(dfy).toMatch(/seq\(\|cells\|, spK_\d+ requires/)
    expect(dfy).toMatch(/cells\[spK_\d+\]\.Some\?/)
    expect(dfy).toMatch(/MapGet\(labels, \(spK_\d+ \* 18446744073709551616\)\)/)
    const files = new Map([["lib/marks.ts", labels]])
    const consume = String.raw`import {type Cell,type Label,annotate as apply} from "./marks"
export function finish(rows:Cell[],tags:Map<number,Label>):Cell[]{
 //@ ensures \result.length == rows.length
 return apply(rows,tags)
}`
    await proved(consume, "finish", files)
    const wrong = labels.replace("return cells.map", 'if(!cells.length)return [{content:"bad",position:0}]\n  return cells.map')
    expect(await rejected(wrong, "annotate")).toContain("cells = []")
    const replay = (cells: { content: string; position: number }[], tags: Map<number, string>) => {
      if (!cells.length) return [{ content: "bad", position: 0 }]
      return cells.map((cell, offset) => {
        const tag = tags.get(offset)
        return tag === undefined ? cell : { ...cell, label: tag }
      })
    }
    expect(replay([], new Map())).toEqual([{ content: "bad", position: 0 }])
  })
  it("preserves a hole, invokes the callback on an own undefined and binds the index locally", async () => {
    const body = String.raw`function normalize(xs:(string|undefined)[],offset:string): string[]{
 //@ ensures \result.length==xs.length
 //@ ensures xs.length>0 ==> (Object.hasOwn(\result,0) == Object.hasOwn(xs,0))
 //@ ensures xs.length>0 && Object.hasOwn(xs,0) && xs[0]===undefined ==> \result[0]==="first"
 return xs.map((text,offset)=>{
   const label=offset===0?"first":"later"
   return text===undefined?label:text
 })
}`
    await proved(body, "normalize")
    expect(await rejected(body.replace('?"first"', '?"wrong"'), "normalize")).toContain("undefined")
    const xs = new Array<string | undefined>(2)
    xs[0] = undefined
    const mapped = xs.map((text, i) => (text === undefined ? (i === 0 ? "first" : "later") : text))
    expect([mapped[0], Object.hasOwn(mapped, 1)]).toEqual(["first", false])
  })
  it("rejects unsupported effects, shadowed reads before initialization and async callbacks", async () => {
    const shell = String.raw`function transform(xs:string[]):string[]{
 //@ ensures \result.length==xs.length
 return xs.map((x,i)=>{ const result=x; return result })
}`
    for (const unsupported of [
      shell.replace("const result=x", "xs.push(x); const result=x"),
      shell.replace("const result=x", "const result=result"),
      shell.replace("(x,i)", "async (x,i)"),
    ]) {
      const r = await verify(unsupported)
      expect(r.status, r.reason).toBe("unknown")
      expect(r.receipt).toBeUndefined()
      expect(r.verifiedFunctions).toEqual([])
      expect(r.findings[0]).toMatchObject({ severity: "inconclusive", functionName: "transform", filePath })
    }
  })
})
