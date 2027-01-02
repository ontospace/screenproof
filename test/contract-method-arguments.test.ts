import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "read.ts"
const check = async (source: string, library?: string) =>
  verifyTsModuleWithBayleaf(source, { filePath, ts, backend: "native", ...(library ? { files: new Map([["units.ts", library]]) } : {}) })
const reads = String.raw`import { units as labels } from "./units"
export function accepts(text:string):boolean {
 //@ ensures \result == (text=="mm" || text=="cm")
 return labels.includes(text)
}`
const inventory = 'export const units: readonly string[] = Object.freeze(["mm","cm"])'
const chain = String.raw`
function skip(text:string,p:number):number {
 //@ requires Number.isSafeInteger(p)
 //@ requires 0<=p && p<=text.length
 //@ ensures Number.isSafeInteger(\result)
 //@ ensures p<=\result && \result<=text.length
 let k=p
 while(k<text.length){
  //@ invariant Number.isSafeInteger(k)
  //@ invariant p<=k && k<=text.length
  //@ decreases text.length-k
  k=k+1
 }
 return k
}
function ready(text:string,p:number):boolean {
 //@ requires Number.isSafeInteger(p)
 //@ requires 0<=p && p<text.length
 //@ ensures \result ==> p<text.length
 let i=p
 while(i<text.length){
  //@ invariant Number.isSafeInteger(i)
  //@ invariant p<=i && i<=text.length
  //@ decreases text.length-i
  i=i+1
 }
 return i>p
}
export function scan(s:string):number{
 //@ ensures 0<=\result && \result<=s.length
 if(s.length>0 && ready(s,0)) return skip(s,skip(s,0))
 return 0
}`

describe("ordered method calls and constant sequences", () => {
  it("checks nested method preconditions on the active short-circuit branch", async () => {
    const positive = await check(chain)
    expect(positive.status, positive.reason).toBe("verified")
    expect(positive.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
    expect(positive.verifiedFunctions?.toSorted()).toEqual(["ready", "scan", "skip"])
    expect(positive.dfySource).toMatch(/if spCondition_\d+ \{\s+var spPredicate_\d+: bool := ready\(s, 0\)/)
    expect(positive.dfySource).toMatch(/var (spValue_\d+): int := skip\(s, 0\);\s+result := skip\(s, \1\)/)
    const wrong = await check(chain.replace("s.length>0", "s.length>=0"))
    expect(wrong.status, wrong.reason).toBe("sat")
    expect(wrong.findings[0]).toMatchObject({ filePath, functionName: "scan", ruleId: "ts/contract-violation", level: "property-checked" })
    expect(wrong.counterexamples[0]).toMatchObject({ functionName: "scan", confirmedObligation: true, replayed: true })
    expect(wrong.counterexamples[0]?.bindings).toContain('s = ""')
    expect(wrong.receipt).toBeUndefined()
  })
  it("follows the actual freeze binding across imports and direct aliases", async () => {
    for (const lib of [inventory, "const builtins=Object; const {freeze:lock}=builtins; " + inventory.replace("Object.freeze", "lock")]) {
      const result = await check(reads, lib)
      expect(result.status, result.reason).toBe("verified")
      expect(result.verifiedFunctions).toEqual(["accepts"])
      expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
      expect(result.dfySource).toContain('["mm", "cm"]')
    }
    const wrong = await check(reads, inventory.replace('"cm"', '"m"'))
    expect(wrong.status, wrong.reason).toBe("sat")
    expect(wrong.findings[0]).toMatchObject({ filePath, functionName: "accepts", ruleId: "ts/contract-violation", level: "smt-proved" })
    expect(wrong.counterexamples[0]).toMatchObject({ functionName: "accepts", confirmedObligation: true, replayed: true })
    expect(wrong.receipt).toBeUndefined()
    expect(Object.freeze(["mm", "m"]).includes("cm")).toBe(false)
  })
  it("does not treat a shadowed call, exported writable array, holes or nested objects as fixed primitive slots", async () => {
    for (const library of [
      "const Object={freeze:(xs:string[])=>xs.slice(1)}; " + inventory,
      inventory.replace('Object.freeze(["mm","cm"])', '["mm","cm"]'),
      inventory.replace('["mm","cm"]', '["mm",,"cm"]'),
      'export const units = Object.freeze([{unit:"cm"}])',
    ]) {
      const result = await check(reads, library)
      expect(result.status, result.reason).toBe("unknown")
      expect(result.verifiedFunctions).toEqual([])
      expect(result.receipt).toBeUndefined()
      expect(result.findings[0]).toMatchObject({ filePath, functionName: "accepts", severity: "inconclusive" })
    }
  })
})
