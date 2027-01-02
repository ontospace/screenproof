import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { type TsDafnyVerifyResult, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "lib/check.ts"
const helpers = `
  const {keys: enumerate} = Object
  export const fields = <Value>(obj:Record<string,Value>):string[] => enumerate(obj)
  export const copy = <Payload>(pairs:Map<string,Payload>):Record<string,Payload> => Object.fromEntries(pairs)
`
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath, ts, files: new Map([["lib/data.ts", helpers]]), timeoutMs: 15000 })
const verified = (result: TsDafnyVerifyResult, name: string) => {
  expect(result.status, result.reason).toBe("verified")
  expect(result.verifiedFunctions).toEqual([name])
  expect(result.findings).toEqual([])
  expect(result.trustBoundary).toEqual([])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
}
const violation = (result: TsDafnyVerifyResult, name: string) => {
  expect(result.status, result.reason).toBe("sat")
  expect(result.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: name, filePath, level: "smt-proved", severity: "error" }))
  expect(result.counterexamples).toContainEqual(expect.objectContaining({ functionName: name, confirmedObligation: true, replayed: true }))
}

describe("ordered own string keys", () => {
  it("checks the absent branch and the instantiated helper body through an import alias", async () => {
    const program = String.raw`import {fields as names} from "./data"
      export const list=<T>(data:Record<string,T>|undefined): string[]=>{
        //@ ensures data === undefined ==> \result.length === 0
        return data === undefined || data === null ? [] : names(data)
      }`
    const res = await verify(program)
    verified(res, "list")
    expect(res.dfySource).toContain("SpKeySnapshot(data.value")
    expect(res.dfySource).toContain("SpObjectKeys(spCallArg")
    const bad = await verify(program.replace("[] : names", '["unexpected"] : names').replaceAll("<T>", "").replaceAll("string,T", "string,boolean"))
    violation(bad, "list")
    expect(bad.counterexamples[0]?.bindings).toContain("data = undefined")
  }, 30000)

  it("carries size through a fresh object created from a string Map", async () => {
    const program = String.raw`import {fields,copy} from "./data"
      //@ ensures \result.length === pairs.size
      function list(pairs:Map<string,string>):string[]{return fields(copy(pairs))}`
    const res = await verify(program)
    verified(res, "list")
    expect(res.dfySource).toContain("SpFromEntries(spCallArg")
    expect(res.dfySource).toContain("seq<string>")
    const bad = await verify(program.replace("pairs.size", "0"))
    violation(bad, "list")
    expect(bad.counterexamples[0]?.bindings).toContain("new Map([[")
    const pairs = new Map([
      ["__proto__", "a"],
      ["toString", "b"],
      ["__proto__", "c"],
    ])
    const object = Object.fromEntries(pairs)
    expect(Object.keys(object)).toEqual(["__proto__", "toString"])
    expect(Object.getOwnPropertyDescriptor(object, "__proto__")?.value).toBe("c")
  }, 30000)

  it("does not bound the possible keys by a declaration's field names", async () => {
    const result = await verify(String.raw`//@ ensures \result.length === 0
      function empty(record:Record<string,boolean>):string[]{return Object.keys(record)}`)
    violation(result, "empty")
    expect(result.counterexamples[0]?.bindings).toContain('result = [""]')
    const parent = { inherited: 1 }
    const child = Object.create(parent)
    Object.defineProperties(child, {
      hidden: { value: 2 },
      current: {
        enumerable: true,
        get() {
          throw Error("keys must not call getters")
        },
      },
    })
    child[Symbol("tag")] = 3
    expect(Object.keys(child)).toEqual(["current"])
  }, 20000)

  it("preserves the required argument even if only the new array identity is observed", async () => {
    const source = String.raw`//@ ensures \result
      function fresh(data:Record<string,string>|undefined): boolean {
        if (data===undefined)return true
        return Object.keys(data!) !== Object.keys(data!)
      }`
    verified(await verify(source), "fresh")
    const unsafe = await verify(source.replace("if (data===undefined)return true", ""))
    violation(unsafe, "fresh")
    expect(unsafe.counterexamples[0]?.bindings).toContain("data = undefined")
    expect(() => Object.keys(undefined!)).toThrow(TypeError)
  }, 30000)

  it("keeps an unknown receiver inconclusive beside a proved sibling", async () => {
    const result = await verify(String.raw`//@ ensures \result.length === 0
      function unsupported(value:unknown):string[]{return Object.keys(value as object)}
      //@ ensures \result
      function sibling():boolean{return true}`)
    expect(result.status, result.reason).toBe("unknown")
    expect(result.verifiedFunctions).toEqual(["sibling"])
    expect(result.receipt).toBeUndefined()
    expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "unsupported", severity: "inconclusive" }))
  }, 20000)
})
