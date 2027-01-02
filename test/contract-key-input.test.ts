import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { lowerTsModule, verifyTsModuleWithBayleaf, type TsDafnyVerifyResult } from "../src/verify/ts-dafny"

const filePath = "lib/key-input.ts"
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath, ts, backend: "native", timeoutMs: 15000 })
const proof = async (source: string) => {
  const result = await verify(source)
  expect(result.status, result.reason).toBe("verified")
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(result.verifiedFunctions).toEqual(["list"])
  expect(result.findings).toEqual([])
  return result.dfySource
}
const violation = (result: TsDafnyVerifyResult) => {
  expect(result.status, result.reason).toBe("sat")
  expect(result.receipt).toBeUndefined()
  expect(result.findings[0]).toMatchObject({ filePath, functionName: "list", level: "smt-proved", ruleId: "ts/contract-violation" })
  expect(result.counterexamples[0]).toMatchObject({ functionName: "list", confirmedObligation: true, replayed: true })
  return result.counterexamples[0]?.bindings
}
const simple = String.raw`interface Options {
 rows?:Record<string,string>
 enabled?:boolean
 unused?:Record<string,boolean>
 required:string
}
//@ ensures options.rows===undefined ==> \result.length===0
function list(options:Options):string[]{
 const rows=options.rows
 if(rows===undefined)return []
 return Object.keys(rows)
}`
describe("input projections for dictionary observations", () => {
  it("keeps the full source domain for replay, all required data and every selected field", async () => {
    const emitted = await proof(simple)
    expect(emitted).toMatch(/method list\(options: spKeyInput_\d+/)
    expect(emitted).toMatch(/datatype spKeyInput_\d+ = spKeyInput_\d+\(rows: Option<map<string, string>>, required: string, spOwn_rows: bool\)/)
    expect(emitted).toContain("SpKeySnapshot(options.rows.value")
    const mod = await lowerTsModule(ts, await parseSource(filePath, simple))
    expect(mod.sourceFunctions?.get("list")?.params[0]?.type).toMatchObject({ kind: "named", name: "Options" })
    const wrong = await verify(simple.replace("return []", 'return ["wrong"]'))
    const witness = violation(wrong)
    expect(witness).toContain('"required"')
    expect(witness).toContain('result = ["wrong"]')
  }, 30000)

  it("treats a presence test in a contract as an observation, including an own undefined", async () => {
    const source = String.raw`interface Input{ flags:Record<string,boolean>; unused?:string; switchOn?:boolean|undefined }
  //@ requires Object.hasOwn(data,"switchOn") && data.switchOn===undefined
  //@ ensures Object.hasOwn(data,"switchOn") && \result.length===Object.keys(data.flags).length
  function list(data:Input):string[]{return Object.keys(data.flags)}`
    const emitted = await proof(source)
    expect(emitted).toContain("spOwn_switchOn: bool")
    expect(emitted).toContain("requires (data.spOwn_switchOn")
    expect(emitted).not.toContain("spOwn_unused")
    const bad = await verify(source.replace("ensures Object.hasOwn", "ensures !Object.hasOwn"))
    expect(violation(bad)).toContain('"switchOn": undefined')
    const record = { flags: {}, switchOn: undefined }
    expect(Object.hasOwn(record, "switchOn") && record.switchOn === undefined).toBeTrue()
  }, 30000)

  it("does not narrow the verification signature of an escaped or called record", async () => {
    const alias = simple.replace("const rows=options.rows", "const container=options; const rows=container.rows")
    const called = simple + "\nfunction lengthOf(data:Options):number{return list(data).length}"
    for (const source of [alias, called]) {
      const emitted = await proof(source)
      expect(emitted).toContain("method list(options: Options")
      expect(emitted).toContain("spOwn_unused: bool")
    }
  }, 30000)

  it("preserves preconditions that refer to a field outside the enumerated object", async () => {
    const contradictory = simple.replace("//@ ensures", "//@ requires options.enabled===undefined\n//@ requires options.enabled!==undefined\n//@ ensures")
    const result = await verify(contradictory)
    expect(result.status, result.reason).toBe("unknown")
    expect(result.reason).toContain("Vacuous contract rejected")
    expect(result.verifiedFunctions).toEqual([])
    expect(result.receipt).toBeUndefined()
  }, 30000)
})
