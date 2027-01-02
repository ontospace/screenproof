import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/tags.ts"
const check = (code: string) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false })
const source = String.raw`type Item={ tags: Map<number,string> }
export function reads(result:Item):boolean {
  //@ ensures \result === (result.tags.get(0) === "visited")
  return result.tags.get(0) === "visited"
}`

it("binds the method receiver to the parameter named result and the return value to the contract result", async () => {
  const proof = await check(source)
  expect(proof.status, proof.reason).toBe("verified")
  expect(proof.verifiedFunctions).toEqual(["reads"])
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  expect(proof.trustBoundary).toEqual([])
  expect(proof.members).toContainEqual(expect.objectContaining({ name: "SP_Tags_Order.reads_", kind: "well-formedness", outcome: "Correct" }))
  expect(proof.dfySource).toContain('ensures (result == SpUtf16StringEq(MapGet(result_.tags, 0), "visited"))')
  const renamed = await check(source.replaceAll("result.tags", "input.tags").replace("result:Item", "input:Item"))
  expect(renamed.status, renamed.reason).toBe("verified")
  expect(renamed.verifiedFunctions).toEqual(["reads"])
  expect(renamed.receipt?.engine).toBe("bayleaf")
})

it("replays a reversed lookup on a missing key against the original input", async () => {
  const bad = source.replace("return result.tags.get(0) ===", "return result.tags.get(0) !==")
  const failure = await check(bad)
  expect(failure.status, failure.reason).toBe("sat")
  expect(failure.receipt).toBeUndefined()
  expect(failure.findings[0]).toMatchObject({ ruleId: "ts/contract-violation", level: "smt-proved", functionName: "reads", filePath, line: 2 })
  expect(failure.counterexamples[0]).toMatchObject({ confirmedObligation: true, replayed: true, functionName: "reads", bindings: 'result_ = {"tags": new Map([])}, result = true' })
  const js = await ts.transpileModule(bad.replace("export function", "function"), filePath, { target: ts.ScriptTarget.ESNext })
  const input = { tags: new Map<number, string>() }
  const answer: unknown = new Function("input", `${js}\nreturn reads(input)`)(input)
  expect(answer).toBe(true)
  expect(input.tags.get(0) === "visited").toBe(false)
})

it("reports an unresolved contract receiver even if a free function has the same name and a sibling verifies", async () => {
  const result = await check(String.raw`type Item = { tags: number }
function get(item:number,index:number):string { return "visited" }
export function reads(result:Item):boolean {
  //@ ensures \result === (result.tags.get(0) === "visited")
  return true
}
export function safe():boolean {
  //@ ensures \result
  return true
}`)
  expect(result.status, result.reason).toBe("unknown")
  expect(result.verifiedFunctions).toEqual(["safe"])
  expect(result.receipt).toBeUndefined()
  expect(result.findings).toHaveLength(1)
  expect(result.findings[0]).toMatchObject({ functionName: "reads", filePath, line: 3, severity: "inconclusive", ruleId: "ts/contract-error" })
  expect(result.findings[0]!.message).toContain('Cannot resolve contract method ".get(...)" for this receiver and its arguments')
  expect(result.trustBoundary).toContainEqual(expect.objectContaining({ name: "reads", dafnyName: "reads_", filePath, kind: "unlowerable-call" }))
})
