import { expect, test } from "bun:test"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const file = "src/columns.ts"
const probe = async (code: string) =>
  replayBranchInputs(
    [{ path: file, code }],
    [1, 2].map((count) => ({ file, exportName: "inspect", args: [count] }))
  )
const source = `class SheetError extends Error {
 constructor(readonly reason:string,message:string,readonly recognized=true){
   super(message)
   this.name="SheetError"
 }
}
export function inspect(columns:number) {
 if(columns<2)throw new SheetError("one","need two")
 return "ok"
}`

test("an explicit Error constructor preserves abrupt completion, message and parameter properties", async () => {
  const traces = await probe(source)
  expect(traces.map((t) => t.completion)).toEqual(["threw", "returned"])
  expect(traces.map((t) => t.incomplete)).toEqual([[], []])
  expect(traces.map((t) => t.reached.map((b) => [b.location, b.arm, b.level]))).toEqual([[[file + ":8", "then", "static-ir-proved"]], [[file + ":8", "else", "static-ir-proved"]]])
  const caught = source.replace(" if(columns", " try{if(columns").replace(
    ' return "ok"',
    ` }catch(e:any){
 if(e.message==="need two"&&e.name==="SheetError"&&e.recognized&&e.reason==="one")return "caught"
 throw e
 }
 return "ok"`
  )
  const [failure, success] = await probe(caught)
  expect(failure).toMatchObject({ completion: "returned", incomplete: [] })
  expect(failure?.reached.at(-1)).toMatchObject({ location: file + ":10", arm: "then", level: "static-ir-proved" })
  expect(success).toMatchObject({ completion: "returned", incomplete: [] })
  const execute = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(caught.replace("export ", "")) + ";return inspect")() as (n: number) => string
  expect([execute(1), execute(2)]).toEqual(["caught", "ok"])
})
test("constructor writes, shadowed bases and missing host descriptors cannot inherit an Error replay", async () => {
  const changed = source.replace(' this.name="SheetError"', ' if(!reason)throw 2; this.name="Other"')
  const [failure] = await probe(changed)
  expect(failure?.completion).toBe("threw")
  expect(failure?.reached.at(-1)).toMatchObject({ location: file + ":4", arm: "else", level: "static-ir-proved" })
  const [shadow, normal] = await probe("class Error {constructor(v:string){}}\n" + source)
  expect(shadow?.completion).toBe("inconclusive")
  expect(normal?.completion).toBe("returned")
  const [host] = await probe(source.replace("throw new SheetError", "return Object.getOwnPropertyNames(new SheetError").replace('"need two")', '"need two"))'))
  expect(host?.completion).toBe("inconclusive")
})
