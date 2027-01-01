import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const path = "instructions.ts"
const code = [
  "function visit(instr, context, first){",
  " context.set(instr.id,first)",
  " if(instr.blocks)for(const [,block] of instr.blocks){",
  "   for(const instr of block.instructions){",
  "     visit(instr,context,first)",
  "   }",
  " }",
  "}",
  "export function start(){",
  " const context=new Map()",
  " const child={id:2}",
  " const root={id:1,blocks:new Map([[1,{instructions:[child]}]])}",
  " visit(root,context,true)",
  " if(context.get(2)!==true)throw new Error()",
  "}",
].join("\n")
const run = async (source: string) => (await replayBranchInputs([{ path, code: source }], [{ file: path, exportName: "start", args: [] }]))[0]!
test("replay follows shadowed recursive loop bindings by heap identity and returns to the parent", async () => {
  const trace = await run(code)
  expect(trace.recursiveCalls).toEqual([{ location: "instructions.ts:5", column: 6, arguments: ["different", "same", "same"], level: "static-ir-proved", queryDigests: [] }])
  expect(trace.completion).toBe("returned")
  expect(trace.reached).toContainEqual(expect.objectContaining({ location: "instructions.ts:14", arm: "else" }))
  expect(trace.incomplete).toEqual([])
})
test("a recursive call with unchanged inputs has a real edge and no spurious successful completion", async () => {
  const trace = await run(code.replace("for(const instr of", "for(const nested of"))
  expect(trace.recursiveCalls[0]?.arguments).toEqual(["same", "same", "same"])
  expect(trace.completion).toBe("inconclusive")
  const failure = await runAutoProofs([{ path, code: "export function start(n:number){return start(n)}" }], { enabledRuleIds: new Set(["ts/non-termination"]) })
  expect(failure.findings).toContainEqual(expect.objectContaining({ location: "instructions.ts:1", severity: "error", code: "ts/non-termination" }))
})
test("replay never conflates two equal-shaped objects, an alias, and a failed call", async () => {
  const input = { n: 1 }
  const suffix = "if(first)return f(y,x,false);throw 0"
  const files = [{ path, code: "export function f(x,y,first){" + suffix + "}" }]
  const traces = await replayBranchInputs(
    files,
    [input, { ...input }].map((y) => ({ file: path, exportName: "f", args: [input, y, true] }))
  )
  expect(traces.map((t) => t.recursiveCalls[0]?.arguments)).toEqual([
    ["same", "same", "different"],
    ["different", "different", "different"],
  ])
  expect(traces.map((t) => t.completion)).toEqual(["threw", "threw"])
  const unknown = await run(code.replace("context.set(instr.id,first)", "unknownEffect(instr)"))
  expect(unknown.recursiveCalls).toEqual([])
  expect(unknown.completion).toBe("inconclusive")
})
