import { expect, test } from "bun:test"
import { replayBranchInputs, runAutoProofs, type BranchInput } from "../src/verify"

const file = "own.ts",
  rule = "ts/unreachable-or-assertion-fail"
const calls = (cases: BranchInput[][]) => cases.map((args) => ({ file, exportName: "run", args }))

const compare = async (code: string, inputs: BranchInput[][], condition: string) => {
  const emitted = new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export function run", "function run"))
  const traces = await replayBranchInputs([{ path: file, code }], calls(inputs))
  const results = inputs.map((args) => (Function(emitted + ";return run")()(...structuredClone(args)) ? "then" : "else"))
  for (const [i, t] of traces.entries()) {
    expect(t.completion).toBe("returned")
    expect(t.reached.filter((e) => e.condition === condition)).toEqual([expect.objectContaining({ arm: results[i], level: "static-ir-proved", witness: [t.invocation] })])
  }
  return results
}
test("a startup prototype lookup preserves an independent exported guard", async () => {
  const code = `const prototype=Object.prototype
const names=new Set(Object.getOwnPropertyNames(prototype))
export function run(enabled:boolean){
 if(enabled && prototype===Object.prototype)return names
 return null
}`
  const subject = file + ":4"
  const result = await runAutoProofs([{ path: file, code }], {
    enabledRuleIds: new Set([rule]),
    explainBranches: new Set([subject]),
    branchScenario: { label: "object prototype", calls: calls([[false], [true]]) },
  })
  expect(result.branchScenario!.proved).toEqual([expect.objectContaining({ subject, level: "static-ir-proved", ruleId: rule })])
  expect(result.branchScenario!.traces.map((t) => t.reached.map((e) => e.arm))).toEqual([["else"], ["then"]])
})

test("own keys exclude inherited and absent fields even after a missing read", async () => {
  const cond = "own(lookup,key)&&lookup[key]===undefined"
  const code = `export function run(key:string){
   const lookup:any={missing:undefined}
   const own=Object.hasOwn
   const before=lookup[key]
   if(${cond})return true
   return false
 }`
  const inputs = [["missing"], ["other"], ["constructor"]]
  expect(await compare(code, inputs, cond)).toEqual(["then", "else", "else"])
  expect(await compare(code.replace("missing:undefined", "other:undefined"), inputs, cond)).toEqual(["else", "then", "else"])
})
test("the inherited method uses live sparse slots and does not call a value getter", async () => {
  const cond = 'Object.prototype.hasOwnProperty.call(rows,0) && Object.hasOwn(obj,"x") && reads===0'
  const code = `export function run(rows:any[],write:boolean){
  let reads=0
  const obj={get x(){reads++;return 3}}
  if(write)rows[0]=undefined
  if(${cond})return true
  return false
 }`
  const sparse = Array<undefined>(1)
  expect(
    await compare(
      code,
      [
        [sparse, false],
        [[undefined], false],
        [sparse, true],
      ],
      cond
    )
  ).toEqual(["else", "then", "then"])
})

test("key conversion occurs after static receiver validation but before prototype receiver validation", async () => {
  const cond = "marks===1 && caught===2"
  const code = `export function run(fail:boolean){
  let marks=0,caught=0
  const key={toString(){marks++; if(fail)throw 1; return "a"}}
  try{ Object.hasOwn(null as any,key as any) }catch{caught++}
  try{ Object.prototype.hasOwnProperty.call(null,key) }catch{caught++}
  if(${cond})return true
  return false
 }`
  expect(await compare(code, [[false], [true]], cond)).toEqual(["then", "then"])
})
test("a shadowed constructor wins, and an unsupported intrinsic write blocks a replay", async () => {
  const cond = "Object.hasOwn({},name)"
  const code = `export function run(name:string){
  const Object={hasOwn(obj:any,key:string){return key==="xyz"}}
  if(${cond})return true
  return false
 }`
  expect(await compare(code, [["xyz"], ["z"]], cond)).toEqual(["then", "else"])
  const changed = `export function run(){(Object.prototype as any).added=true; if(Object.hasOwn(Object.prototype,"added"))return true;return false}`
  const [trace] = await replayBranchInputs([{ path: file, code: changed }], calls([[]]))
  expect(trace!.completion).toBe("inconclusive")
  expect(trace!.reached).toEqual([])
  expect(trace!.incomplete[0]?.reason).toContain("property assignment")
})
