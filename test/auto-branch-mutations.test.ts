import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs, type BranchInput } from "../src/verify/auto-proof/float-replay"

const path = "src/changes.ts"
const dead = "ts/unreachable-or-assertion-fail"
const inspect = async (code: string) => runAutoProofs([{ path, code }], { enabledRuleIds: new Set([dead]), explainBranches: true })
const replay = async (code: string, name: string, line: number, inputs: BranchInput[][]) => {
  const cases = inputs.map((args) => ({ file: path, exportName: name, args }))
  const traces = await replayBranchInputs([{ path, code }], cases)
  for (const trace of traces) expect(trace).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
  return traces.map((t) => t.reached.filter((b) => b.location === path + ":" + line).map((b) => b.arm))
}
const both: ("then" | "else")[][] = [["then"], ["else"]]

test("a binding reassigned from a second pair of projections gets a fresh guard", async () => {
  const code = `export function compare(a:{start:number,end:number},b:{start:number,end:number}){
    let result=a.start-b.start
    if(result!==0)return result
    result=a.end-b.end
    if(result!==0)return result
    return 0
  }`
  const result = await inspect(code)
  expect(result.findings).toEqual([])
  expect(result.branches?.find((b) => b.location === path + ":5" && b.arm === "then")).toMatchObject({
    status: "reachable",
    level: "smt-proved",
    witness: [expect.stringContaining("a.end = 1")],
  })
  const same = await inspect(code.replace("a.end-b.end", "a.start-b.start"))
  expect(same.findings).toContainEqual(expect.objectContaining({ location: path + ":5", severity: "error", code: dead, level: "smt-proved" }))
})

test("numeric members of a coerced primitive union admit fractions but an integer guard excludes them", async () => {
  const code = `export function format(d:number|string|null|undefined,max=1){
    if(d===''||d===null||d===undefined||max===0)return ''
    d = Number(d)
    if(d<0)return 'negative'
    if(d===0)return 'zero'
    if(d<1)return 'milliseconds'
    return 'seconds'
  }`
  const result = await inspect(code)
  expect(result.findings).toEqual([])
  expect(result.branches?.find((b) => b.location === path + ":6" && b.arm === "then")).toMatchObject({
    status: "reachable",
    level: "smt-proved",
    witness: [expect.stringContaining("d = 0.5")],
  })
  expect(await replay(code, "format", 6, [[0.5], [1]])).toEqual(both)
  const integer = await inspect(`export function format(d:number|string|null|undefined) {
    if(!Number.isInteger(d))return 0
    if(Number(d)>0&&Number(d)<1)return 1
    return 2
  }`)
  expect(integer.branches?.find((b) => b.location === path + ":3" && b.arm === "then")).toMatchObject({ status: "unreachable", level: "smt-proved" })
  expect(integer.proved).toContainEqual(expect.objectContaining({ ruleId: dead, subject: path + ":3", level: "smt-proved" }))
})
test("a loop through object keys retains the effects of a closure on a Set", async () => {
  const code = `const table={choices:["single","multi"],rows:["matrix"]}
const uses=(type:string,role:keyof typeof table)=>table[role].includes(type)
export function inspect(type:string,entry:{rows:string|null,choices:string|null}){
 const errors=new Set<string>()
 const fail=(s:string)=>errors.add(s)
 for(const role of Object.keys(table) as (keyof typeof table)[]){
  const isSet=entry[role]!==null
  if(isSet&&!uses(type,role))fail("unexpected")
 }
 if(errors.size>0)return false
 return true
}`
  const result = await inspect(code)
  expect(result.findings).toEqual([])
  expect(result.branches?.filter((b) => b.location === path + ":10")).toEqual(
    ["then", "else"].map((arm) => expect.objectContaining({ arm, status: "reachable", level: "smt-proved" }))
  )
  const calls = [
    ["matrix", { rows: "items", choices: "items" }],
    ["matrix", { rows: "items", choices: null }],
  ]
  expect(await replay(code, "inspect", 10, calls)).toEqual(both)
  const execute = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return inspect")() as (...args: unknown[]) => boolean
  expect(calls.map((args) => execute(...args))).toEqual([false, true])
  const inert = await inspect(code.replace("errors.add(s)", "errors.has(s)"))
  expect(inert.findings).toContainEqual(expect.objectContaining({ code: dead, location: path + ":10", severity: "error" }))
})
test("a write through two local calls first becomes feasible beyond the widened prefix", async () => {
  const code = `export function count(enabled:boolean) {
 const misses=new Set<string>()
 const add=()=>misses.add("vis")
 const mark=()=>add()
 for(const i of [0,1,2,3,4,5,6]) {
  if(enabled && i===5) mark()
 }
 if(misses.size) return 1
 return 0
}`
  const result = await inspect(code)
  expect(result.findings).toEqual([])
  expect(await replay(code, "count", 8, [[true], [false]])).toEqual(both)
  const control = await inspect(code.replace("misses.add", "misses.has"))
  expect(control.findings).toContainEqual(expect.objectContaining({ code: dead, location: path + ":8", severity: "error", level: "static-ir-proved" }))
})
