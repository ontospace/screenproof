import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const path = "src/turns.ts"
const dead = "ts/unreachable-or-assertion-fail"
const inspect = async (code: string) => runAutoProofs([{ path, code }], { enabledRuleIds: new Set([dead]), explainBranches: true })
const shared = `let value=0
export function overwrite(x:number){ value=x }
export async function monitor(v:number){
  value=v
  if (value===3)return 1
  await Promise.resolve()
  if (value===3)return 2
  return 0
}`

test("a second export can change a module binding while an awaited promise yields", async () => {
  const source = new Bun.Transpiler({ loader: "ts" }).transformSync(shared.replaceAll("export ", ""))
  const api = Function(source + "; return {monitor,overwrite}")() as { monitor: (v: number) => Promise<number>; overwrite: (x: number) => void }
  const first = api.monitor(0)
  api.overwrite(3)
  expect(await first).toBe(2)
  expect(await api.monitor(0)).toBe(0)
  const result = await inspect(shared)
  expect(result.findings).toEqual([])
  const branch = result.branches?.filter((b) => b.location === path + ":7")
  expect(branch?.map((b) => [b.arm, b.status, b.status === "inconclusive" ? undefined : b.level])).toEqual([
    ["then", "reachable", "smt-proved"],
    ["else", "reachable", "smt-proved"],
  ])
  expect(branch?.[0]).toMatchObject({ witness: [expect.stringContaining("overwrite.x = 3"), "before await resumes: overwrite(overwrite.x)"] })
  // A replay of exactly one supplied call specifies no competitor.
  const [trace] = await replayBranchInputs([{ path, code: shared }], [{ file: path, exportName: "monitor", args: [0] }])
  expect(trace).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
  expect(trace?.reached.map((b) => [b.location, b.arm])).toEqual([
    [path + ":5", "else"],
    [path + ":7", "else"],
  ])
})
test("a lexical shadow keeps its own guard across suspension", async () => {
  const local = shared.replace("  value=v", "  let value=v")
  const result = await inspect(local)
  expect(result.findings).toContainEqual(expect.objectContaining({ location: path + ":7", code: dead, severity: "error", level: "smt-proved" }))
  expect(result.branches?.find((b) => b.location === path + ":7" && b.arm === "then")).toMatchObject({ status: "unreachable", level: "smt-proved" })
})
test("a queued reaction sees a preceding caller write and each activation keeps its own arguments", async () => {
  const code = `let generation=0
export const increment=()=>generation++
export async function render(){
 generation=0
 const task=Promise.resolve().then(()=>generation)
 const observed=await task
 if(observed!==0)return "changed"
 return "same"
}`
  const result = await inspect(code)
  expect(result.findings).toEqual([])
  const branch = result.branches?.filter((b) => b.location === path + ":7")
  expect(branch?.map((b) => [b.arm, b.status])).toEqual([
    ["then", "reachable"],
    ["else", "reachable"],
  ])
  expect(branch?.[0]).toMatchObject({ witness: ["before await resumes: increment()"] })
  const api = Function(code.replaceAll("export ", "") + "; return {render,increment}")() as { render: () => Promise<string>; increment: () => void }
  const active = api.render()
  api.increment()
  expect(await active).toBe("changed")
  expect(await api.render()).toBe("same")
})
test("indirect mutations and a missing external implementation cannot prove an old guard", async () => {
  for (const mutate of ["[value]=[x]", "({value}={value:x})", "for(value of [x]){}"]) {
    const result = await inspect(shared.replace("value=x", mutate))
    expect(result.findings.some((f) => f.location === path + ":7" && f.severity === "error")).toBe(false)
    expect(result.branches?.find((b) => b.location === path + ":7" && b.arm === "then")).toMatchObject({ status: "inconclusive", abstractFeasible: true })
  }
  const external = await inspect("declare function run():void; " + shared.replace("await Promise.resolve()", "run()"))
  expect(external.findings.some((f) => f.location === path + ":7" && f.severity === "error")).toBe(false)
  expect(external.branches?.find((b) => b.location === path + ":7" && b.arm === "then")?.status).toBe("inconclusive")
})
