import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"
const entry = `import {z as schema} from "zod"
const allowed=new Set(["day"])
const group=schema.enum(["left","right"])
const config=schema.object({key:schema.string().max(10),left:group.nullable(),right:group.nullable()})
type Config=schema.infer<typeof config>
const slots={left:["night"],right:["day"]}
const uses=(key:string,slot:keyof typeof slots)=>slots[slot].includes(key)
function inspect(key:string,input:Config,fail:()=>void){
 for(const slot of Object.keys(slots) as (keyof typeof slots)[]){
  const set=input[slot]!==null
  if(set&&!uses(key,slot))fail()
 }
}
export function run(meta:{list:string[],ok:boolean},input:Config){
 if(!allowed.has(input.key))return false
 let errors=0
 inspect(input.key,input,()=>errors++)
 return errors===0
}`
const path = "cfg.ts",
  id = "ts/unreachable-or-assertion-fail",
  site = path + ":11"

const options = { enabledRuleIds: new Set([id]), explainBranches: new Set([site]) }
const check = (code: string) => runAutoProofs([{ path, code }], options)
test("generated arguments execute both sides in the exported caller after schema initialization", async () => {
  for (const code of [entry, entry.replaceAll("schema", "factory").replaceAll("run(", "start(")]) {
    const result = await check(code)
    expect(result.branches?.map((b) => [b.location, b.condition, b.arm, b.status])).toEqual([
      [site, "set&&!uses(key,slot)", "then", "reachable"],
      [site, "set&&!uses(key,slot)", "else", "reachable"],
    ])
    for (const item of result.branches ?? []) {
      if (item.status !== "reachable") throw Error("missing witness")
      expect(item.level).toBe("static-ir-proved")
      expect(item.premises).toEqual([expect.stringContaining("Zod 4")])
      const call = item.witness.find((x) => x.startsWith("JavaScript call "))
      expect(call).toContain('"key":"day"')
      expect(call).toContain(item.arm === "then" ? '"left":"left"' : '"left":null')
      expect(result.trustBoundary).toContainEqual(expect.objectContaining({ surface: expect.stringContaining(site + ":6 " + item.arm), reason: item.premises![0] }))
    }
  }
})
test("an earlier validation can block a candidate while the opposite arm is reached", async () => {
  const result = await check(entry.replace("if(!allowed", "if(input.left!==null)return false; if(!allowed"))
  expect(result.branches?.map((b) => [b.arm, b.status])).toEqual([
    ["then", "inconclusive"],
    ["else", "reachable"],
  ])
  expect(result.proved.some((p) => p.subject === site)).toBe(false)
})
test("unsupported modifiers, runtime parsing and a different module do not get startup semantics", async () => {
  for (const code of [
    entry.replace('from "zod"', 'from "./absent"'),
    entry.replace(".max(10)", ".overloaded(10)"),
    entry.replace(".max(10)", ".int()"),
    entry.replace(".max(10)", ".nullable().max(10)"),
    entry.replace(".max(10)", ".transform(x=>x).max(10)"),
    entry.replace("if(!allowed", "if(!config.safeParse(input).success)return false; if(!allowed"),
    entry.replace("schema.string()", "schema.string(123)"),
  ]) {
    const result = await check(code)
    expect(result.branches?.map((b) => [b.arm, b.status])).toEqual([
      ["then", "inconclusive"],
      ["else", "inconclusive"],
    ])
    expect(result.proved.some((p) => p.subject === site)).toBe(false)
  }
})
test("a resolved package binding, explicit replay and user-supplied scenarios do not inherit a generated model", async () => {
  const calls = [
    {
      file: path,
      exportName: "run",
      args: [
        { list: [], ok: false },
        { key: "day", left: "left", right: null },
      ],
    },
  ]
  const files = [{ path, code: entry }]
  const checked = await runAutoProofs([...files], { ...options, branchScenario: { label: "bare", calls } })
  expect(checked.branchScenario?.proved).toEqual([])
  expect(checked.branchScenario?.traces.flatMap((t) => t.reached)).toEqual([])
  const plain = await replayBranchInputs(files, calls, options)
  expect(plain[0]?.reached).toEqual([])
  expect(plain[0]?.completion).toBe("inconclusive")
  const other = await runAutoProofs(
    [
      { ...files[0]!, imports: new Map([["zod", "other.ts"]]) },
      { path: "other.ts", code: "export const z=unknownFactory()" },
    ],
    options
  )
  expect(other.branches?.some((b) => b.status === "reachable")).toBe(false)
})
