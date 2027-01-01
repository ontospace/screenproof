import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"
import { loadTypeScript } from "../src/verify/ast-utils"

const path = "src/api.ts"
const status = { path: "src/status.ts", code: "export let initialized=false; export function start(){initialized=true}" }
const data = {
  path: "src/data.ts",
  code: `import {start} from "./status"
start()
export class Data {n=1}
export const tag=1`,
}
const inspect = async (imports: string, expr: string) => {
  const code = `import {initialized} from "./status"
${imports}
export function read(x:Item){
  ${expr}
  if(initialized)return 1
  return 0
}`
  const ts = (await loadTypeScript())!
  const emitted = ts.transpileModule(code, { compilerOptions: { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 } }).outputText
  const linked = ts.preProcessFile(emitted, true, true).importedFiles.some((f) => f.fileName === "./data")
  const [trace] = await replayBranchInputs([status, data, { path, code }], [{ file: path, exportName: "read", args: [{ n: 1 }] }])
  expect(trace).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
  expect(trace!.reached).toContainEqual(expect.objectContaining({ location: path + ":5", arm: linked ? "then" : "else", level: "static-ir-proved" }))
  return linked
}
test("the runtime graph agrees with TypeScript import erasure and still evaluates side effects", async () => {
  const clause = 'import {Data as Item} from "./data"'
  expect(await inspect(clause, "const shadow=(Item:number)=>Item")).toBe(false)
  expect(await inspect(clause, "const instance=new Item()")).toBe(true)
  expect(await inspect(clause, "const record={Item}")).toBe(true)
  expect(await inspect(clause + '; import "./data"', "")).toBe(true)
  expect(await inspect('import {Data as Item,tag} from "./data"', "const v=tag")).toBe(true)
})
test("an erased initialization failure cannot hide a guard on the imported input type", async () => {
  const files = [
    { path: "src/types.ts", code: "export class Data {n=0}; throw new Error('only at runtime')" },
    {
      path,
      code: `import {Data} from "./types"
  export function read(data:Data){
   if(data.n===2)return 2
   return 3
  }`,
    },
  ]
  const res = await runAutoProofs(files, { onlyFiles: new Set([path]), enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]), explainBranches: true })
  expect(res.branches?.find((b) => b.location === path + ":3" && b.arm === "then")).toMatchObject({
    status: "reachable",
    level: "smt-proved",
    witness: [expect.stringContaining("data.n = 2")],
  })
  const [live] = await replayBranchInputs([files[0]!, { path, code: files[1]!.code + "; void Data" }], [{ file: path, exportName: "read", args: [{ n: 2 }] }])
  expect(live?.reached).toEqual([])
  expect(live?.completion).toBe("inconclusive")
})
