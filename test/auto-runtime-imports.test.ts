import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"
import { loadTypeScript } from "../src/verify/ast-utils"
import { getOrCreateDataflowProgram } from "../src/verify/ts-dataflow"
import { lowerProgram } from "../src/verify/auto-proof/float-program"
import { entryGraphs } from "../src/verify/auto-proof/float-scope"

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
  const emitted = await ts.transpileModule(code, "api.ts", { module: ts.ModuleKind.ESNext, target: ts.ScriptTarget.ES2022 })
  const emittedSf = await ts.parseSource("api.js", emitted)
  const linked = emittedSf.statements.some(
    (s) =>
      ((ts.isImportDeclaration(s) || ts.isExportDeclaration(s)) && s.moduleSpecifier && ts.isStringLiteralLike(s.moduleSpecifier) && s.moduleSpecifier.text === "./data") || false
  )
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

for (const edit of [false, true])
  test("foreign guards still control the selected caller with a " + (edit ? "conditional" : "fixed") + " result", async () => {
    const files = [
      {
        path: "src/value.ts",
        code: `if(false)throw new Error("dead startup");
      export function value(x:number) {
        if(x>2)return ${edit ? 5 : 1}
        return 1
      }`,
      },
      {
        path,
        code: `import {value} from "./value"
export function choose(x:number) {
  if(value(x)===5) return true
  return false
}`,
      },
    ]
    const rule = "ts/unreachable-or-assertion-fail"
    const opts = { onlyFiles: new Set([path]), enabledRuleIds: new Set([rule]), explainBranches: true } as const
    const ts = (await loadTypeScript())!
    const prog = await getOrCreateDataflowProgram(ts, files)
    const root = prog.getSourceFile(path)!
    const dependencies = await entryGraphs(
      prog,
      files.map((f) => prog.getSourceFile(f.path)!)
    )(root)
    expect(dependencies).toHaveLength(2)
    const { model } = await lowerProgram(prog, dependencies, new Set([root]), opts)
    expect(model.obligations.length).toBeGreaterThan(0)
    expect(model.obligations.every((o) => o.node.getSourceFile() === root)).toBe(true)
    const wide = await lowerProgram(prog, dependencies, new Set([root]), { ...opts, enabledRuleIds: new Set([rule, "ts/non-termination"]) })
    expect(wide.model.obligations.some((o) => o.node.getSourceFile() !== root && o.code === rule)).toBe(true)
    expect(wide.model.obligations.filter((o) => o.node.getSourceFile() === root && o.code === rule)).toHaveLength(model.obligations.length)
    const result = await runAutoProofs(files, opts)
    const level = edit ? "smt-proved" : "static-ir-proved"
    expect(result.branches?.find((b) => b.arm === "then")).toMatchObject({
      location: path + ":3",
      condition: "value(x)===5",
      status: edit ? "reachable" : "unreachable",
      level,
      ...(edit ? { witness: ["x = 3"] } : {}),
    })
    expect(result.branches?.find((b) => b.arm === "else")).toMatchObject({ location: path + ":3", status: "reachable", level })
    expect(result.findings).toEqual(edit ? [] : [expect.objectContaining({ location: path + ":3", code: rule, severity: "error", level })])
  })
