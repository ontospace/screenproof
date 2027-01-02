import { expect, test } from "bun:test"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"
import { runAutoProofs } from "../src/verify/auto-proof"

const file = "loader.ts"
const source = `import "./languages/de"
const catalog={locale:"en"}
export async function select(locale:string,race:boolean) {
 if(catalog.locale===locale) return "unchanged"
 if(race) queueMicrotask(()=>{catalog.locale=locale})
 const {language}=await import(\`./languages/\${locale}\`)
 if(catalog.locale===language) return "already updated"
 catalog.locale=language
 return "updated"
}`
const dictionary = { path: "languages/de.ts", code: 'export const language="de"' }
const traces = async (code = source, module = dictionary) =>
  replayBranchInputs(
    [{ path: file, code }, module],
    [true, false].map((race) => ({ file, exportName: "select", args: ["de", race] }))
  )

test("an already initialized dynamic import still yields to prior microtasks", async () => {
  const outcomes = await traces()
  for (const t of outcomes) expect(t).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
  expect(outcomes.map((t) => t.reached.filter((b) => b.location === file + ":7").map((b) => [b.arm, b.level]))).toEqual([
    [["then", "static-ir-proved"]],
    [["else", "static-ir-proved"]],
  ])
  const changed = await traces(source.replace("catalog.locale=locale", "catalog.locale='en'"))
  expect(changed.map((t) => t.reached.filter((b) => b.location === file + ":7").map((b) => b.arm))).toEqual([["else"], ["else"]])
})
test("a dynamic import reads live exports after the preceding task", async () => {
  const module = { ...dictionary, code: 'export let language="de";export function reset(){language="en"}' }
  const entry = source.replace('import "./languages/de"', 'import {reset} from "./languages/de"').replace("catalog.locale=locale", "reset()")
  const results = await traces(entry, module)
  expect(results.map((t) => t.reached.filter((b) => b.location === file + ":7").map((b) => b.arm))).toEqual([["then"], ["else"]])
})
test("an unloaded or thenable module does not inherit the loaded module's branch", async () => {
  for (const pair of [
    await traces(source.replace('import "./languages/de"', "")),
    await traces(source, { ...dictionary, code: dictionary.code + ';export function then(cb:any){cb({language:"en"})}' }),
  ]) {
    for (const t of pair) {
      expect(t.completion).toBe("inconclusive")
      expect(t.incomplete.find((b) => b.location === file + ":7" && b.arm === "then")).toMatchObject({ reason: expect.stringContaining("dynamic import") })
      expect(t.reached.filter((b) => b.location === file + ":7")).toEqual([])
    }
  }
})
test("dense arrays witness both arms of an open iterator without assuming all iterators are arrays", async () => {
  const code = "export function inspect(input:any){for(const key of input){if(key===0)return true}return false}"
  const result = await runAutoProofs([{ path: file, code }], { explainBranches: true, enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]) })
  expect(result.branches).toEqual(
    ["then", "else"].map((arm, i) =>
      expect.objectContaining({
        location: file + ":1",
        condition: "key===0",
        arm,
        status: "reachable",
        level: "static-ir-proved",
        witness: ["inspect([" + i + "])"],
      })
    )
  )
  const inspect = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return inspect")()
  expect(inspect([0])).toBe(true)
  expect(inspect([1])).toBe(false)
})
test("unsupported iterator traversal still records the exact branch guard", async () => {
  const code = "export function inspect(input:any){for(const key of input.items()){if(key===0)return true}return false}"
  const result = await runAutoProofs([{ path: file, code }], { explainBranches: true, enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]) })
  expect(result.branches?.map((b) => [b.location, b.condition, b.arm, b.status, b.status === "inconclusive" && b.reason])).toEqual([
    [file + ":1", "key===0", "then", "inconclusive", "iterator protocol is unmodelled"],
    [file + ":1", "key===0", "else", "inconclusive", "iterator protocol is unmodelled"],
  ])
})
