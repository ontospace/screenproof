import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs, type BranchInput } from "../src/verify/auto-proof/float-replay"

const path = "src/records.ts"
const replay = async (code: string, inputs: BranchInput[][]) =>
  replayBranchInputs(
    [{ path, code }],
    inputs.map((args) => ({ file: path, exportName: "read", args }))
  )
const native = (code: string) => Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return read")() as (...args: unknown[]) => number

test("a shorthand field reads the lexical binding produced by a destructuring declaration", async () => {
  const code = `const part = "outer"
function parse(text:string){
 const [,part]=/^([a-z]+)$/.exec(text)!
 return {part}
}
export function read(chars:number){
 const segments = ["one","two"].map(parse)
 const raw = segments.map(({part})=>part).join(" > ")
 chars += raw.length
 if(chars>10)return 1
 return 0
}`
  for (const spelling of [code, code.replace("return {part}", "return {part:part}")]) {
    const traces = await replay(spelling, [[2], [1]])
    for (const [i, trace] of traces.entries()) {
      expect(trace).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
      expect(trace.reached).toContainEqual(expect.objectContaining({ location: path + ":10", arm: i ? "else" : "then", level: "static-ir-proved" }))
      expect(native(spelling)(2 - i)).toBe(i ? 0 : 1)
    }
  }
  const control = code.replace("chars += raw.length", "chars = raw.length")
  const result = await runAutoProofs([{ path, code: control }], { enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]), explainBranches: true })
  expect(result.findings).toContainEqual(expect.objectContaining({ location: path + ":10", severity: "error", level: "static-ir-proved" }))
})

test("join converts primitive separators and members in order and distinguishes null separators", async () => {
  const code = `export function read(sep:string|null|undefined){
  const data=[null,undefined,,false,NaN,-0]
  if(data.join(sep)===",,,false,NaN,0") return 1
  return 0
 }`
  const inputs = [[undefined], [null], [","]]
  const traces = await replay(code, inputs)
  const fn = native(code)
  for (const [i, trace] of traces.entries()) {
    expect(trace).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
    expect(trace.reached).toContainEqual(expect.objectContaining({ location: path + ":3", arm: fn(...inputs[i]!) ? "then" : "else", level: "static-ir-proved" }))
  }
})

test("join cannot treat an object with a conversion hook as a pure primitive", async () => {
  const code = `export function read(){
  let n=0
  const data=[{toString(){n++;return "ok"}}]
  data.join()
  if(n===0)return 0
  return 1
 }`
  expect(native(code)()).toBe(1)
  const [trace] = await replay(code, [[]])
  expect(trace?.completion).toBe("inconclusive")
  expect(trace?.incomplete.some((b) => b.location === path + ":5")).toBe(true)
})
