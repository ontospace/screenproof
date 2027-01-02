import { expect, test } from "bun:test"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"
const path = "forward.ts"
const chain = (call: (next: string) => string) => {
  const sites = Array.from({ length: 8 }, (_, i) => `function go${i}(x:number){${call("go" + (i + 1) + "(x)")}}`).join("\n")
  return `${sites}
function go8(x:number){if(x<0) throw x; return x}
export function run(x:number){ const value=go0(x); if(value>1) return true; return false }`
}
const traces = (code: string) =>
  replayBranchInputs(
    [{ path, code }],
    [1, 2, -1].map((x) => ({ file: path, exportName: "run", args: [x] }))
  )
test("direct returns pass values and exceptions across a chain of synchronous frames", async () => {
  const code = chain((x) => "return " + x)
  const cases = await traces(code)
  const fn = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return run")() as (n: number) => boolean
  expect([fn(1), fn(2)]).toEqual([false, true])
  expect(() => fn(-1)).toThrow()
  expect(cases.map((t) => t.completion)).toEqual(["returned", "returned", "threw"])
  expect(cases.map((t) => t.reached.filter((a) => a.location === path + ":10").map((a) => [a.arm, a.level]))).toEqual([
    [["else", "static-ir-proved"]],
    [["then", "static-ir-proved"]],
    [],
  ])
})
test("a returned closure observes writes in its caller and a pending finally runs on throw", async () => {
  const code = chain((x) => "return " + x)
    .replace(
      "function go8(x:number){if(x<0) throw x; return x}",
      `
 let counter=0
 const go8=(x:number)=>{
   const write=()=>{counter+=x; if(x<0) throw x;return counter}
   return write()
 }`
    )
    .replace("const value=go0(x); if(value>1)", "try{go0(x)}catch{counter+=3}finally{counter++} if(counter>2)")
  const runs = await traces(code)
  expect(runs.map((t) => t.reached.find((b) => b.condition === "counter>2")?.arm)).toEqual(["else", "then", "then"])
})
test("completion handlers and non-tail calls still consume the existing pending-work budget", async () => {
  for (const body of [(x: string) => "return 1+" + x, (x: string) => "try{return " + x + "}catch{return 0}", (x: string) => "try{return " + x + "}finally{void x}"]) {
    const runs = await traces(chain(body))
    for (const result of runs) {
      expect(result.completion).toBe("inconclusive")
      expect(result.reached.some((a) => a.condition === "value>1")).toBe(false)
    }
  }
})
test("unchanged direct recurrence is still an explicit recursive call, not a tail chain", async () => {
  const code = chain((x) => "return " + x).replace("return go5(x)", "return go4(x)")
  for (const result of await traces(code)) {
    expect(result.completion).toBe("inconclusive")
    expect(result.reached.some((a) => a.condition === "value>1")).toBe(false)
    expect(result.recursiveCalls.some((c) => c.arguments[0] === "same")).toBe(true)
  }
})
