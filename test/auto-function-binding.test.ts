import { describe, test, expect } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

describe("Function binding and array result identity", () => {
  const samples = [
    ["function sub(a,b){return a-b} const a=sub.bind(null,4); return 1/a(4)", true],
    ["function sub(a,b){return a-b} const a=sub.bind(null,4); return 1/a(3)", false],
    ["function sub(a,b){return this.x-a-b} const a=sub.bind({x:6},4).bind({x:7},2); return 1/a()", true],
    ["function sub(a,b){return this.x-a-b} const a=sub.bind({x:6},4);return 1/a.call({x:7},3)", false],
    ["function sub(a,b){return this.x-a-b} const a=sub.bind({x:6},4);return 1/a.apply({x:7},[2])", true],
    ["function sub(x,...args){args.push(8);return x-args.length} const rest=[0];const n=sub.bind(null,2).apply(null,rest);return 1/(rest.length-n)", false],
    ["function count(...args){return args.length} const a=count.bind(null,1,2); return 1/(a(...[3,4])-4)", true],
    ["function shift(x,y){return y-x}const a=[1,2].map(shift.bind(null,2));return 1/a[1]", true],
    ["function shift(x,y){return y-x}const a=[1,2].map(shift.bind(null,2));return 1/a[0]", false],
    ["function f(){}const a=f.bind(null);const b=f.bind(null);return 1/(a===b?0:1)", false],
    ["function f(){}const a=f.bind(null);const b=a;return 1/(a===b?0:1)", true],
    ["function plus(x,y){return x+y} const v=await Promise.resolve(3).then(plus.bind(null,-3));return 1/v", true],
    ["function result(x,resolve){resolve(x)} const v=await new Promise(result.bind(null,3));return 1/v", false],
  ] as const
  test("replays the receiver, partial arguments, callbacks and return value in JavaScript", async () => {
    const functions = samples.map(([body], i) => `async function run${i}(){${body}}`)
    const code = functions.map((fn) => "export " + fn).join("\n")
    const result = await runAutoProofs([{ path: "bound.ts", code }])
    const rule = "ts/div-by-zero"
    const verdicts = []
    for (const [i, [, fails]] of samples.entries()) {
      const fn = Function("return (" + functions[i] + ")")() as () => Promise<number>
      expect(Number.isFinite(await fn())).toBe(!fails)
      const subject = "bound.ts:" + (i + 1)
      const findings = result.findings.filter((f) => f.location === subject && f.code === rule)
      if (findings.some((f) => f.severity === "error") !== fails || result.proved.some((p) => p.ruleId === rule && p.subject === subject) !== !fails)
        verdicts.push({ i, subject, expectError: fails, messages: findings.map((f) => f.message) })
    }
    expect(verdicts).toEqual([])
  }, 20000)
  test("erases the type-only this parameter without shifting runtime parameters", async () => {
    const code = `
  function diff(this:{cost:number},amount:number){return this.cost-amount}
  export function first(){return 1/diff.bind({cost:4})(4)}
  export function second(){return 1/diff.call({cost:3},4)}
  `
    const result = await runAutoProofs([{ path: "typed.ts", code }])
    expect(result.findings.filter((f) => f.code === "ts/div-by-zero" && f.severity === "error").map((f) => f.location)).toEqual(["typed.ts:3"])
    expect(result.proved.some((p) => p.ruleId === "ts/div-by-zero" && p.subject === "typed.ts:4")).toBe(true)
  })
  test("a prior observation of one slot cannot close the other slots of an unknown mapping", async () => {
    const code = `export function project(transform:(n:number)=>{value:number}) {
     const [a,b] = [1,2].map(transform)
     const delta = a.value-b.value
     return delta + 1
   }`
    const r = await runAutoProofs([{ path: "unknown.ts", code }])
    expect(r.findings.filter((f) => f.severity === "error")).toEqual([])
    expect(r.proved.filter((p) => p.ruleId === "ts/unreachable-or-assertion-fail")).toEqual([])
  })
})
