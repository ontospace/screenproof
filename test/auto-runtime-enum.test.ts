import { expect, test } from "bun:test"
import { replayBranchInputs, runAutoProofs, type BranchInput } from "../src/verify"

const file = "consume.ts",
  rule = "ts/unreachable-or-assertion-fail"
const calls = (inputs: BranchInput[][]) => inputs.map((args) => ({ file, exportName: "run", args }))
const inspect = async (code: string, inputs: BranchInput[][], condition: string) => {
  const options = { enabledRuleIds: new Set([rule] as const), explainBranches: true as const }
  const traces = await replayBranchInputs([{ path: file, code }], calls(inputs), options)
  const native = new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export function run", "function run"))
  const results = inputs.map((args) => {
    try {
      return Function(native + ";return run")()(...args) ? "then" : "else"
    } catch {
      return "throw"
    }
  })
  for (const [i, t] of traces.entries()) {
    expect(t.completion).toBe(results[i] === "throw" ? "threw" : "returned")
    const relevant = t.reached.filter((site) => site.condition === condition)
    if (results[i] === "throw") expect(relevant).toEqual([])
    else expect(relevant).toEqual([expect.objectContaining({ arm: results[i], level: "static-ir-proved", witness: [t.invocation] })])
  }
  return results
}

test("a runtime string enum initializes before its values are copied into a set", async () => {
  const source = `export enum Choice { A="quiet", B="busy" }
    export const initial=new Set(Object.values(Choice))`
  const code = `import * as ns from "./choices"
import { Choice as Alias, initial } from "./choices"
export function run(input:string){
  const record={Alias}
  if(record.Alias===ns.Choice && initial.has(input as Alias))return true
  return false
}`
  const subject = file + ":5"
  for (const [module, expected] of [
    [source, ["then", "else"]],
    [source.replace("busy", "loud"), ["else", "then"]],
  ] as const) {
    const result = await runAutoProofs(
      [
        { path: "choices.ts", code: module },
        { path: file, code },
      ],
      {
        enabledRuleIds: new Set([rule]),
        explainBranches: new Set([subject]),
        branchScenario: { label: "imported runtime enum", calls: calls([["busy"], ["loud"]]) },
      }
    )
    const evidence = result.branchScenario!
    expect(evidence.proved).toEqual([expect.objectContaining({ subject, ruleId: rule, level: "static-ir-proved" })])
    for (const [i, trace] of evidence.traces.entries()) {
      expect(trace.completion).toBe("returned")
      expect(trace.reached).toEqual([expect.objectContaining({ location: subject, arm: expected[i], witness: [trace.invocation] })])
    }
  }
})

test("numeric reverse mappings use declaration order and each computed initializer runs once", async () => {
  const cond = 'hits===1&&Phase[5]==="Twin"&&Phase.Next===3&&Phase.Second===5&&Phase.Label==="done"'
  const code = `let hits=0
  export function run(stop:boolean){
    function pick(a:number){hits++;if(stop)throw 1;return a+2}
    enum Phase { First=2, Next, Second=pick(Next), Twin=5, Label="done" }
    if(${cond})return true
    return false
  }`
  expect(await inspect(code, [[false], [true]], cond)).toEqual(["then", "throw"])
  expect(await inspect(code.replace("Twin=5", "Twin=7"), [[false], [true]], cond)).toEqual(["else", "throw"])
})

test("writes through an alias affect later member reads but cannot change an earlier copy", async () => {
  const cond = 'prior===1&&alias.A===2&&alias[1]==="A"'
  const code = `enum Mode { A=1 }
   export function run(change:boolean) {
    const alias:any=Mode
    const prior=alias.A
    if(change)alias.A=2
    if(${cond})return true
    return false
   }`
  expect(await inspect(code, [[true], [false]], cond)).toEqual(["then", "else"])
})

test("unsupported merged declarations do not generate an exact arm", async () => {
  const code = `enum Rank{A=1} enum Rank{B=2}
     export function run(){ if(Rank.B===2)return true; return false }`
  const [trace] = await replayBranchInputs([{ path: file, code }], calls([[]]))
  expect(trace!.completion).toBe("inconclusive")
  expect(trace!.reached).toEqual([])
  expect(trace!.incomplete[0]?.reason).toContain("merged")
})
