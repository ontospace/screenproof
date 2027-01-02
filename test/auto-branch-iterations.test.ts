import { expect, test } from "bun:test"
import { replayBranchInputs, runAutoProofs, type BranchInput } from "../src/verify"

const path = "rows.ts"
const rule = "ts/unreachable-or-assertion-fail"
const inspect = async (code: string, inputs: BranchInput[][], condition: string) => {
  const file = { path, code }
  const calls = inputs.map((args) => ({ file: path, exportName: "run", args }))
  const traces = await replayBranchInputs([file], calls)
  const native = new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export function run", "function run"))
  const invoke = Function(native + ";return run")()
  const results = inputs.map((args) => {
    try {
      return invoke(...structuredClone(args)) ? "then" : "else"
    } catch {
      return "throw"
    }
  })
  for (const [index, trace] of traces.entries()) {
    expect(trace.completion).toBe(results[index] === "throw" ? "threw" : "returned")
    const matched = trace.reached.filter((site) => site.condition === condition)
    if (results[index] === "throw") expect(matched).toEqual([])
    else expect(matched).toEqual([expect.objectContaining({ arm: results[index], level: "static-ir-proved", witness: [trace.invocation] })])
  }
  return { results, traces }
}

const visit = `export function run(rows:number[][], stop:boolean) {
  const shared={n:0}
  consume(rows,shared,stop)
  if(shared.n===3)return true
  return false
}
function consume(rows:number[][], state:{n:number}, stop:boolean){
  rows.forEach(row=>{ if(row.length===0)return; visit(row,state,stop) })
}
function visit(row:number[], state:{n:number}, stop:boolean){
  row.map((v,i,seen)=>{ if(seen===row) accept(v,state,stop); return i })
}
function accept(v:number, state:{n:number}, stop:boolean){
  [v].forEach(x=>{ if(stop)throw x; add(x,state) })
}
function add(v:number, state:{n:number}){ state.n+=v }`

test("immediate array bodies preserve local return, captured writes, source identity and throws", async () => {
  const inputs = [
    [[[], [1, 2]], false],
    [[[1]], false],
    [[[1, 2]], true],
  ]
  expect((await inspect(visit, inputs, "shared.n===3")).results).toEqual(["then", "else", "throw"])
  const changed = visit.replace("state.n+=v", "state.n=v")
  expect((await inspect(changed, inputs, "shared.n===3")).results).toEqual(["else", "else", "throw"])
  const renamed = visit.replaceAll("shared", "out").replaceAll("state", "acc")
  const scenario = await runAutoProofs([{ path, code: renamed }], {
    enabledRuleIds: new Set([rule]),
    explainBranches: new Set([path + ":4"]),
    branchScenario: { label: "matrix", calls: inputs.map((args) => ({ file: path, exportName: "run", args })) },
  })
  expect(scenario.branchScenario?.proved).toEqual([expect.objectContaining({ level: "static-ir-proved", ruleId: rule, subject: path + ":4" })])
  expect(scenario.branchScenario?.traces.map((t) => t.completion)).toEqual(["returned", "returned", "threw"])
})

test("a sparse source skips a map slot, explicit undefined and a write before that visit create it", async () => {
  const code = `export function run(xs:(number|undefined)[], fill:boolean){
    let calls=0, visits=0
    const token={}
    const moved=xs.map((item,index,seen)=>{
      calls++
      if(index===0&&fill)seen[1]=undefined
      return token
    })
    moved.forEach(item=>{visits++; if(item!==token)throw item})
    if(calls===2&&visits===2)return true
    return false
  }`
  const sparse = Array<number | undefined>(2)
  sparse[0] = 4
  const { results, traces } = await inspect(
    code,
    [
      [sparse, false],
      [[4, undefined], false],
      [sparse, true],
    ],
    "calls===2&&visits===2"
  )
  expect(results).toEqual(["else", "then", "then"])
  expect(traces[0]!.invocation!.split(" arguments ")[1]).not.toBe(traces[1]!.invocation!.split(" arguments ")[1])
  expect(1 in sparse).toBeFalse()
})

test("flatMap skips holes in returned arrays while mapping own undefined elements", async () => {
  const code = `export function run(own:boolean){
    const empty=[,]
    const filled=[undefined]
    const xs=[42].flatMap(()=>own?filled:empty)
    if(xs.length===1)return true
    return false
  }`
  expect((await inspect(code, [[false], [true]], "xs.length===1")).results).toEqual(["else", "then"])
})

test("lexical this wins over the supplied iterator receiver", async () => {
  const code = `export function run(n:number){
    const obj={score:n, walk:function(){
      let count=0;
      [1,2].forEach(x=>{ if(this.score===x)count++ },{score:3})
      if(count===1)return true
      return false
    }}
    return obj.walk()
  }`
  expect((await inspect(code, [[2], [8]], "count===1")).results).toEqual(["then", "else"])
})

test("replay does not borrow another visit's captured cell or assume inherited indices are holes", async () => {
  const code = `export function run(values:number[]){
    const calls=values.map(n=>()=>n)
    if(calls[0]()===1)return true
    return false
  }`
  const input = (values: number[]) => replayBranchInputs([{ code, path }], [{ file: path, exportName: "run", args: [values] }])
  const [escaped] = await input([1, 2])
  expect(escaped?.completion).toBe("inconclusive")
  expect(escaped?.reached).toEqual([])
  expect(escaped?.incomplete.some((i) => i.reason.includes("closure escapes"))).toBeTrue()
  const inherited = Array<number>(2)
  Object.setPrototypeOf(inherited, Object.assign(Object.create(Array.prototype), { 0: 1 }))
  await expect(input(inherited)).rejects.toThrow("inherited indexed properties")
})

test("an own method wins and a method read occurs before argument side effects", async () => {
  const code = `export function run(custom:boolean){
    const xs:any=[1,2]
    let calls=0
    const replacement=()=>{ calls+=10 }
    if(custom)xs.forEach=replacement
    function replace(){xs.forEach=replacement;return 0}
    xs.forEach(()=>{calls++},replace())
    if(calls===2)return true
    return false
  }`
  expect((await inspect(code, [[true], [false]], "calls===2")).results).toEqual(["else", "then"])
  const noncallable = code.replace("if(custom)xs.forEach=replacement", "if(custom)xs.forEach=undefined")
  expect((await inspect(noncallable, [[true], [false]], "calls===2")).results).toEqual(["throw", "then"])
})

test("unsupported prototypes and variable output lengths cannot certify a branch", async () => {
  for (const [setup, reason] of [
    ["const xs:any=[,]; xs.__proto__={0:42};", "array prototype replacement"],
    ["const xs=[1].flatMap(()=>new Array(33));", "variable flatMap expansion"],
    ["const a:any=[1]; a.constructor={}; const xs=a.map(x=>x);", "custom array species"],
  ] as const) {
    const code = `export function run(){ ${setup} if(xs.length===0)return true;return false }`
    const [trace] = await replayBranchInputs([{ path, code }], [{ file: path, exportName: "run", args: [] }])
    expect(trace?.completion).toBe("inconclusive")
    expect(trace?.reached).toEqual([])
    expect(trace?.incomplete.some((site) => site.reason.includes(reason))).toBeTrue()
  }
})

test("Object.keys and find distinguish a sparse presence bit from the read value", async () => {
  const code = `export function run(xs:(number|undefined)[]){
   const mapped=xs.map(x=>x)
   const n = Object.keys(mapped).length
   let visits=0
   mapped.find(value=>{ visits++; return value===undefined })
   if(n===1&&visits===1)return true
   return false
 }`
  const huge = new Array(0xffff_ffff)
  const inputs = [[Array(1)], [[undefined]], [[2]]]
  expect((await inspect(code, inputs, "n===1&&visits===1")).results).toEqual(["else", "then", "then"])
  const guard = "export function run(xs:any[]){if(0 in xs)return true;return false}"
  const [sparse] = await replayBranchInputs([{ path, code: guard }], [{ file: path, exportName: "run", args: [huge] }])
  expect(sparse?.reached.map((t) => t.arm)).toEqual(["else"])
})
