import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
const path = "fold.ts"
const div = "ts/div-by-zero"
const bounds = "ts/bounds-out-of-range"
const analyze = (code: string, skipSmt = false) => runAutoProofs([{ path, code }], { enabledRuleIds: new Set([div, bounds]), skipSmt })
const sum = `class Row{
 constructor(private n:number, private off:boolean){}
 eligible(){return this.n>0&&!this.off}
 count(){return this.n}
}
export function divide(xs:Row[], budget:number){
 let selected=xs.filter(v=>v.eligible())
 while(budget>0&&selected.length>0){
   let sum=0
   selected.forEach(row=>sum+=row.count())
   const ratio = budget/sum
   if(ratio>=0) return ratio
   selected=xs.filter(v=>v.eligible())
 }
}`
const adjust = `export function adjust(xs:number[], dest:{n:number}[]){
 const chosen=xs.filter(x=>x>=0)
 if(chosen.length!==0){
   let last=-1
   chosen.forEach(x=>{
    const i=x+1
    dest[i].n=10
    last=Math.max(last,i)
   })
   dest[last].n += 2
 }
}`
const native = (src: string, entry: string) =>
  Function(new Bun.Transpiler({ loader: "ts" }).transformSync(src.replace("export ", "")) + ";return " + entry)() as (...args: unknown[]) => unknown
const quotient = path + ":11",
  last = path + ":10",
  write = path + ":7"

test("the filtered sum uses the predicate and the returned field on every iteration", async () => {
  const result = await analyze(sum)
  expect(result.proved).toContainEqual(
    expect.objectContaining({
      subject: quotient,
      ruleId: div,
      level: "smt-proved",
      property: expect.stringContaining("after every nonempty prefix"),
      detail: expect.stringContaining("QF_FP"),
    })
  )
  expect(result.findings.filter((f) => f.location === quotient)).toEqual([])
  const run = native(sum, "(items)=>divide(items.map(n=>new Row(n,false)),2)")
  expect(run([NaN, -0, 0, 1])).toBe(2)
  expect(run([Number.MIN_VALUE])).toBe(Infinity)
  expect(run([Number.MAX_VALUE, Number.MAX_VALUE])).toBe(0)
})
test("renaming and a stronger length guard preserve the induction on a nonempty prefix", async () => {
  const src = sum.replaceAll("selected", "hits").replaceAll("sum", "total").replace("hits.length>0", "hits.length>1")
  const result = await analyze(src)
  expect(result.proved).toContainEqual(expect.objectContaining({ subject: quotient, ruleId: div, level: "smt-proved", property: expect.stringContaining("total is positive") }))
  const bad = await analyze(src.replace("let total=0", "let total=-8"))
  expect(bad.proved.some((p) => p.subject === quotient)).toBe(false)
})
test("a zero-weight row reaches a real division by zero", async () => {
  const src =
    sum.replace("export ", "").replace("this.n>0", "this.n>=0").replace("if(ratio>=0) return ratio", "return ratio") +
    "\nexport function run(){return divide([new Row(0,false)],4)}"
  const result = await analyze(src)
  expect(result.proved.some((p) => p.subject === quotient)).toBe(false)
  expect(result.findings).toContainEqual(expect.objectContaining({ location: quotient, code: div, severity: "error", level: "static-ir-proved", counterexample: "divisor = 0" }))
  expect(native(src, "run")()).toBe(Infinity)
})
test("a new selection, mutated input, escaped list or missing solver cannot borrow the original proof", async () => {
  for (const [src, skip] of [
    [sum.replace("selected=xs.filter(v=>v.eligible())\n }", "selected=xs.filter(v=>true)\n }"), false],
    [sum.replace("while(", "xs.forEach(v=>mutate(v)); while("), false],
    [sum.replace("let sum=0", "const escaped={selected}; write(escaped); let sum=0"), false],
    [sum, true],
  ] as const) {
    const result = await analyze(src, skip)
    expect(result.proved.some((p) => p.subject === quotient)).toBe(false)
  }
})

test("a completed write transfers bounds to the maximum, even when that write itself can fail", async () => {
  const result = await analyze(adjust)
  expect(result.proved).toContainEqual(
    expect.objectContaining({
      subject: last,
      ruleId: bounds,
      level: "smt-proved",
      property: expect.stringContaining("nonempty dense filter"),
      detail: expect.stringContaining("QF_LIA"),
    })
  )
  expect(result.findings.some((f) => f.location === last)).toBe(false)
  expect(result.findings).toContainEqual(
    expect.objectContaining({ location: write, code: bounds, severity: "error", level: "smt-proved", counterexample: expect.stringContaining("dest.length") })
  )
  const run = native(adjust, "adjust")
  const dest = [{ n: 1 }, { n: 1 }, { n: 1 }]
  const source: number[] = []
  source[1] = 1
  source[3] = 0
  run(source, dest)
  expect(dest).toEqual([{ n: 1 }, { n: 10 }, { n: 12 }])
  expect(() => run([0.5], dest)).toThrow(TypeError)
  expect(() => run([1], [{ n: 1 }])).toThrow(TypeError)
})
test("the fold may keep an invalid initial index or leave it unchanged", async () => {
  for (const mutant of [adjust.replace("Math.max", "Math.min"), adjust.replace("last=Math.max", "if(x===0) return; last=Math.max")]) {
    const src = mutant.replace("export ", "") + "\nexport function run(){adjust([0],[{n:1},{n:2}])}"
    const result = await analyze(src)
    expect(result.proved.some((p) => p.subject === last)).toBe(false)
    expect(result.findings).toContainEqual(
      expect.objectContaining({ location: last, code: bounds, severity: "error", level: "static-ir-proved", counterexample: expect.stringContaining("index = -1") })
    )
    expect(() => native(src, "run")()).toThrow(TypeError)
  }
})
