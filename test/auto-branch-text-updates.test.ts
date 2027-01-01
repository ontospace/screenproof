import { expect, test } from "bun:test"
import { replayBranchInputs, type BranchInput } from "../src/verify/auto-proof/float-replay"

const file = "src/text.ts"
const execute = async (code: string, line: number, cases: BranchInput[][]) => {
  const result = await replayBranchInputs(
    [{ path: file, code }],
    cases.map((args) => ({ file, exportName: "inspect", args }))
  )
  for (const trace of result) expect(trace).toMatchObject({ truncated: false, incomplete: [], completion: "returned" })
  return result.map((t) => t.reached.filter((b) => b.location === file + ":" + line).map((b) => [b.arm, b.level]))
}
const then: ["then", "static-ir-proved"][] = [["then", "static-ir-proved"]],
  otherwise: ["else", "static-ir-proved"][] = [["else", "static-ir-proved"]]

test("a second search after reassignment uses its actual text, offset, and position", async () => {
  const code = `export function inspect(s:string){
  let i=s.indexOf('@')
  if(i===-1)return -1
  const user=s.substr(0,i)
  s=s.substr(i+1)
  i=user.indexOf(':')
  if(i===-1)return s.lastIndexOf(':')
  return i
 }`
  const cases = [["a@host:3"], ["a:key@host"], ["a:key"]]
  expect(await execute(code, 7, cases)).toEqual([then, otherwise, []])
  expect(await execute(code.replace("i=user.indexOf", "i=s.indexOf"), 7, cases)).toEqual([otherwise, then, []])
  const fn = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return inspect")() as (s: string) => number
  expect(cases.map((c) => fn(c[0]!))).toEqual([4, 1, -1])
})
test("split retains UTF-16 units, omitted and zero limits, and empty separators", async () => {
  const code = `export function inspect(s:string,limit:number|undefined){
  const chars=s.split('',limit)
  if(chars.length===2&&chars[1].charCodeAt(0)===0xde00)return 2
  if(!s.split(undefined,limit).length)return 0
  if(s.slice(0,undefined)===s&&s.substr(-1,1)===s.slice(-1))return 1
  return -1
 }`
  expect(
    await execute(code, 3, [
      ["😀", undefined],
      ["😀", 1],
    ])
  ).toEqual([then, otherwise])
  expect(
    await execute(code, 4, [
      ["1", 0],
      ["", undefined],
    ])
  ).toEqual([then, otherwise])
  expect(await execute(code, 5, [["12", 1]])).toEqual([then])
})
test("global numeric predicates coerce and respect local binding identity", async () => {
  const code = `export function inspect(text:string){
   const n=text.charCodeAt(1)
   if(isNaN(n))return 1
   if(isFinite(text))return 2
   return 3
 }`
  expect(await execute(code, 3, [["0"], ["01"]])).toEqual([then, otherwise])
  expect(await execute(code, 4, [["01"], ["hi"]])).toEqual([then, otherwise])
  expect(await execute("const isNaN=(v:number)=>false;" + code, 3, [["0"]])).toEqual([otherwise])
})
test("a recursive path collector preserves writes from a normalized child", async () => {
  const code = String.raw`function collect(raw:any,paths:string[]){
 if(typeof raw==="string"){
  const item=raw.trim().replace(/\\/g,"/")
  if(!paths.includes(item))paths.push(item)
  return
 }
 for(const [key,item] of Object.entries(raw)){
  collect(item,paths)
  if(paths.length>=2)return
 }
}
export function inspect(value:any){const paths=["./a"];collect(value,paths);return paths.length}`
  const cases = [[{ path: ".\\b" }], [{ path: "./a" }]]
  expect(await execute(code, 9, cases)).toEqual([then, otherwise])
  const fn = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return inspect")() as (arg: unknown) => number
  expect(cases.map((c) => fn(c[0]))).toEqual([2, 1])
  const unsupported = code.replace('raw.trim().replace(/\\\\/g,"/")', 'raw.trim().replace(/\\\\/g,() => "/")')
  const [trace] = await replayBranchInputs([{ path: file, code: unsupported }], [{ file, exportName: "inspect", args: cases[0]! }])
  expect(trace?.completion).toBe("inconclusive")
  expect(trace?.incomplete.some((b) => b.location === file + ":9")).toBe(true)
})
