import { expect, test } from "bun:test"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const file = "src/times.ts"
const check = async (code: string, inputs: number[][]) => {
  const fn = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return read")() as (...args: number[]) => boolean
  const traces = await replayBranchInputs(
    [{ path: file, code }],
    inputs.map((args) => ({ file, exportName: "read", args }))
  )
  const line = code.split("\n").findIndex((line) => line.includes("if(")) + 1
  const arms = []
  for (const [index, trace] of traces.entries()) {
    const arm = fn(...inputs[index]!) ? "then" : "else"
    expect(trace).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
    expect(trace.reached).toContainEqual(expect.objectContaining({ location: file + ":" + line, arm, level: "static-ir-proved" }))
    arms.push(arm)
  }
  return arms
}
test("a UTC date rebuilt after an offset uses its new clipped epoch", async () => {
  const code = `export function read(offset:number){
   let when=new Date(Date.UTC(2024,1,29,23,59,59))
   const copy=when
   when=new Date(when.getTime()+offset)
   if(when.getTime()===Date.UTC(2024,2,1)&&copy.getTime()===1709251199000&&copy!==when)return true
   return false
 }`
  const inputs = [[1000], [1000.5], [999]]
  expect(await check(code, inputs)).toEqual(["then", "then", "else"])
  expect(await check(code.replace("+offset", "-offset"), inputs)).toEqual(["else", "else", "else"])
})
test("numeric epochs preserve invalid dates, explicit undefined and UTC short years", async () => {
  const code = `export function read(year:number,t:number){
   const a=new Date(t)
   if(Number.isNaN(a.getTime())&&Number.isNaN(Date.UTC(year,undefined))&&Date.UTC(year)===Date.UTC(1999,0,1))return true
   return false
 }`
  expect(
    await check(code, [
      [99, 8640000000000001],
      [99, 8640000000000000],
      [100, Infinity],
    ])
  ).toEqual(["then", "else", "else"])
})
test("a local Date binding or overridden getTime keeps its own behavior", async () => {
  const code = `export function read(n:number){
  const d=new Date(10)
  d.getTime=()=>n
  if(d.getTime()===0)return true
  return false
 }`
  expect(await check(code, [[0], [10]])).toEqual(["then", "else"])
  const local = `const Date={UTC:(x:number)=>x}
 export function read(n:number){
   if(Date.UTC(n)===1999)return true
   return false
 }`
  expect(await check(local, [[1999], [99]])).toEqual(["then", "else"])
})
test("a clock read, a local date and user coercion leave the branch unresolved", async () => {
  for (const expr of ["new Date()", "new Date(2024,1,1)", "new Date(Date.UTC({valueOf(){return 1989}} as any))"]) {
    const code = "export function read(){const v=" + expr + ";if(v.getTime()===0)return 1;return 0}"
    const [t] = await replayBranchInputs([{ path: file, code }], [{ file, exportName: "read", args: [] }])
    expect(t?.completion).toBe("inconclusive")
    expect(t?.incomplete.some((b) => b.location === file + ":1")).toBe(true)
  }
})
