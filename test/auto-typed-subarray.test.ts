import { expect, test } from "bun:test"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const file = "src/window.ts"
const paired = async (code: string, cases: number[][]) => {
  const traces = await replayBranchInputs(
    [{ path: file, code }],
    cases.map((args) => ({ file, exportName: "inspect", args }))
  )
  const fn = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return inspect")() as (...n: number[]) => boolean
  const arms = []
  for (const [i, trace] of traces.entries()) {
    expect(trace).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
    const line = code.split("\n").findIndex((line) => line.includes("if(")) + 1
    const arm = fn(...cases[i]!) ? "then" : "else"
    expect(trace.reached).toContainEqual(expect.objectContaining({ location: file + ":" + line, arm, level: "static-ir-proved" }))
    arms.push(arm)
  }
  return arms
}

test("nested views preserve backing store identity but constructors and slices copy", async () => {
  const code = `export function inspect(n:number){
  const data=new Uint8Array([1,2,3,4,5])
  const a=data.subarray(-4.9,4)
  const b=a.subarray(1,undefined)
  const prev=new Uint8Array(b)
  const saved=b.slice()
  b[0]=n
  data[3]=17
  b[2]=255
  if(a[1]===7&&data[2]===7&&b[1]===17&&prev[0]===3&&saved[1]===4&&data[4]===5&&b!==prev)return true
  return false
 }`
  const inputs = [[263], [6]]
  expect(await paired(code, inputs)).toEqual(["then", "else"])
  expect(await paired(code.replace("a.subarray", "a.slice"), inputs)).toEqual(["else", "else"])
})
test("fill and reverse through a typed view change only the corresponding interval", async () => {
  const code = `export function inspect(n:number){
  const v=new Int8Array([1,2,3,4,5])
  const s=v.subarray(1,-1)
  s.fill(n,1).reverse()
  if(v[0]===1&&v[1]===-1&&v[2]===-1&&v[3]===2&&v[4]===5&&s[2]===2)return true
  return false
 }`
  expect(await paired(code, [[255], [0]])).toEqual(["then", "else"])
})
test("a helper updates a shared length and storage before each view is copied", async () => {
  const code = `let n=0
 const data=new Uint32Array(5)
 function add(x:number){if (x>0)data[n++]=x}
 export function inspect(x:number){
   n=0
   add(x)
   const saved=new Uint32Array(data.subarray(0,n))
   data[0]=0
   if(n>0&&saved[0]===x)return true
   return false
 }`
  expect(await paired(code, [[3], [0], [-1]])).toEqual(["then", "else", "else"])
})

test("a conversion hook cannot silently determine a view offset", async () => {
  const code = `export function inspect(){
  const a=new Uint8Array(4)
  const b=a.subarray({valueOf(){a[1]=2;return 1}} as any)
  if(b[0]===2)return true
  return false
 }`
  const [trace] = await replayBranchInputs([{ path: file, code }], [{ file, exportName: "inspect", args: [] }])
  expect(trace?.completion).toBe("inconclusive")
  expect(trace?.incomplete.some((b) => b.location === file + ":4")).toBe(true)
})
