import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const path = "src/command.ts"
const code = "ts/unreachable-or-assertion-fail"
const inspect = (source: string, line: number) => runAutoProofs([{ path, code: source }], { enabledRuleIds: new Set([code]), explainBranches: new Set([path + ":" + line]) })

const compile = (source: string, name: string): ((raw: string) => unknown) => {
  const body = new Bun.Transpiler({ loader: "ts" }).transformSync(source.replace("export ", ""))
  return Function(body + "\nreturn " + name)()
}

for (const [name, mark, count] of [
  ["scan", "#", 3],
  ["scan", "#", 2],
  ["decode", "@", 3],
] as const) {
  test(`${name} can exhibit both sides of a count comparison after a loop of ${count} characters`, async () => {
    const source = `export function ${name}(raw:string){
  const data=raw.trim()
  if (data[0]!=="${mark}") return undefined
  let i=1
  while(i<data.length&&data[i]>='2'&&data[i]<='8') i++
  if(i-1===${count})return true
  return false
}`
    const result = await inspect(source, 6)
    const native = compile(source, name)
    expect(result.findings).toEqual([])
    expect(result.branches).toHaveLength(2)
    for (const arm of ["then", "else"] as const) {
      const item = result.branches?.find((o) => o.arm === arm)
      const arg = mark + (arm === "then" ? "2".repeat(count) : "")
      expect(item).toMatchObject({
        location: path + ":6",
        column: 6,
        condition: "i-1===" + count,
        status: "reachable",
        level: "static-ir-proved",
        queryDigests: [],
        witness: [name + "(" + JSON.stringify(arg) + ")"],
      })
      expect(native(arg)).toBe(arm === "then")
    }
  })
}

test("a wrapper that changes what reaches a helper cannot be bypassed by replay", async () => {
  const source = `function classify(s:string){
 if(s[0]===" ")return true
 return false
}
export function publicCall(text:string){return classify(text.trim())}`
  const open = await inspect(source, 2)
  expect(open.branches?.find((b) => b.arm === "then")).toMatchObject({ location: path + ":2", status: "inconclusive" })
  const changed = source.replace("text.trim()", "text")
  const live = await inspect(changed, 2)
  expect(live.branches?.find((b) => b.arm === "then")).toMatchObject({ location: path + ":2", status: "reachable", level: "static-ir-proved", witness: ['publicCall(" ")'] })
  expect(compile(source, "publicCall")(" ")).toBe(false)
  expect(compile(changed, "publicCall")(" ")).toBe(true)
})

test("a concrete sibling cannot close a path through an opaque operation", async () => {
  const source = `declare function external(text:string):boolean
export function inspect(text:string) {
  if (text.trim()==="#" && external(text))return 1
  return 0
}`
  const result = await inspect(source, 3)
  expect(result.branches?.find((b) => b.arm === "then")).toMatchObject({ status: "inconclusive" })
  expect(result.branches?.find((b) => b.arm === "else")).toMatchObject({ status: "reachable", level: "static-ir-proved", witness: ['inspect("")'] })
  expect(result.proved).toEqual([])
})

test("a complete pair closes exactly one guard on a line with two exhausted obligations", async () => {
  const source = `declare function opaque(t:string):boolean
export function evaluate(t:string){
 let x=0
 if(t.trim()==="skip"){${"x+=1;".repeat(7000)}}
 if(t==="!")return 1; if(opaque(t))return 2
 return x
}`
  const result = await inspect(source, 5)
  expect(result.proved).toEqual([
    expect.objectContaining({
      ruleId: code,
      subject: path + ":5",
      level: "static-ir-proved",
      property: 'Both arms of `t==="!"` are reachable at column 5.',
      detail: 'then via evaluate("!"). else via evaluate("")',
    }),
  ])
  expect(result.findings).toEqual([expect.objectContaining({ code, location: path + ":5", column: 26, severity: "inconclusive" })])
  expect(result.branches?.map((item) => [item.column, item.arm, item.status])).toEqual([
    [5, "then", "reachable"],
    [5, "else", "reachable"],
    [26, "then", "inconclusive"],
    [26, "else", "inconclusive"],
  ])
}, 15000)
