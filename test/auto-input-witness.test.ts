import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const path = "src/command.ts"
const code = "ts/unreachable-or-assertion-fail"
const inspect = async (source: string, line: number) => runAutoProofs([{ path, code: source }], { enabledRuleIds: new Set([code]), explainBranches: new Set([path + ":" + line]) })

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

test("an exception after a parser branch preserves the visit, but one before it blocks that visit", async () => {
  const source = `export function parse(raw:string) {
  if(raw.length===0)return false
  let i=0
  while(i<raw.length && /\\s/.test(raw[i]))i++
  if(i>=raw.length)return true
  throw new Error("invalid")
}`
  const changed = source.replace("if(i>=raw.length)", 'if (i<raw.length)throw new Error("invalid"); if(i>=raw.length)')
  const live = await inspect(source, 5)
  const guard = "i>=raw.length"
  const before = await inspect(changed, 5)
  const arm = (result: typeof live, direction: "then" | "else") => result.branches!.find((b) => b.condition === guard && b.arm === direction)
  expect(arm(live, "then")).toMatchObject({ status: "reachable", level: "static-ir-proved", witness: ['parse(" ")'] })
  expect(arm(live, "else")).toMatchObject({ status: "reachable", level: "static-ir-proved", witness: ['parse("!")'] })
  expect(arm(before, "then")).toMatchObject({ status: "reachable", level: "static-ir-proved", witness: ['parse(" ")'] })
  expect(arm(before, "else")).toMatchObject({ status: "unreachable", level: "smt-proved" })
  for (const body of [source, changed]) {
    const instrumented = body.replace("if(i>=raw.length)", "hits.push(i>=raw.length); if(i>=raw.length)")
    const hits: boolean[] = []
    const js = new Bun.Transpiler({ loader: "ts" }).transformSync(instrumented.replace("export ", ""))
    const parse = Function("hits", js + "\nreturn parse")(hits)
    expect(parse(" ")).toBe(true)
    expect(() => parse("!")).toThrow("invalid")
    expect(hits).toEqual(body === source ? [true, false] : [true])
  }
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
  const ordinary = await runAutoProofs([{ path, code: source }], { enabledRuleIds: new Set([code]) })
  expect(ordinary.branches).toBeUndefined()
  expect(ordinary.proved).toEqual(result.proved)
  expect(ordinary.findings).toEqual(result.findings)
  expect(result.branches?.map((item) => [item.column, item.arm, item.status])).toEqual([
    [5, "then", "reachable"],
    [5, "else", "reachable"],
    [26, "then", "inconclusive"],
    [26, "else", "inconclusive"],
  ])
}, 15000)

for (const count of [6, 8])
  test(`a numeric entry crosses a loop cutoff at ${count}`, async () => {
    const source = `export function count(n:number){
  if(n<${count})return "short"
  let i=0
  while(i<n&&i<10)i++
  if(i===${count})return true
  return false
}`
    const result = await inspect(source, 5)
    const native = compile(source, "count") as unknown as (n: number) => unknown
    expect(result.branches?.find((b) => b.arm === "then")).toMatchObject({
      status: "reachable",
      level: "static-ir-proved",
      location: path + ":5",
      witness: ["count(" + count + ")"],
    })
    // NaN passes the first comparison and never enters the loop.
    // Keep this solver witness even when another concrete input works.
    expect(result.branches?.find((b) => b.arm === "else")).toMatchObject({ status: "reachable", level: "smt-proved", location: path + ":5", witness: ["n = NaN"] })
    expect(native(count)).toBe(true)
    expect(native(count + 1)).toBe(false)
    expect(native(Number.NaN)).toBe(false)
    const ordered = source.replace(`n<${count}`, `!(n>=${count})`)
    const changed = await inspect(ordered, 5)
    expect(changed.branches?.find((b) => b.arm === "else")).toMatchObject({ status: "reachable", level: "static-ir-proved", witness: ["count(" + (count + 1) + ")"] })
    expect((compile(ordered, "count") as unknown as (n: number) => unknown)(Number.NaN)).toBe("short")
  }, 15000)

test("a required byte-array field can exhaust a run without changing a previous element", async () => {
  const source = `type Packet={bytes:Uint8Array}
export function parse(packet:Packet){
 const bytes=packet.bytes
 if(bytes.length<6||bytes[0]!==8)return undefined
 let i=1
 while(i<bytes.length&&bytes[i]===7)i++
 if(i===bytes.length)return true
 return false
}`
  const result = await inspect(source, 7)
  const native = compile(source, "parse") as unknown as (p: { bytes: Uint8Array }) => unknown
  expect(result.branches?.find((b) => b.arm === "then")).toMatchObject({
    status: "reachable",
    location: path + ":7",
    witness: expect.arrayContaining(["parse with packet.bytes = new Uint8Array([8,7,7,7,7,7])"]),
  })
  expect(result.branches?.find((b) => b.arm === "else")).toMatchObject({ status: "reachable", level: "smt-proved", location: path + ":7" })
  const bytes = new Uint8Array([8, 7, 7, 7, 7, 7])
  expect(native({ bytes })).toBe(true)
  bytes[5] = 6
  expect(native({ bytes })).toBe(false)
}, 15000)
