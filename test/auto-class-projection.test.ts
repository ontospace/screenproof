import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
const rule = "ts/unreachable-or-assertion-fail"

const check = async (source: string, change = "", claim = "line !== row.start") => {
  const code = [
    "const mask=0xffffff",
    "class Table { constructor(private data:Uint32Array) {} read(i:number){return this.data[i] & mask} at(i:number){return new Row(this,i)} }",
    "class Row { constructor(private table:Table,private index:number){} get start(){" + source + "} }",
    "class Model { constructor(private table:Table){} get(line:number){ if(line<0)return null;return this.table.at(line)} }",
    "export function previous(line:number,m:Model){",
    "const row=m.get(line)",
    "if(row!==null && row.start===line){",
    change,
    "if(" + claim + ")return line+2",
    "}return 0}",
  ].join("\n")
  return runAutoProofs([{ path: "model.ts", code }], { enabledRuleIds: new Set([rule]), explainBranches: new Set(["model.ts:9"]) })
}

const pure = "return this.table.read(this.index)"
test("a class factory lowering composes the getter through a typed array and bitwise mask", async () => {
  const r = await check(pure)
  expect(r.findings).toContainEqual(
    expect.objectContaining({
      location: "model.ts:9",
      severity: "error",
      level: "smt-proved",
      meta: expect.objectContaining({ logic: "QF_LIA" }),
      message: expect.stringContaining("class implementations"),
    })
  )
  expect(r.branches?.find((b) => b.arm === "then")?.status).toBe("unreachable")
})

test("a write to the masked operand preserves both outcomes of the reversed comparison", async () => {
  const path = "changed.ts"
  const code = `export function compare(x:number, expected:number, flip:boolean){
    if((x & 255)===expected){
      if(flip)x=x^1
      if(expected!==(x & 255))return 1
      return 0
    }
    return -1
  }`
  const r = await runAutoProofs([{ path, code }], { enabledRuleIds: new Set([rule]), explainBranches: new Set([path + ":4"]) })
  expect(r.findings.filter((f) => f.location === path + ":4")).toEqual([])
  const arms = r.branches!
  expect(arms.map((b) => b.arm).sort()).toEqual(["else", "then"])
  const js = new Bun.Transpiler({ loader: "ts" }).transformSync(code)
  const { compare } = await import(`data:text/javascript;base64,${Buffer.from(js).toString("base64")}`)
  for (const arm of arms) {
    if (arm.status !== "reachable") throw new Error(JSON.stringify(arm))
    expect(arm.level).toBe("smt-proved")
    const input = Object.fromEntries(arm.witness.flatMap((w) => w.split(", ")).map((w) => w.split(" = ")))
    expect(compare(Number(input.x), Number(input.expected), input.flip === "true")).toBe(arm.arm === "then" ? 1 : 0)
  }
})

test("separate heap versions and side-effecting getters cannot certify the same value", async () => {
  for (const r of [await check(pure, "m.get(9)"), await check("return this.index++"), await check("return Math.random()"), await check(pure, "", "line === row.start")]) {
    expect(r.findings.some((d) => d.location === "model.ts:9" && d.severity === "error")).toBe(false)
    expect(r.branches?.some((b) => b.arm === "then" && b.status === "unreachable")).toBe(false)
  }
})

test("a changing getter on a class parameter is never treated as an immutable data slot", async () => {
  const code = "class Tick {x=0;get now(){return this.x++}}\nexport function changed(t:Tick){if(t.now===0){if(t.now!==0)return 1}return 0}"
  const r = await runAutoProofs([{ path: "tick.ts", code }], { enabledRuleIds: new Set([rule]) })
  expect(r.findings.filter((d) => d.severity === "error")).toEqual([])
})

test("get and set operate on the same input receiver and execute in order", async () => {
  const code = "class Box {x=1;get n(){return this.x}set n(value:number){this.x=value+2}}\nexport function use(t:Box){t.n=5;if(t.n!==7)return 1;return 0}"
  const r = await runAutoProofs([{ path: "setter.ts", code }], { enabledRuleIds: new Set([rule]) })
  expect(r.findings).toContainEqual(expect.objectContaining({ location: "setter.ts:2", severity: "error" }))
})
test("symbolic JS bitwise operations use the low word and signed results", async () => {
  const file = {
    path: "bits.ts",
    code: [
      "export function masked(x:number){return 3/((x&15)+1)}",
      "export function odd(x:number){return 1/(x|1)}",
      "export function toggled(x:number){return 1/((x^x)+2)}",
      "export function zero(x:number){return 3/(x^7)}",
    ].join("\n"),
  }
  const r = await runAutoProofs([file], { enabledRuleIds: new Set(["ts/div-by-zero"]), smtTimeoutMs: 3500 })
  expect(r.proved.map((p) => p.subject)).toEqual(["bits.ts:1", "bits.ts:2", "bits.ts:3"])
  expect(r.findings).toEqual([expect.objectContaining({ severity: "error", location: "bits.ts:4" })])
  const n = Number(r.findings[0]!.counterexample!.split("x = ")[1]!.split(",")[0])
  expect(n ^ 7).toBe(0)
})
