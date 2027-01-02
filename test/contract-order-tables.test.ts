import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/textual.ts"
const check = (code: string, signal?: AbortSignal) =>
  verifyTsModuleWithBayleaf(code, {
    filePath,
    backend: "native",
    resolveImports: false,
    ...(signal ? { signal } : {}),
  })
const plan = String.raw`type Row = { ready:boolean, start:number }
type Result = { slot:number, at:number }
export function plan(spNumberSum:number|null, interval:number, rows:readonly Row[]):Result {
  //@ requires interval > 0
  //@ ensures \result.slot !== -1 ==> 0 <= \result.slot && \result.slot < rows.length && rows[\result.slot] !== undefined
  //@ ensures \result.slot !== -1 ==> \result.at >= rows[\result.slot].start
  //@ ensures \result.slot !== -1 && spNumberSum !== null ==> \result.at >= spNumberSum + interval
  let slot = -1
  for (let i = 0; i < rows.length; i++) {
    //@ invariant 0 <= i && i <= rows.length
    //@ invariant slot !== -1 ==> 0 <= slot && slot < i && rows[slot] !== undefined && Number.isFinite(rows[slot].start)
    //@ decreases rows.length - i
    const row=rows[i]
    if(row!==undefined && row.ready && Number.isFinite(row.start))slot=i
  }
  if(slot === -1)return {slot:-1,at:0}
  const start=rows[slot]!.start
  const floor=spNumberSum!==null ? spNumberSum + interval:null
  if(floor!==null && !Number.isFinite(floor))return {slot:-1,at:0}
  return {slot,at:floor!==null&&floor>start?floor:start}
}`
const replay = async (source: string, ...args: unknown[]) => {
  const js = await ts.transpileModule(source.replace("export function", "function"), filePath, { target: ts.ScriptTarget.ESNext })
  const out: unknown = new Function("args", `${js}\nreturn plan(...args)`)(args)
  return out
}
const proved = async (source: string) => {
  const proof = await check(source)
  expect(proof.status, proof.reason).toBe("verified")
  expect(proof.verifiedFunctions).toEqual(["plan"])
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", ruleId: "ts-dafny/contract", status: "verified" })
  const obligations = proof.members.filter((m) => m.name === "SP_Textual_Order.plan" && m.outcome === "Correct")
  expect(obligations.map((m) => m.kind).toSorted()).toEqual(["correctness", "well-formedness"])
  expect(proof.dfySource).toContain("method plan(spNumberSum: Option<int>, interval: int, rows: seq<Option<Row>>, spNumberSum_: map<(int, int), int>)")
  expect(proof.dfySource).toContain("SpBigIntOfRank(SpZeroRank(result.slot))")
  expect(proof.dfySource).not.toContain("assume ")
  return proof
}
it("proves a guarded floor for a sparse selection for every deterministic sum table", async () => {
  const proof = await proved(plan)
  expect(proof.dfySource).toContain("if spNumberSum.Some? then spNumberSum.value")
  expect(proof.dfySource.split("spNumberSum_[").length).toBeGreaterThan(2)
  const rows = Array<{ ready: boolean; start: number }>(2)
  rows[1] = { ready: true, start: -0 }
  expect(await replay(plan, null, Infinity, rows)).toEqual({ slot: 1, at: -0 })
  expect(await replay(plan, 1, 0.5, rows)).toEqual({ slot: 1, at: 1.5 })
  for (const last of [Number.MAX_VALUE, Infinity, NaN]) expect(await replay(plan, last, Number.MAX_VALUE, rows)).toEqual({ slot: -1, at: 0 })
})
it("uses the caller's sum map and checked optional projection in a helper and a postcondition", async () => {
  const throughCall = "function plus(a:number,b:number):number { return a+b }\n" + plan.replaceAll("spNumberSum + interval", "plus(spNumberSum, interval)")
  const proof = await proved(throughCall)
  expect(proof.members).toContainEqual(expect.objectContaining({ name: "SP_Textual_Order.plus", outcome: "Correct" }))
  expect(proof.dfySource).toContain("function plus(a: int, b: int, spNumberSum_: map<(int, int), int>)")
  const call = "plus(spNumberSum.value, interval, spNumberSum_)"
  expect(proof.dfySource.split("\n").some((line) => line.trimStart().startsWith("ensures ") && line.includes(call))).toBe(true)
  expect(proof.dfySource).toContain(`Some(${call})`)
})
it("refutes the wrong floor on an enabled selector combination and reports a replay only", async () => {
  const wrong = plan
    .replace("plan(spNumberSum", "plan(allow:boolean,blocked:boolean,spNumberSum")
    .replace("let slot = -1", "if(!allow||blocked)return {slot:-1,at:0}\n  let slot = -1")
    .replace("floor>start", "floor<start")
  const failure = await check(wrong)
  expect(failure.status, failure.reason).toBe("sat")
  expect(failure.receipt).toBeUndefined()
  expect(failure.verifiedFunctions).toEqual([])
  const bindings = 'allow = true, blocked = false, spNumberSum = 1, interval = 1, rows = [{"ready": true, "start": 1}], result = {"slot": 0, "at": 1}'
  expect(failure.findings[0]).toMatchObject({ filePath, line: 3, functionName: "plan", ruleId: "ts/contract-violation", level: "property-checked", counterexample: bindings })
  expect(failure.counterexamples[0]).toMatchObject({ filePath, line: 3, functionName: "plan", confirmedObligation: true, replayed: true, bindings })
  const input = [true, false, 1, 1, [{ ready: true, start: 1 }]]
  expect(await replay(wrong, ...input)).toEqual({ slot: 0, at: 1 })
  expect(await replay(wrong.replace("floor<start", "floor>start"), ...input)).toEqual({ slot: 0, at: 2 })
})
it("discards an unconfirmed table countermodel and proves a precise zero sum with Float64", async () => {
  const source = String.raw`export function total(rows:readonly string[], x:number, y:number):number {
  //@ requires x === 0 && y === 0
  //@ ensures \result === 0
  for (let i=0; i<rows.length; i++) {
    //@ invariant 0 <= i && i <= rows.length
    //@ decreases rows.length-i
    if (rows[i] !== undefined) return x+y
  }
  return x+y
}`
  const proof = await check(source)
  expect(proof.status, proof.reason).toBe("verified")
  expect(proof.verifiedFunctions).toEqual(["total"])
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  expect(proof.members).toContainEqual(expect.objectContaining({ name: "SP_Textual_Float64.total", outcome: "Correct", kind: "correctness" }))
  expect(proof.dfySource).toContain("result := SpFpAdd(x, y)")
  expect(proof.dfySource).not.toContain("spNumberSum")
  expect(proof.counterexamples).toEqual([])
})
it("does not attribute a proof or violation to cancelled table work", async () => {
  const stopped = await check(plan, AbortSignal.abort())
  expect(stopped.status).toBe("timeout")
  expect(stopped.receipt).toBeUndefined()
  expect(stopped.verifiedCount).toBe(0)
  expect(stopped.counterexamples).toEqual([])
})
