import { parseSource } from "../src/lang/ts/client"
import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf, lowerTsModule } from "../src/verify/ts-dafny"
import { createOrderCompiler } from "../src/verify/ts-dafny/order-module"
import { verifyNativeBatches } from "../src/verify/ts-dafny/native-batch"

const filePath = "src/loop.ts"
const opts = { filePath, ts, backend: "native" as const, resolveImports: false }
const input = String.raw`interface Entry { flag:boolean }
function flag(a:Entry[],index:number):boolean {
  return Number.isSafeInteger(index) && index>=0 && index<a.length && a[index]!==undefined && a[index]!.flag
}
export function anyMarked(a:Entry[],p:number,limit:number):boolean {
  //@ requires 0 <= p && p <= limit && limit <= a.length
  //@ ensures \result ==> Number.isSafeInteger(p) && Number.isSafeInteger(limit) && p < limit
  if (!Number.isSafeInteger(p) || !Number.isSafeInteger(limit)) return false
  for (let i=p; i<limit; i++) {
    //@ invariant Number.isSafeInteger(i) && p <= i && i <= limit
    if (flag(a,i)) return true
  }
  return false
}`

it("checks decrease under the ranked guard, retaining sparse slots and a concrete bad branch", async () => {
  const ok = await verifyTsModuleWithBayleaf(input, opts)
  expect(ok.status, ok.reason).toBe("verified")
  expect(ok.verifiedFunctions).toEqual(["anyMarked"])
  expect(ok.receipt?.engine).toBe("bayleaf")
  expect(ok.dfySource).toContain("decreases (SpZeroRank(limit) - SpZeroRank(i))")
  expect(ok.dfySource).toContain("seq<Option<Entry>>")
})

it("replays a failed loop exit against the checked rank obligation", async () => {
  const bad = await verifyTsModuleWithBayleaf(input.replace(/return false\n}/, "return true\n}"), opts)
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ functionName: "anyMarked", ruleId: "ts/contract-violation", filePath, line: 5 })
  expect(bad.counterexamples[0]).toMatchObject({ functionName: "anyMarked", confirmedObligation: true, replayed: true })
  const replay = (a: { flag: boolean }[], p: number, limit: number) => {
    if (!Number.isSafeInteger(p) || !Number.isSafeInteger(limit)) return false
    for (let i = p; i < limit; i++) if (a[i]?.flag) return true
    return true
  }
  expect(replay([], 0, 0)).toBe(true)
})

it("does not treat an inferred metric as proof when the induction can stall", async () => {
  const source = input.replace("i++)", "i = i)")
  const mod = await lowerTsModule(ts, await parseSource(filePath, source), [], undefined, true)
  const compiler = createOrderCompiler(mod, false, false, true)
  const root = await compiler.lower(mod.functions.find((f) => f.name === "anyMarked")!)
  expect(root).toBeDefined()
  const [proof] = await verifyNativeBatches(compiler.compiledModule(), [root!], opts)
  expect(proof?.verifiedFunctions).toEqual([])
  expect(proof?.receipt).toBeUndefined()
  expect(proof?.members).toContainEqual(expect.objectContaining({ name: "SP_Loop_Order.anyMarked", kind: "correctness", outcome: "Errors" }))
})
