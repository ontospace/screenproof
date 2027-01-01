import { parseSource } from "../src/lang/ts/client"
import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { createVcCache } from "../src/verify/cache"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
const ts = (await loadTypeScript())!
const run = async (source: string, signal?: AbortSignal) =>
  verifyTsModuleWithBayleaf(source, { ts, filePath: "offset.ts", backend: "native", cache: createVcCache(), resolveImports: false, timeoutMs: 16_000, signal })
const additive = String.raw`
 const offset=5 * 60
 export const total = (x:number, y:number=offset):number=>{
   //@ ensures !Number.isNaN(x) && y>=0 && Number.isFinite(y) ==> \result >= x
   //@ ensures !Number.isNaN(x) && y<=0 && Number.isFinite(y) ==> \result <= x
   return x + y
 }`
it("checks every effective defaulted argument under both addition bounds", async () => {
  const result = await run(additive)
  expect(result.status, JSON.stringify(result.findings)).toBe("verified")
  expect(result.verifiedFunctions).toEqual(["total"])
  expect(result.receipt).toMatchObject({ engine: "smt", status: "verified", ruleId: "ts-dafny/fp-probe" })
  const bad = await run(additive.replace("return x + y", "return x - y"))
  expect(bad.status).toBe("sat")
  expect(bad.findings).toContainEqual(expect.objectContaining({ functionName: "total", ruleId: "ts/contract-violation" }))
  expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "total", replayed: true, confirmedObligation: true }))
}, 45_000)
it("preserves signed zero, infinities and NaN when the enclosure alone is insufficient", async () => {
  const precise = String.raw`
 export const add = (a:number, b=0):number=>{
   //@ ensures a===0 && b===0 ==> (Object.is(\result,-0) <==> Object.is(a,-0) && Object.is(b,-0))
   //@ ensures Number.isNaN(a) || Number.isNaN(b) ==> Number.isNaN(\result)
   //@ ensures a===Infinity && b===-Infinity ==> Number.isNaN(\result)
   return a+b
 }`
  const result = await run(precise)
  expect(result.status, JSON.stringify(result.findings)).toBe("verified")
  expect(result.receipt).toMatchObject({ engine: "smt", status: "verified" })
  const bad = await run(precise.replace("return a+b", "return a"))
  expect(bad.status).toBe("sat")
  expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "add", replayed: true, confirmedObligation: true }))
}, 45_000)
it("does not treat a call, write or rest binding as an inert primitive default", async () => {
  for (const param of ["y:number=read()", "y:number=(x=7)", "...y:number[]"]) {
    const program = await lowerTsModule(ts, await parseSource("params.ts", additive.replace("y:number=offset", param)))
    const root = program.functions.find((f) => f.name === "total")!
    expect(root.unresolvedCallParameters).toBe(true)
    expect(root.inertDefaultBindings).toBeUndefined()
  }
})
