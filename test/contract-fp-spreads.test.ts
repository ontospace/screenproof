import { parseSource } from "../src/lang/ts/client"
import { verifyNativeBatches } from "../src/verify/ts-dafny/native-batch"
import { createOrderCompiler } from "../src/verify/ts-dafny/order-module"
import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { createVcCache } from "../src/verify/cache"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const check = async (code: string) =>
  verifyTsModuleWithBayleaf(code, { ts, filePath: "policy.ts", resolveImports: false, backend: "native", timeoutMs: 20_000, cache: createVcCache() })

const rejected = async (source: string, name: string) => {
  const got = await check(source)
  expect(got.status, JSON.stringify(got.findings)).toBe("sat")
  expect(got.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: name }))
  expect(got.counterexamples).toContainEqual(expect.objectContaining({ replayed: true, confirmedObligation: true, functionName: name }))
}

it("translates the identity of a record spread together with its optional Math.min and Math.max operands", async () => {
  const source = String.raw`
 interface Reading { x:number|null; y:number }
 export const choose = (r:Reading,hold=false):Reading=>{
  //@ ensures hold ==> \result === r
  //@ ensures !hold ==> \result !== r
  //@ ensures !hold && (r.x === null || Number.isNaN(r.x)) ==> Object.is(\result.x,r.y)
  //@ ensures !hold && r.x !== null && r.x > r.y ==> Object.is(\result.x,r.y)
  if(hold) return r
  const chosen=r.x===null || Number.isNaN(r.x) ? r.y : Math.min(r.x, Math.max(r.y, r.y))
  return {...r, x:chosen}
 }`
  const proof = await check(source)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.receipt).toMatchObject({ engine: "smt", status: "verified" })
  expect(proof.verifiedFunctions).toEqual(["choose"])
  await rejected(source.replace("Math.min(r.x,", "Math.max(r.x,"), "choose")
}, 50_000)

it("checks the FP64 spread identity and every selected value directly in Bayleaf", async () => {
  const source = String.raw`
 interface Reading { x:number|null; y:boolean }
 export const select = (r:Reading,hold:boolean):Reading=>{
  //@ ensures hold ==> \result === r
  //@ ensures !hold ==> \result !== r
  //@ ensures !hold ==> \result.y === r.y && \result.x === null
  if(hold) return r
  return {...r, x:null}
 }`
  const native = async (code: string) => {
    const module = await lowerTsModule(ts, await parseSource("select.ts", code))
    const fp = createOrderCompiler(module, true)
    const fn = await fp.lower(module.functions.find((f) => f.name === "select")!)
    expect(fn).toBeDefined()
    const [result] = await verifyNativeBatches(fp.compiledModule(), [fn!], { filePath: "select.ts", ts, backend: "native", timeoutMs: 20_000, cache: createVcCache() })
    return result!
  }
  const proof = await native(source)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(proof.verifiedFunctions).toEqual(["select"])
  expect(proof.dfySource).toContain("Option<fp64>")
  expect(proof.dfySource).not.toContain("Option<int>")
  const wrong = await native(source.replace("if(hold) return r", "if(hold) return {...r}"))
  expect(wrong.status).toBe("sat")
  expect(wrong.counterexamples).toContainEqual(expect.objectContaining({ functionName: "select", replayed: true, confirmedObligation: true }))
}, 50_000)
