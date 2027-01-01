import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { createVcCache } from "../src/verify/cache"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const check = (code: string) => verifyTsModuleWithBayleaf(code, { ts, filePath: "policy.ts", resolveImports: false, backend: "native", timeoutMs: 20_000, cache: createVcCache() })

const proven = async (source: string, name: string) => {
  const proof = await check(source)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(proof.verifiedFunctions).toContain(name)
  return proof
}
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
  const proof = await proven(source, "choose")
  expect(proof.dfySource).toContain("SpFpMinimum")
  await rejected(source.replace("Math.min(r.x,", "Math.max(r.x,"), "choose")
}, 50_000)
