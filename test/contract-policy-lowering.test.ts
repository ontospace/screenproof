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

it("checks typed defaults without assuming the caller used the default", async () => {
  const source = String.raw`
export const allowed = (distance: number | null, test = false): boolean => {
  //@ ensures \result <==> test && distance !== null && distance <= 5
  return test && distance !== null && distance <= 5
}`
  await proven(source, "allowed")
  await rejected(source.replace("return test &&", "return !test &&"), "allowed")
}, 50_000)

it("applies runtime string length bounds inside records at calls", async () => {
  const source = String.raw`
interface State { route:string; elapsed:number }
const busy = (path:string): boolean => path.includes("a")
export const stop = (s:State):boolean=>{
  //@ ensures \result <==> s.route.includes("a") || s.elapsed > 1
  return busy(s.route) || s.elapsed > 1
}`
  const proof = await proven(source, "stop")
  expect(proof.dfySource).toContain("|s.route| <= 9007199254740991")
  await rejected(source.replace("return busy(s.route)", "return !busy(s.route)"), "stop")
}, 50_000)

it("checks the body of an exhaustive switch used in a contract", async () => {
  const source = String.raw`
type Mode = "low" | "mid" | "high"
const rank = (v:Mode): number => {
 //@ ensures \result == (v === "low" ? -1 : v === "mid" ? 0 : 1)
 switch(v){
   case "low": return -1
   case "mid": return 0
   case "high": return 1
 }
}
export const rises = (v:Mode): boolean => {
  //@ ensures \result <==> v === "high"
  return rank(v) > 0
}`
  const proof = await proven(source, "rises")
  expect(proof.dfySource).toContain("by method")
  await rejected(source.replace('case "high": return 1', 'case "high": return 0'), "rank")
}, 50_000)

it("retains the optional boolean returned by an array callback before a nullish fallback", async () => {
  const source = String.raw`
interface Item { id:string }
interface Folder { items: readonly Item[] }
export const contains = (folder:Folder | undefined, count:number):boolean=>{
  //@ ensures folder === undefined ==> !\result
  //@ ensures count < 0 ==> !\result
  return count >= 0 && (folder?.items.some((x) => x.id === "ready") ?? false)
}`
  const proof = await proven(source, "contains")
  expect(proof.dfySource).toContain("Some((exists")
  await rejected(source.replace("?? false", "?? true"), "contains")
}, 50_000)

it("checks nullish identity on unknown values without assuming a JSON payload", async () => {
  const source = String.raw`
 export const received = (data: unknown):boolean=>{
   //@ ensures \result <==> data !== null
   return data !== null
 }`
  await proven(source, "received")
  await rejected(source.replace("return data !== null", "return data !== undefined"), "received")
}, 50_000)

it("preserves SameValue, signed zero, NaN and reference identity for unknown inputs", async () => {
  const source = String.raw`
 export const same = (data: unknown):boolean=>{
   //@ ensures \result
   return Object.is(data,data)
 }`
  const proof = await proven(source, "same")
  expect(proof.dfySource).toContain("SpJsSameValue")
  await rejected(source.replace("Object.is(data,data)", "data === data"), "same")
  const pair = String.raw`
 export const pair = (a:unknown,b:unknown):boolean=>{
   //@ ensures \result <==> Object.is(a,b)
   return Object.is(b,a)
 }`
  await proven(pair, "pair")
  await rejected(pair.replace("Object.is(b,a)", "b === a"), "pair")
}, 90_000)

it("preserves opaque object identity and optional fields", async () => {
  const source = String.raw`
 interface Notice { metadata?:object }
 export const configured = (n:Notice):boolean=>{
  //@ ensures \result <==> n.metadata !== undefined
  return !!n.metadata
 }`
  await proven(source, "configured")
  await rejected(source.replace("return !!n.metadata", "return false"), "configured")
}, 50_000)

it("distinguishes nonempty strings and objects from empty or absent values", async () => {
  const source = String.raw`
 interface Notice { at?: Date|string|null }
 export const stamped = (n:Notice):boolean=>{
  //@ ensures \result <==> n.at !== undefined && n.at !== null && n.at !== ""
  return !!n.at
 }`
  await proven(source, "stamped")
  await rejected(source.replace("return !!n.at", "return n.at != null"), "stamped")
}, 50_000)

it("does not claim unknown inputs are never arrays", async () => {
  const result = await check(String.raw`
 export const list = (a:unknown):boolean=>{
   //@ ensures !\result
   return Array.isArray(a)
 }`)
  expect(result.status).toBe("unknown")
  expect(result.verifiedFunctions).not.toContain("list")
}, 25_000)

it("resolves named predicates on sparse record arrays and rejects a changed callback", async () => {
  const source = String.raw`
 interface Slot { value: unknown; pending:boolean }
 const empty = (entry: Slot):boolean => entry.value === undefined && !entry.pending
 export const done = (items:readonly Slot[]):boolean=>{
  //@ ensures \result <==> forall(i, 0 <= i && i < items.length && items[i] !== undefined ==> items[i].value === undefined && !items[i].pending)
  return items.every(empty)
 }`
  await proven(source, "done")
  await rejected(source.replace("&& !entry.pending", "&& entry.pending"), "done")
  await proven(source.replaceAll("empty", "gone").replace("items.every(gone)", "items.every(s => gone(s))"), "done")
}, 70_000)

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
