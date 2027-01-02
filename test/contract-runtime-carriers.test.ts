import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { FpTerms } from "../src/verify/ts-dafny/fp-terms"
import { floatModel } from "../src/verify/ts-dafny/fp-witness"

const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath: "carriers.ts", resolveImports: false, timeoutMs: 15000 })

it("keeps a string length attached to its own input and realizes a length-only witness", () => {
  const t = new FpTerms()
  t.placeholder("num", "fpv")
  const text = t.placeholder("utf16", "fpv")
  t.registerText(text.text)
  const length = t.bool("(= " + t.lengthOf(text.text) + " 47)")
  const projected = t.script([length], true)
  expect(projected).toContain("(declare-const fpl_1 Int)")
  expect(projected).not.toContain("declare-const fpv_1 ")
  expect(floatModel("(define-fun fpl_1 () Int 47)").get("fpv_1")).toBe("\0".repeat(47))
  const body = t.bool("(= (seq.nth fpv_1 0) #x0071)")
  const full = t.script([length, body], true)
  expect(full).toContain("(declare-const fpv_1 ")
  expect(full).toContain("(assert (= fpl_1 (seq.len fpv_1)))")
  const model = "(define-fun fpl_1 () Int 1) (define-fun fpv_1 () (Seq (_ BitVec 16)) (seq.unit #x0071))"
  expect(floatModel(model).get("fpv_1")).toBe("q")
  expect(floatModel("(define-fun fpl_1 () Int 9007199254740991)").has("fpv_1")).toBeFalse()
})

it("uses SameValueZero for Map and Set keys including signed zero and NaN", async () => {
  const code = String.raw`
 export function remembered(s:Map<number,string>, key:number):boolean {
   //@ ensures \result
   s.set(key,"seen")
   return s.has(key) && s.get(key)==="seen"
 }
 export function known(s:Set<number>, key:number):boolean {
   //@ ensures \result
   s.add(key)
   return s.has(key)
 }
 export function zero(s:Map<number,boolean>):boolean{
   //@ ensures \result
   s.set(-0,true)
   return s.get(0)===true
 }`
  const good = await verify(code)
  expect(good.status, good.reason).toBe("verified")
  expect(good.verifiedCount).toBe(3)
  const bad = await verify(code.replace("s.has(key) &&", "key === key &&"))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.counterexamples.some((c) => c.functionName === "remembered" && c.replayed)).toBeTrue()
}, 45000)

it("propagates native collection edits through a copied record and a recursive sibling", async () => {
  const code = String.raw`
 type Rule={name:string, parts:Rule[]}
 type State={items:Map<number,string>,rule:Rule}
 export function add(s:State,k:number): boolean {
   //@ ensures \result
   const copy:State={...s}
   copy.items.set(k,"ok")
   return s.items.get(k)==="ok"
 }`
  const good = await verify(code)
  expect(good.status, good.reason).toBe("verified")
  const bad = await verify(code.replace('==="ok"', '!=="ok"'))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.counterexamples.some((c) => c.functionName === "add" && c.replayed)).toBeTrue()
}, 45000)

it("checks numeric map keys over declared element domains and replays the actual key", async () => {
  const code = String.raw`
 type Role = "source" | "target"
 interface Cursor { roles:Map<number, Role>; position:number }
 export function mark(state:Cursor, key:number, role:Role):Cursor {
   //@ ensures Object.is(\result.position, state.position)
   //@ ensures \result.roles.get(key) === role
   const copy:Cursor = {...state}
   copy.roles.set(key,role)
   return copy
 }`
  const good = await verify(code)
  expect(good.status, good.reason).toBe("verified")
  expect(good.verifiedFunctions).toEqual(["mark"])
  const bad = await verify(code.replace("copy.roles.set(key,role)", 'copy.roles.set(key, "target")'))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.counterexamples.some((c) => c.functionName === "mark" && c.replayed && c.confirmedObligation)).toBeTrue()
}, 45000)
