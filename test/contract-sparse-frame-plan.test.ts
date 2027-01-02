import { expect, it } from "bun:test"
import { createVcCache, type VcCacheKey } from "../src/verify/cache"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/cursor.ts"
const source = String.raw`type Cell = { code:string }
type State = { ok:boolean; pos:number; seen:Map<number,string> }
function readable(rows:Cell[],i:number):boolean {
  return Number.isSafeInteger(i) && i>=0 && i<rows.length && rows[i]!==undefined
}
function mark(s:State,p:number):State {
  let next:State={...s,ok:true,pos:p}
  next.seen.set(s.pos,"read")
  return next
}
export function step(rows:Cell[],s:State):State {
  //@ requires 0 <= s.pos && s.pos <= rows.length
  //@ ensures \result.ok ==> \result.pos == s.pos + 1
  //@ ensures !\result.ok ==> Object.is(\result.pos,s.pos)
  //@ ensures \result.pos <= rows.length
  //@ ensures \result.ok ==> readable(rows,s.pos)
  //@ ensures \result.ok ==> \result.seen.get(s.pos) === "read"
  if (readable(rows,s.pos)) return mark(s,s.pos+1)
  return {...s,ok:false}
}`

const run = async (code: string) => {
  const disk = createVcCache()
  const lookups: string[] = []
  const get = (key: VcCacheKey) => {
    lookups.push(key.logic)
    return disk.get(key)
  }
  const result = await verifyTsModuleWithBayleaf(code, { filePath, backend: "native", cache: { ...disk, get }, resolveImports: false })
  return { result, lookups }
}

it("proves a sparse caller and its heap updates without probing the same postcondition in scalar FP", async () => {
  const { result, lookups } = await run(source)
  expect(result.status, JSON.stringify(result.findings)).toBe("verified")
  expect(result.verifiedFunctions).toEqual(["step"])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  expect(result.members).toContainEqual(expect.objectContaining({ name: "SP_Cursor_Order.step", kind: "correctness", outcome: "Correct" }))
  expect(result.dfySource).toContain("seq<Option<Cell>>")
  expect(result.dfySource).toContain("SpZeroRank")
  expect(lookups).toContain("DAFNY")
  expect(lookups).not.toContain("QF_FP")
})

it("keeps a scalar SMT witness for the absent slot in the changed branch", async () => {
  const wrong = source.replace("return {...s,ok:false}", "return {...s,ok:false,pos:s.pos+1}")
  const { result, lookups } = await run(wrong)
  expect(result.status, JSON.stringify(result.findings)).toBe("sat")
  expect(result.verifiedFunctions).toEqual([])
  expect(result.receipt).toBeUndefined()
  expect(result.findings[0]).toMatchObject({ filePath, line: 11, functionName: "step", ruleId: "ts/contract-violation", level: "smt-proved" })
  expect(result.counterexamples[0]).toMatchObject({ functionName: "step", confirmedObligation: true, replayed: true })
  expect(result.counterexamples[0]?.bindings).toMatch(/rows = (?:\[\]|Object\.assign\(new Array\(1\), \{\}\)), s\.pos = -?0,/)
  expect(lookups).toContain("QF_FP")
  const rows = Array<{ code: string }>(1)
  const step = (pos: number) => (rows[pos] !== undefined ? { ok: true, pos: pos + 1 } : { ok: false, pos: pos + 1 })
  const changed = step(0)
  expect(changed.ok).toBe(false)
  expect(Object.is(changed.pos, 0)).toBe(false)
})

it("does not certify an interrupted sparse caller", async () => {
  const controller = new AbortController()
  controller.abort()
  const result = await verifyTsModuleWithBayleaf(source, { filePath, backend: "native", resolveImports: false, signal: controller.signal })
  expect(result.status).toBe("timeout")
  expect(result.verifiedFunctions).toEqual([])
  expect(result.receipt).toBeUndefined()
})
