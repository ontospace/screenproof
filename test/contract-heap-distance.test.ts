import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/walk.ts"
const run = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath, backend: "native", resolveImports: false })
const source = String.raw`type State = { i:number; far:number; marks:Map<number,string>; history:number[] }
function mark(s:State,next:number):State {
  let update:State={...s,i:next}
  update.marks.set(s.i,"read")
  return update
}
function copied(values:number[]): boolean {
  //@ ensures values.length>0 ==> \result
  const own=[...values]
  return Object.hasOwn(own,0)
}
export function walk(xs:string[], s:State):State {
  //@ requires Number.isSafeInteger(s.i) && 0 <= s.i && s.i <= xs.length
  //@ ensures \result.i <= xs.length
  //@ ensures Object.is(\result.far,s.far)
  let p=s
  while (p.i < xs.length && xs[p.i] !== undefined) {
    //@ invariant Number.isSafeInteger(p.i) && 0 <= p.i && p.i <= xs.length
    //@ invariant Object.is(p.far,s.far)
    //@ decreases xs.length - p.i
    p=mark(p,p.i+1)
  }
  return p
}`

it("checks allocation parity, nested slot refinements and exact distance through a mutating call", async () => {
  const ok = await run(source)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions?.toSorted()).toEqual(["copied", "walk"])
  expect(ok.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  expect(ok.members).toContainEqual(expect.objectContaining({ name: "SP_Walk_Order.walk", kind: "correctness", outcome: "Correct" }))
  expect(ok.dfySource).toContain("seq<Option<Option<int>>>")
  expect(ok.dfySource).toMatch(/invariant SpCollectionRefinement\d+\(p\.history\)/)
  expect(ok.dfySource).toMatch(/JsMod\(spRef_\d+\.0, 2\)/)
  expect(ok.dfySource).toContain("- SpBigIntOfRank(SpZeroRank(p.i))")
})

const cursor = String.raw`export function scan(xs:string[],start:number):number {
  //@ requires Number.isSafeInteger(start) && 0 <= start && start <= xs.length
  //@ ensures \result <= xs.length
  let i = start
  while (i < xs.length && xs[i] !== undefined) {
    //@ invariant Number.isSafeInteger(i) && 0 <= i && i <= xs.length
    //@ decreases xs.length - i
    i = i + 1
  }
  return i
}`
it("proves an exact cursor distance even if the first slot is absent", async () => {
  const ok = await run(cursor)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions).toEqual(["scan"])
  expect(ok.receipt?.engine).toBe("bayleaf")
  expect(ok.dfySource).toContain("decreases SpExactNumber(")
})

it("reports the invariant line on the failing back edge, retaining the resolved caller", async () => {
  const bad = await run(cursor.replace("i = i + 1", "i = i + 2"))
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions).toEqual([])
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ functionName: "scan", line: 6, filePath, ruleId: "ts/contract-violation", level: "smt-proved" })
  expect(bad.counterexamples[0]).toMatchObject({ functionName: "scan", line: 6, replayed: true, confirmedObligation: true })
  expect(bad.counterexamples[0]?.message).toContain("after 1 loop iteration")
  const xs = [""]
  let i = 0
  if (i < xs.length && xs[i] !== undefined) i += 2
  expect(i <= xs.length).toBe(false)
})
