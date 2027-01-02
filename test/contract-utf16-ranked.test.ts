import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/scanner.ts"
const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false })
const search = String.raw`export function seek(text:string,needle:number,offset:number):number {
  //@ requires Number.isSafeInteger(offset)
  //@ requires 0 <= offset && offset <= text.length
  //@ ensures Number.isSafeInteger(\result)
  //@ ensures \result == -1 || (offset <= \result && \result < text.length && text.charCodeAt(\result) === needle)
  for(let p=offset;p<text.length;p++) {
    //@ invariant Number.isSafeInteger(p)
    //@ invariant offset <= p && p <= text.length
    if(text.charCodeAt(p) === needle)return p
  }
  return -1
}`

it("proves code-unit search with a checked integer cursor and an unrestricted Number needle", async () => {
  const result = await verify(search)
  expect(result.status, result.reason).toBe("verified")
  expect(result.verifiedFunctions).toEqual(["seek"])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", ruleId: "ts-dafny/contract", status: "verified" })
  expect(result.members).toContainEqual(expect.objectContaining({ name: "SP_Scanner_Order.seek", kind: "correctness", outcome: "Correct" }))
  expect(result.dfySource).toContain("SpUtf16NumberRank(SpUtf16CharCodeAt(text, p))")
  expect(result.dfySource).toContain("needle != 1")
  expect(result.dfySource).toContain("n.utf16Value * 18446744073709551616 else 1")
  const bad = await verify(search.replace("=== needle)return", "!== needle)return"))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ ruleId: "ts/contract-violation", level: "smt-proved", filePath, functionName: "seek", line: 1 })
  expect(bad.counterexamples[0]).toMatchObject({ replayed: true, confirmedObligation: true, functionName: "seek", bindings: 'text = "a", needle = 0, offset = 0, result = 0' })
  const replay = (s: string, needle: number) => (s.charCodeAt(0) !== needle ? 0 : -1)
  expect(replay("a", 0)).toBe(0)
  expect("a".charCodeAt(0)).not.toBe(0)
})

it("retains the operand order, fractions, infinities and out-of-range NaN", async () => {
  const source = String.raw`export function inside(text:string,lo:number,hi:number):boolean {
    //@ ensures \result <==> (text.length !== 0 && text.charCodeAt(0) > lo && hi >= text.charCodeAt(0))
    return lo < text.charCodeAt(0) && text.charCodeAt(0) <= hi
  }`
  const ok = await verify(source)
  expect(ok.status, ok.reason).toBe("verified")
  expect(ok.verifiedFunctions).toEqual(["inside"])
  expect(ok.receipt?.engine).toBe("bayleaf")
  expect(ok.dfySource).toContain("lo < SpUtf16NumberRank")
  expect(ok.dfySource).toContain("SpUtf16NumberRank(SpUtf16CharCodeAt(text, 0)) <= hi")
  const inside = (s: string, lo: number, hi: number) => lo < s.charCodeAt(0) && s.charCodeAt(0) <= hi
  expect(inside("", -Infinity, Infinity)).toBe(false)
  expect(inside("\u0000", -0.25, -0)).toBe(true)
  expect(inside("\ud800", 55295.5, 55296)).toBe(true)
  expect(inside("A", NaN, Infinity)).toBe(false)
})
