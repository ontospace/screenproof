import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/span.ts"
const check = (code: string) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false })
const source = String.raw`export function skip(text:string, first:number, end:number):number {
  //@ requires Number.isSafeInteger(first) && Number.isSafeInteger(end)
  //@ requires 0 <= first && first + 2 <= end && end <= text.length
  //@ ensures first < \result && \result <= end
  let pos=first+1
  while(pos<end-1) {
    //@ invariant Number.isSafeInteger(pos) && first+1 <= pos && pos <= end
    //@ decreases end-pos
    const c=text.charCodeAt(pos)
    if(c===34 || c===92 || c===47 || c===98 || c===102 || c===110 || c===114 || c===116) pos+=2
    else if(c===117 && pos+5<end-1) pos+=6
    else pos+=1
  }
  return pos
}`

it("finds an inhabited UTF-16 range with two independent cursors and proves the loop", async () => {
  const ok = await check(source)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions).toEqual(["skip"])
  expect(ok.receipt).toMatchObject({ engine: "bayleaf", ruleId: "ts-dafny/contract", status: "verified" })
  expect(ok.members).toContainEqual(expect.objectContaining({ name: "SP_Span_Order.skip", kind: "correctness", outcome: "Correct" }))
  expect(ok.dfySource).toContain("SpUtf16CharCodeAt(text, pos)")
  expect(ok.dfySource).toContain("pos := SpIntegralNumber((pos + 6))")
  expect(ok.dfySource).toContain("decreases SpIntegralNumber((end - pos))")
})

it("confirms the failed postcondition using two UTF-16 code units", async () => {
  const bad = await check(source.replace("return pos", "return first"))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.verifiedFunctions).toEqual([])
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ filePath, line: 1, functionName: "skip", level: "smt-proved", ruleId: "ts/contract-violation" })
  expect(bad.counterexamples[0]).toMatchObject({
    functionName: "skip",
    line: 1,
    replayed: true,
    confirmedObligation: true,
    bindings: 'text = "😀", first = 0, end = 2, result = 0',
  })
  const text = "😀",
    first = 0,
    end = text.length
  expect(first + 2 <= end).toBe(true)
  expect(first + 1 < end - 1).toBe(false)
  const result = first
  expect(first < result && result <= end).toBe(false)
})

it("rejects a contradictory range even when the last cursor equals text.length", async () => {
  const bad = await check(source.replace("end <= text.length", "end <= text.length && text.length < first + 2"))
  expect(bad.status).toBe("unknown")
  expect(bad.verifiedFunctions).toEqual([])
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ filePath, line: 1, functionName: "skip", ruleId: "ts/contract-error", message: expect.stringContaining("semantically contradictory") })
})
