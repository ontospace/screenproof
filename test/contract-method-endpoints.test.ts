import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { withSlotObligations } from "../src/verify/ts-dafny/slot-invariants"
import type { IrExpr } from "../src/verify/ts-dafny/types"

const filePath = "src/boundary.ts"
const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false })
const source = String.raw`function boundary(input:string,p:number):number {
  //@ requires Number.isSafeInteger(p)
  //@ requires 0<=p && p<=input.length
  //@ ensures Number.isSafeInteger(\result)
  //@ ensures p<=\result && \result<=input.length
  let k=p
  while(k<input.length && input.charCodeAt(k)!==44) {
    //@ invariant Number.isSafeInteger(k) && p<=k && k<=input.length
    //@ decreases input.length-k
    k+=1
  }
  return k
}
function present(part:string):boolean {
  return part.length>0
}
export function starts(input:string):boolean {
  //@ ensures \result == (input.length>0)
  return input.length>0 && present(input.slice(0,boundary(input,1)))
}`
it("computes an endpoint once inside the active UTF-16 slice branch", async () => {
  const result = await verify(source)
  expect(result.status, result.reason).toBe("verified")
  expect(result.receipt).toMatchObject({ status: "verified", engine: "bayleaf", ruleId: "ts-dafny/contract" })
  expect(result.verifiedFunctions?.toSorted()).toEqual(["boundary", "starts"])
  expect(result.dfySource).toMatch(
    /if spCondition_\d+ \{\s+var (spArgument_\d+) := 0;\s+var (spValue_\d+): int := boundary\(input, 1\);\s+spCondition_\d+ := present\(StrSlice\(input, \1, \2\)\);/
  )
  expect(result.dfySource.match(/boundary\(input, 1\)/g)).toHaveLength(1)
  const renamed = await verify(source.replaceAll("boundary", "stop").replaceAll("input", "subject"))
  expect(renamed.status, renamed.reason).toBe("verified")
  expect(renamed.verifiedFunctions?.toSorted()).toEqual(["starts", "stop"])
})
it("reports the precondition at its caller on an empty slice", async () => {
  const wrong = await verify(source.replace("return input.length>0", "return input.length>=0"))
  expect(wrong.status, wrong.reason).toBe("sat")
  expect(wrong.verifiedFunctions).toEqual(["boundary"])
  expect(wrong.findings[0]).toMatchObject({
    ruleId: "ts/contract-violation",
    functionName: "starts",
    filePath,
    line: 17,
    level: "smt-proved",
    message: expect.stringContaining("precondition of boundary"),
  })
  expect(wrong.counterexamples[0]).toMatchObject({ functionName: "starts", replayed: true, confirmedObligation: true, bindings: 'input = ""' })
  expect(wrong.receipt).toBeUndefined()
  const input = ""
  expect(input.length >= 0 && !(1 <= input.length)).toBe(true)
})

const transport = String.raw`type Item={label:"a"|"b", position:number}
export function transfer(rows:Item[], alternates:Item[]):Item[]{
 //@ requires rows.length===alternates.length
 //@ ensures \result.length===rows.length
 //@ ensures forall(i:int, 0<=i && i<rows.length && rows[i]!==undefined ==> Object.is(\result[i].position,rows[i].position))
 return rows
}`
it("retains the sparse result check while removing only redundant guarded checks inside the same refinement", async () => {
  const good = await verify(transport)
  expect(good.status, good.reason).toBe("verified")
  expect(good.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(good.verifiedFunctions).toEqual(["transfer"])
  expect(good.dfySource.match(/ensures \(forall spTypeItem_\d+:/g)).toHaveLength(1)
  expect(good.dfySource).toMatch(/result\[spTypeItem_\d+\]\.Some\? ==> .*?"a".*?"b"/)
  expect(good.dfySource).toContain("OptionIsSome(rows[i])) ==> result[i].Some?")
  const wrong = await verify(transport.replace("return rows", "return alternates"))
  expect(wrong.status, wrong.reason).toBe("sat")
  expect(wrong.verifiedFunctions).toEqual([])
  expect(wrong.receipt).toBeUndefined()
  expect(wrong.findings[0]).toMatchObject({ ruleId: "ts/contract-violation", level: "property-checked", functionName: "transfer", line: 2, filePath })
  expect(wrong.counterexamples[0]).toMatchObject({ functionName: "transfer", confirmedObligation: true, replayed: true, bindings: expect.stringContaining("alternates = [") })
})
it("requires an independent presence proof for a different array or binder", () => {
  const slot = (array: string, i: string): IrExpr => ({ kind: "index", target: { kind: "var", name: array }, index: { kind: "var", name: i } })
  const presence: IrExpr = { kind: "isVariant", target: slot("a", "i"), ctorName: "Some" }
  const property = (read: IrExpr, guard: IrExpr = presence): IrExpr => ({
    kind: "quant",
    quantifier: "forall",
    vars: [{ name: "i" }, { name: "j" }],
    body: { kind: "binop", op: "==>", left: guard, right: { kind: "field", target: read, field: "value", unwrapOption: true } },
  })
  const same = property(slot("a", "i"))
  expect(withSlotObligations([same])).toEqual([same])
  for (const read of [slot("b", "i"), slot("a", "j")]) {
    const other = property(read)
    const obligations = withSlotObligations([other])
    expect(obligations).toHaveLength(2)
    expect(obligations[0]).toMatchObject({ body: { left: presence, right: { kind: "isVariant", target: read, ctorName: "Some" } } })
    expect(obligations[1]).toBe(other)
  }
  const negative: IrExpr = { kind: "unop", op: "!", expr: presence }
  expect(withSlotObligations([property(slot("a", "i"), negative)])).toHaveLength(2)
})
