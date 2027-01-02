import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const check = (src: string) => verifyTsModuleWithBayleaf(src, { filePath: "src/measure.ts", backend: "native", resolveImports: false })
const exact = String.raw`export function measure(value:number):number{
 //@ throws-iff !Number.isFinite(value)
 //@ ensures \result === value
 //@ ensures Number.isFinite(\result)
 if (!Number.isFinite(value)) throw new RangeError("Invalid")
 return value
}
`
const text = String.raw`export function limited(value:string):string{
 //@ throws-iff value.length > 3
 //@ ensures \result === value
 if (value.length > 3) throw new TypeError("Long")
 return value
}
`

it("checks both directions of an exact exception contract and all normal postconditions", async () => {
  const r = await check(exact)
  expect(r.status, r.reason).toBe("verified")
  expect(r.receipt).toMatchObject({ ruleId: "ts-dafny/fp-probe", status: "verified" })
  expect(r.verifiedFunctions).toEqual(["measure"])
  expect(r.exceptionalCompletions).toEqual([
    { functionName: "measure", line: 1, mayThrow: "!Number.isFinite(value)", throwsIff: "!Number.isFinite(value)", ensures: "(\\result === value) && (Number.isFinite(\\result))" },
  ])
})
it("checks the exceptional tag in the emitted program", async () => {
  const r = await check(text)
  expect(r.status, r.reason).toBe("verified")
  expect(r.dfySource).toContain("result.Some? ==")
  expect(r.dfySource).toContain("result := None")
  expect(r.exceptionalCompletions?.[0]?.throwsIff).toBe("value.length > 3")
})
it("keeps null distinct from an exceptional completion", async () => {
  const r = await check(String.raw`export function normalize(value:number|null):number|null{
 //@ throws-iff value !== null && !Number.isFinite(value)
 //@ ensures value === null <==> \result === null
 //@ ensures value !== null ==> \result === value
 if (value === null) return null
 if (!Number.isFinite(value)) throw new Error("Invalid")
 return value
}`)
  expect(r.status, r.reason).toBe("verified")
  expect(r.verifiedFunctions).toEqual(["normalize"])
})
it("proves floor bounds even when division overflows to infinity", async () => {
  const r = await check(String.raw`export function units(value:number,rate:number):number{
 //@ throws-iff !Number.isFinite(value) || !Number.isFinite(rate) || rate <= 0
 //@ ensures \result <= value / rate
 //@ ensures value >= 0 ==> \result >= 0
 if(!Number.isFinite(value)||!Number.isFinite(rate)||rate<=0) throw new RangeError("Nonpositive")
 return Math.floor(value/rate)
}`)
  expect(r.status, r.reason).toBe("verified")
  expect(r.verifiedFunctions).toEqual(["units"])
})
for (const [label, program, detail] of [
  ["return on the exceptional domain", exact.replace('throw new RangeError("Invalid")', "return 1"), "returned normally"],
  ["throw on the normal domain", exact.replace("if (", "if (value === 0 || "), "uncaught throw"],
  ["false second postcondition", exact.replace("Number.isFinite(\\result)", "\\result !== 0"), "result !== 0"],
  ["early text rejection", text.replace("if (value.length >", "if (value.length >="), "throw"],
  ["missing text rejection", text.replace('throw new TypeError("Long")', "return value"), "returned normally"],
  ["unconditional throw", exact.replace("if (!Number.isFinite(value)) ", "").replace(" return value", ""), "throw"],
] as const) {
  it("replays " + label, async () => {
    const r = await check(program)
    expect(r.status, r.reason).toBe("sat")
    expect(r.findings[0]?.message).toContain(detail)
    expect(r.findings[0]?.counterexample).toBeTruthy()
    expect(r.verifiedFunctions).toEqual([])
  })
}
for (const [label, program] of [
  ["empty normal domain", exact.replace("throws-iff !Number.isFinite(value)", "throws-iff true")],
  ["conflicting permissions", exact.replace("//@ throws-iff", "//@ may-throw false\n //@ throws-iff")],
  ["two exact clauses", exact.replace("//@ throws-iff", "//@ throws-iff false\n //@ throws-iff")],
  ["numeric predicate", exact.replace("throws-iff !Number.isFinite(value)", "throws-iff value")],
  ["predicate over the result", exact.replace("throws-iff !Number.isFinite(value)", "throws-iff !Number.isFinite(\\result)")],
  ["no postcondition", exact.replace(/ *\/\/@ ensures.*\n/g, "")],
  ["calls in the operand", "declare function message():string\n" + exact.replace('"Invalid"', "message()")],
  ["shadowed constructor", "class RangeError {constructor(msg:string){console.log(msg)}}\n" + exact],
  ["replaced constructor", "globalThis.RangeError = class extends Error { constructor(msg:string){super(msg);console.log(msg)} }\n" + exact],
  ["reassigned constructor", "RangeError = class extends Error { constructor(msg:string){super(msg);console.log(msg)} }\n" + exact],
  ["cleanup", exact.replace("if (", "try{ if (").replace("return value", "return value } finally { throw new Error() }")],
  ["throw from helper", "function fail():number{throw new Error()}\n" + exact.replace(" return value", " if (value===0) return fail()\n return value")],
] as const) {
  it("never proves a contract with " + label, async () => {
    const r = await check(program)
    expect(r.status, r.reason).not.toBe("verified")
    expect(r.verifiedFunctions ?? []).not.toContain("measure")
    expect(r.exceptionalCompletions).toBeUndefined()
  })
}

it("binds a closed scalar in an exception predicate, including a distinct shadowed parameter", async () => {
  const source = String.raw`const max = 2 * 50
export function limited(value: number): number {
 //@ throws-iff Number.isNaN(value) || value > max
 //@ ensures \result === value
 if (Number.isNaN(value) || value > max) throw new RangeError("large")
 return value
}
export function shadow(max: number): number {
 //@ throws-iff Number.isNaN(max) || max > 0
 //@ ensures \result === max
 if (Number.isNaN(max) || max > 0) throw new RangeError("positive")
 return max
}`
  const valid = await check(source)
  expect(valid.status, valid.reason).toBe("verified")
  expect(valid.verifiedFunctions).toEqual(["limited", "shadow"])
  const fault = await check(source.replace("|| value > max) throw", "|| value >= max) throw"))
  expect(fault.status, fault.reason).toBe("sat")
  expect(fault.findings[0]?.counterexample).toBeTruthy()
  const missingGuard = await check(source.replaceAll("Number.isNaN(value) || ", ""))
  expect(missingGuard.status, missingGuard.reason).toBe("sat")
  expect(missingGuard.findings[0]?.message).toContain("result === value")
})

it("keeps mutable module values out of exception domains", async () => {
  const changed = "let max = 100\n" + exact.replaceAll("!Number.isFinite(value)", "value > max").replace(" //@ ensures Number.isFinite(\\result)\n", "")
  const r = await check(changed)
  expect(r.status).toBe("unknown")
  expect(r.verifiedFunctions).toEqual([])
})
