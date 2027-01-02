import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/number-label.ts"
const check = (code: string) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false })
const digits = String.raw`export function digits(x:number):string {
  //@ requires 0 <= x
  //@ ensures \result.length>=1
  //@ ensures x < 10 ==> \result.length===1
  //@ ensures x === Infinity ==> \result === "Infinity"
  return String(Math.floor(x))
}`

it("proves the length bound after flooring and shares spellings through calls and interpolation", async () => {
  const ok = await check(
    digits +
      String.raw`
export function spell(x:number):string {
  //@ ensures \result.length>=1
  //@ ensures Number.isNaN(x) ==> \result === "NaN"
  //@ ensures x === -Infinity ==> \result === "-Infinity"
  //@ ensures x === 0 ==> \result === "0"
  //@ ensures !Number.isInteger(x) ==> \result.length>=2
  return String(x)
}
export function key(spNumberSpellings:number):string {
  //@ ensures \result === "id=" + spell(spNumberSpellings)
` +
      "  return `id=${spNumberSpellings}`\n}"
  )
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions?.toSorted()).toEqual(["digits", "key", "spell"])
  expect(ok.receipt).toMatchObject({ engine: "bayleaf", ruleId: "ts-dafny/contract", status: "verified" })
  expect(ok.dfySource).toContain("SpNumberText(SpOrderFloor(x, false), spNumberSpellings_)")
  expect(ok.dfySource).toContain("spell(spNumberSpellings, spNumberSpellings_)")
  expect(ok.dfySource).toContain("SpNumberText(spNumberSpellings, spNumberSpellings_)")
  expect(ok.dfySource).toContain("SpSafeIntegerText(n / 18446744073709551616)")
})

const violation = async (code: string, name: string, bindings: string) => {
  const bad = await check(code)
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.receipt).toBeUndefined()
  expect(bad.verifiedFunctions).toEqual([])
  expect(bad.findings[0]).toMatchObject({ filePath, line: 1, functionName: name, ruleId: "ts/contract-violation", level: "smt-proved", counterexample: bindings })
  expect(bad.counterexamples[0]).toMatchObject({ functionName: name, line: 1, confirmedObligation: true, replayed: true, bindings })
}

it("rejects a one-digit guarantee after removing Math.floor", async () => {
  await violation(digits.replace("Math.floor(x)", "x"), "digits", 'x = 0.5, result = "0.5"')
  expect(String(Math.floor(0.5))).toBe("0")
  expect(String(0.5)).toHaveLength(3)
})

it("keeps Infinity distinct from NaN", async () => {
  await violation(digits.replace('"Infinity"', '"NaN"'), "digits", 'x = Infinity, result = "Infinity"')
  expect(String(Math.floor(Infinity))).toBe("Infinity")
})

const zero = String.raw`export function format(x:number):string {
  //@ requires Object.is(x,-0)
  //@ ensures \result === "0"
  return String(Math.floor(x))
}`
it("observes negative zero before the conversion", async () => {
  const ok = await check(zero)
  expect(ok.status, ok.reason).toBe("verified")
  expect(ok.verifiedFunctions).toEqual(["format"])
  expect(ok.receipt?.engine).toBe("bayleaf")
  expect(ok.dfySource).toContain("SpZeroRank(SpOrderFloor(x, true))")
})
it("spells negative zero without a minus sign", async () => {
  await violation(zero.replace('"0"', '"-0"'), "format", 'x = -0, result = "0"')
  expect(Object.is(Math.floor(-0), -0)).toBe(true)
  expect(String(Math.floor(-0))).toBe("0")
})

const groups = String.raw`export function groups(x:number):string {
  //@ requires Number.isSafeInteger(x)
  //@ ensures x === -1 ==> \result === "-1"
  //@ ensures x === 237 ==> \result === "23"
  return String(Math.floor(x/10))
}`
it("proves exact safe-integer quotient digits, including negative inputs", async () => {
  const ok = await check(groups)
  expect(ok.status, ok.reason).toBe("verified")
  expect(ok.verifiedFunctions).toEqual(["groups"])
  expect(ok.receipt?.status).toBe("verified")
  expect(ok.dfySource).toContain("SpFloorQuotient(x, 10)")
  expect(ok.dfySource).toContain("requires IsSafeInt(a) && IsSafeInt(b) && 0 < b")
})
it("rejects truncation toward zero as an interpretation of floor division", async () => {
  await violation(groups.replace('"-1"', '"0"'), "groups", 'x = -1, result = "-1"')
  expect(String(Math.floor(-1 / 10))).toBe("-1")
})
