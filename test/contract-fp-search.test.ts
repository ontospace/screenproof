import { expect, it } from "bun:test"
import { runZ3Smt2 } from "../src/verify/smt"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { encodeFloat64Smt as fp } from "../src/verify/ts-dafny/fp-numeric"
import { orderEnclosure } from "../src/verify/ts-dafny/fp-order-enclosure"

const check = (source: string) => verifyTsModuleWithBayleaf(source, { filePath: "src/sizing.ts", backend: "native", resolveImports: false })
const search = String.raw`export const firstPrice = (units: number, start: number, rate: number): number => {
  //@ throws-iff !Number.isFinite(units) || !Number.isSafeInteger(start) || start <= 0 || !Number.isFinite(rate) || rate <= 0 || Math.floor(Number.MAX_SAFE_INTEGER / rate) < units
  //@ ensures Number.isSafeInteger(\result)
  //@ ensures units <= 0 ==> \result === 0
  //@ ensures units > 0 ==> \result >= start
  //@ ensures units > 0 ==> Math.floor(\result / rate) >= units
  //@ ensures \result > start ==> Math.floor((\result - 1) / rate) < units
  if (!Number.isFinite(units) || !Number.isSafeInteger(start) || start <= 0 || !Number.isFinite(rate) || rate <= 0) throw new RangeError("Invalid range")
  if (units <= 0) return 0
  let low = start
  let high = Number.MAX_SAFE_INTEGER
  if (Math.floor(high / rate) < units) throw new RangeError("No safe price")
  while (low < high) {
    //@ invariant Number.isSafeInteger(low) && Number.isSafeInteger(high)
    //@ invariant start <= low && low <= high
    //@ invariant low === start || Math.floor((low - 1) / rate) < units
    //@ invariant Math.floor(high / rate) >= units
    //@ decreases high - low
    const mid = low + Math.floor((high - low) / 2)
    if (Math.floor(mid / rate) < units) low = mid + 1
    else high = mid
  }
  return low
}
`
const credit = String.raw`export function credit(value: number, rate: number): number {
  //@ throws-iff !Number.isFinite(value) || !Number.isFinite(rate) || rate <= 0 || !Number.isFinite(value / rate)
  //@ ensures Number.isFinite(\result)
  //@ ensures \result <= value / rate
  //@ ensures value >= 0 ==> \result >= 0
  if (!Number.isFinite(value) || !Number.isFinite(rate) || rate <= 0 || !Number.isFinite(value / rate)) throw new RangeError("Invalid scale")
  return Math.floor(value / rate)
}`

it("proves interval search initiation, preservation, minimality and progress over every safe index", async () => {
  const r = await check(search)
  expect(r.status, r.reason).toBe("verified")
  expect(r.verifiedFunctions).toEqual(["firstPrice"])
})

it("certifies an exact rejection predicate including division overflow", async () => {
  const r = await check(credit)
  expect(r.status, r.reason).toBe("verified")
  expect(r.verifiedFunctions).toEqual(["credit"])
})

it("finds a real normal return when a non-finite quotient should have been rejected", async () => {
  const r = await check(credit.replace("|| !Number.isFinite(value / rate)) throw", ") throw"))
  expect(r.status, r.reason).toBe("sat")
  expect(r.findings[0]?.counterexample).toBeTruthy()
})

it("replays a search that skips the least covering unit", async () => {
  const bad = search.replace("low = mid + 1", "low = mid + 2")
  const r = await check(bad)
  expect(r.status, r.reason).toBe("sat")
  expect(r.findings[0]?.counterexample).toBeTruthy()
})

it("preserves ordered and structural IEEE comparisons over zeros, subnormals, infinities and NaN", async () => {
  const values = [NaN, -Infinity, -Number.MAX_VALUE, -1, -Number.MIN_VALUE, -0, 0, Number.MIN_VALUE, 1, Number.MAX_VALUE, Infinity]
  const assertions: string[] = []
  for (const a of values)
    for (const b of values) {
      for (const [op, expected] of [
        ["fp.lt", a < b],
        ["fp.gt", a > b],
        ["fp.geq", a >= b],
        ["fp.leq", a <= b],
        ["fp.eq", a === b],
        ["=", Object.is(a, b)],
      ] as const) {
        const term = "(" + op + " " + fp(a) + " " + fp(b) + ")"
        assertions.push(expected ? "(not " + term + ")" : term)
      }
    }
  const script = orderEnclosure("(set-logic QF_FP)\n(assert (or " + assertions.join(" ") + "))\n(check-sat)")
  expect(script).toBeDefined()
  const result = await runZ3Smt2(script!, { logic: "QF_UFLIA", skipVacuityCheck: true })
  expect(result.status, result.reason).toBe("unsat")
  expect(orderEnclosure("(set-logic QF_FP)(assert (fp.isPositive (_ +zero 11 53)))(check-sat)")).toBeUndefined()
})

it("forwards exceptional as well as normal returns through a tail call", async () => {
  const header = credit.slice(0, credit.indexOf("  if (")).replace("function credit", "function delegated")
  const delegated = header + "  return credit(value, rate)\n}"
  const outer = header.replace("function delegated", "function wrapped") + "  return delegated(value, rate)\n}"
  const r = await check([credit, delegated, outer].join("\n"))
  expect(r.status, r.reason).toBe("verified")
  expect(r.verifiedFunctions).toEqual(["credit", "delegated", "wrapped"])
  const wrong = await check([credit, delegated, outer.replace("delegated(value, rate)", "delegated(value, 0)")].join("\n"))
  expect(wrong.status, wrong.reason).toBe("sat")
  expect(wrong.findings.some((f) => f.functionName === "wrapped" && f.counterexample)).toBe(true)
})
