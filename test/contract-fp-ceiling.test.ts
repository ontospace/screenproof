import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { CeilingCoverage } from "../src/verify/ts-dafny/fp-ceiling"
import { encodeFloat64Smt as fp } from "../src/verify/ts-dafny/fp-numeric"

const check = (src: string) => verifyTsModuleWithBayleaf(src, { filePath: "src/charges.ts", backend: "native", resolveImports: false })

const service = String.raw`export function charge(ms: number): number {
 //@ throws-iff !Number.isFinite(ms) || ms > 17280000000000000
 //@ ensures \result >= 20
 //@ ensures \result * 60 * 60 * 1000 >= 10 * ms
 //@ ensures ms <= 7200000 ==> \result === 20
 //@ ensures \result <= charge(ms + 1)
 if (!Number.isFinite(ms) || ms > 17280000000000000) throw new RangeError("Invalid")
 return Math.max(20, 10 * Math.ceil(Math.max(0, ms) / 3600000))
}`

it("proves a billing unit covers every fraction and inlines the next normal call", async () => {
  const good = await check(service)
  expect(good.status, good.reason).toBe("verified")
  expect(good.receipt).toMatchObject({ engine: "smt", ruleId: "ts-dafny/fp-probe" })
  expect(good.exceptionalCompletions?.[0]?.throwsIff).toContain("ms > 17280000000000000")
  const bad = await check(service.replace("10 * Math.ceil", "9 * Math.ceil"))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]?.counterexample).toContain("ms = ")
})
it("checks the called function can return even when the outer call does", async () => {
  const bad = await check(String.raw`export function next(n:number):number{
 //@ throws-iff n < 0
 //@ ensures next(n - 1) === 1
 if(n<0) throw new Error()
 return 1
}`)
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]?.message).toContain("contract expression threw")
})
it("a subnormal may get rounded to zero before taking the ceiling", async () => {
  const bad = await check(String.raw`export function pages(x:number): number {
 //@ requires x >= 0 && x <= 5000
 //@ ensures \result * 4 >= x
 return Math.ceil(x / 4)
}`)
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]?.counterexample).toContain("5e-324")
})
it("does not extrapolate an exact product through a precision loss", async () => {
  const x = 5164719405757200000
  expect(10 * Math.ceil(x / 3600000) * 60 * 60 * 1000).toBeLessThan(10 * x)
  const bad = await check(String.raw`export function charge(ms:number):number {
 //@ requires ms === 5164719405757200000
 //@ ensures \result * 60 * 60 * 1000 >= 10 * ms
 return Math.max(20, 10 * Math.ceil(ms / 3600000))
}`)
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]?.counterexample).toContain(String(x))
})
it("derives the exact range from the odd product, operand order and live terms", () => {
  const build = (unit: number, scale: number, expected: number, reverse = false) => {
    const calc = new CeilingCoverage()
    calc.track("/", "div", reverse ? "d" : "x", reverse ? unit : undefined, reverse ? "x" : "d", reverse ? undefined : unit)
    calc.track("MathCeil", "c", "div", undefined)
    calc.track("*", "charge", "s", scale, "c")
    calc.track("*", "total", "charge", undefined, "d", unit)
    calc.track("*", "desired", "x", undefined, "s", expected)
    calc.compare("desired", "total")
    return calc
  }
  const live = new Set(["x", "total", "desired"])
  const ok = build(12, 25, 25)
  const limit = Number(((1n << 53n) / 75n) * 12n)
  expect(ok.relations(live)).toEqual(["(assert (=> (and (fp.leq " + fp(12) + " x) (fp.leq x " + fp(limit) + ")) (fp.leq desired total)))"])
  expect(ok.relations(new Set(["x", "total"]))).toEqual([])
  for (const unsupported of [
    build(12, 25, 25, true),
    build(12, 25, 26),
    build(-12, 25, 25),
    build(1.5, 25, 25),
    build(12, 0, 0),
    build(12, Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER),
  ])
    expect(unsupported.relations(live)).toEqual([])
})
