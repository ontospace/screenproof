import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const check = async (code: string) =>
  verifyTsModuleWithBayleaf(code, {
    filePath: "counter.ts",
    resolveImports: false,
    backend: "native",
    timeoutMs: 15_000,
  })

const counter = String.raw`
interface State { done:number; goal:number|null }
//@ ensures (\result === null) === (s.goal === null || !Number.isSafeInteger(s.goal) || s.goal < 0 || !Number.isSafeInteger(s.done) || s.done < 0)
//@ ensures \result !== null ==> \result >= 0 && s.done + \result >= s.goal
export function remaining(s:State):number|null {
  if (s.goal === null || !Number.isSafeInteger(s.goal) || s.goal < 0 || !Number.isSafeInteger(s.done) || s.done < 0) return null
  return Math.max(0,s.goal - s.done)
}
`

it("discharges safe integer conversion and result arithmetic on the evaluated branch", async () => {
  const got = await check(counter)
  expect(got.status, JSON.stringify(got.findings)).toBe("verified")
  expect(got.verifiedFunctions).toEqual(["remaining"])
  expect(got.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(got.dfySource).toContain("SpBigIntOfRank")
  expect(got.dfySource).toContain("SpExactNumber")
  expect(got.dfySource).toContain("ensures (result ==")
}, 30_000)

it("retains a real counterexample when the exact proof fails", async () => {
  const got = await check(counter.replace("s.goal - s.done", "s.done - s.goal"))
  expect(got.status, JSON.stringify(got.findings)).toBe("sat")
  expect(got.counterexamples).toContainEqual(expect.objectContaining({ functionName: "remaining", replayed: true, confirmedObligation: true }))
}, 45_000)

it("does not treat an unrelated guard, a result beyond 2^53, or signed zero as mathematical integers", async () => {
  for (const [req, post, expr] of [
    ["Number.isSafeInteger(k) && x === 0.25", "Number.isInteger(\\result)", "x + k"],
    ["Number.isSafeInteger(x) && x === 9007199254740991", "\\result - 2 === x", "x + 2"],
    ["Number.isSafeInteger(x) && x === 0", "Object.is(\\result, 0)", "x * -1"],
  ]) {
    const code = `//@ requires ${req}\n//@ ensures ${post}\nexport const f = (x:number,k:number):number=>${expr}`
    const got = await check(code)
    expect(got.status, JSON.stringify([code, got.reason, got.findings])).toBe("sat")
    expect(got.counterexamples).toContainEqual(expect.objectContaining({ functionName: "f", replayed: true, confirmedObligation: true }))
  }
}, 75_000)
