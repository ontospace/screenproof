import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { encodeFloatOrder } from "../src/verify/auto-proof/float-order"
import { all, literal, term, type Term } from "../src/verify/auto-proof/float-terms"
import { runZ3Smt2 } from "../src/verify/smt"

const rule = "ts/non-termination"
test("the unsigned shift decreases across rounded offsets, but removing the decrement can stall", async () => {
  const code = (step: string) => `export function halve(count:number){
  while(count>0) {
    count = ${step}
  }
}`
  const result = await runAutoProofs(
    [
      { path: "src/drop.ts", code: code("((2 + count) >>> 2) - 1") },
      { path: "src/hold.ts", code: code("(3 + count) >>> 2") },
    ],
    { enabledRuleIds: new Set([rule]), smtTimeoutMs: 2000 }
  )
  expect(result.proved).toEqual([expect.objectContaining({ level: "smt-proved", ruleId: rule, subject: "src/drop.ts:2", detail: expect.stringContaining("QF_LIA") })])
  expect(result.findings).toEqual([
    expect.objectContaining({ level: "smt-proved", code: rule, location: "src/hold.ts:2", severity: "error", counterexample: expect.stringContaining("count = 1") }),
  ])
  const n = Number(result.findings[0]!.counterexample!.split("count = ")[1]!.split(",")[0])
  expect(n).toBeGreaterThan(0)
  expect((3 + n) >>> 2).toBe(n)
  expect(((2 + n) >>> 2) - 1).toBeLessThan(n)
}, 15000)

test("rank constraints admit native shifts at wraps, fractional boundaries and exceptional numbers", async () => {
  const facts: Term[] = []
  const goals: Term[] = []
  for (const [i, n] of [
    NaN,
    Infinity,
    -Infinity,
    -0,
    0,
    Number.MIN_VALUE,
    -Number.MIN_VALUE,
    0.9999999999999999,
    -1.5,
    1,
    2 ** 31 - 1.5,
    2 ** 31,
    2 ** 32 - 1.25,
    2 ** 32,
    2 ** 52,
    2 ** 53,
    Number.MAX_VALUE,
  ].entries()) {
    const x: Term = { kind: "symbol", sort: "Float64", input: true, id: String(i), label: "item " + i }
    facts.push(term("same", x, literal(n)))
    for (const k of [0, 1, 16, 31]) {
      const shifted = term("signedShift", term("plus", x, literal(1)), literal(2 ** k))
      const unsigned = term("unsignedShift", term("minus", x, literal(1)), literal(2 ** k))
      goals.push(term("same", shifted, literal((n + 1) >> k)), term("same", unsigned, literal((n - 1) >>> k)))
    }
  }
  const smt = encodeFloatOrder(facts, all(goals))!
  expect(smt).toContain("(set-logic QF_LIA)")
  expect(smt).toContain("(div ")
  const result = await runZ3Smt2(smt, { logic: "QF_LIA", ruleId: rule, skipVacuityCheck: true, timeoutMs: 2000 })
  expect(result.status).toBe("sat")
}, 15000)
