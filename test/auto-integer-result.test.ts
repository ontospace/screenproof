import { expect, test } from "bun:test"
import { encodeIntegerFragment } from "../src/verify/auto-proof/float-integer-fragment"
import { decideFloat } from "../src/verify/auto-proof/float-solver"
import { all, literal, term, type Term } from "../src/verify/auto-proof/float-terms"

const raw: Term = { kind: "symbol", sort: "Float64", id: "raw", label: "raw", input: true }
const next = term("plus", raw, literal(1))
const repeated = term("same", next, term("plus", next, literal(1)))
const check = (facts: Term[], goal: Term) => decideFloat({}, "ts/non-termination", facts, goal, "universal")

test("a guard on a rounded loop cursor supports an integer proof after the update", async () => {
  const guards = [all([term("integer", next), term("ge", next, literal(0)), term("lt", next, literal(Number.MAX_SAFE_INTEGER))])]
  expect(encodeIntegerFragment(guards, repeated)?.exact).toBe(false)
  expect(await check(guards, repeated)).toMatchObject({ status: "unsat", logic: "QF_LIA" })
})
test("an abstract integer witness has to satisfy its defining expression", async () => {
  const guards = [term("safe", next), term("eq", raw, literal(0))]
  const impossible = term("eq", next, literal(2))
  expect(encodeIntegerFragment(guards, impossible)?.exact).toBe(false)
  expect((await check(guards, impossible)).status).toBe("unsat")
})
test("the unbounded rounded successor can repeat at the first binary64 tie", async () => {
  const guards = [term("eq", raw, literal(2 ** 53)), term("integer", next)]
  expect((await check(guards, repeated)).status).toBe("sat")
})
