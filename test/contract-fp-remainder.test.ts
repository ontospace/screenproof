import { expect, test } from "bun:test"
import { runNodeSmt2 } from "../src/verify/bayleaf-node"
import { emitRemainder, encodeFloat64Smt as fp, FP_SORT } from "../src/verify/ts-dafny/fp-numeric"

const solve = async (definitions: readonly string[], cases: readonly string[]) => {
  const script = ["(set-logic QF_FPBV)", ...definitions, "(assert (not (and", ...cases, ")))", "(check-sat)"].join("\n")
  const response = await runNodeSmt2(script, { timeoutMs: 12000 })
  expect(response?.status, response?.reason).toBe("unsat")
}
const args = [
  0,
  -0,
  Number.NaN,
  Infinity,
  -Infinity,
  Number.MIN_VALUE,
  -5e-324,
  1e-323,
  2 ** -1022,
  2 ** -1022 - Number.MIN_VALUE,
  2 ** -1022 + Number.MIN_VALUE,
  3.125,
  -5.25,
  7,
  -10,
  10,
  61,
  -1000003.625,
  Number.MAX_SAFE_INTEGER,
  -(2 ** 53),
  1e285,
  Number.MAX_VALUE,
  -Number.MAX_VALUE,
]
const divisors = [...args, 1, -2, 1000, 10, 64, 60 * 60 * 1000, 0.1, -1.75, 4294967291]

test("full binary64 truncating remainder agrees with JavaScript on signed zero, NaN, subnormals and extreme scale gaps", async () => {
  const definition = `(define-fun r ((a ${FP_SORT}) (b ${FP_SORT})) ${FP_SORT} ${emitRemainder("a", "b")})`
  const cases = args.flatMap((a) => divisors.map((b) => `(= (r ${fp(a)} ${fp(b)}) ${fp(a % b)})`))
  await solve([definition], cases)
}, 20000)

test("literal specialization agrees with JavaScript even for fractional divisors and negative remainders", async () => {
  const definitions = divisors.map((d, i) => `(define-fun r${i} ((a ${FP_SORT})) ${FP_SORT} ${emitRemainder("a", d)})`)
  await solve(
    definitions,
    divisors.flatMap((d, i) => args.map((a) => `(= (r${i} ${fp(a)}) ${fp(a % d)})`))
  )
}, 20000)

test("arbitrary finite dividends preserve the signed zero and bound when divided by a power of two", async () => {
  const spec = `(define-fun r () ${FP_SORT} ${emitRemainder("a", 16)})`
  await solve(
    [`(declare-const a ${FP_SORT})`, spec],
    [
      `(=> (or (fp.isNaN a) (fp.isInfinite a)) (fp.isNaN r))`,
      `(=> (not (or (fp.isNaN a) (fp.isInfinite a))) (and (= (fp.isNegative a) (fp.isNegative r)) (fp.lt (fp.abs r) ${fp(16)})))`,
      `(=> (fp.lt (fp.abs a) ${fp(16)}) (= r a))`,
    ]
  )
  const negative = await runNodeSmt2(
    ["(set-logic QF_FPBV)", `(declare-const a ${FP_SORT})`, spec, `(assert (and (fp.gt a ${fp(16)}) (fp.lt a ${fp(17)}) (fp.gt r ${fp(0.5)})))`, "(check-sat)"].join("\n"),
    { timeoutMs: 5000 }
  )
  expect(negative?.status).toBe("sat")
}, 22000)
