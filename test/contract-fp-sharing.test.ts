import { expect, test } from "bun:test"
import { runNodeSmt2 } from "../src/verify/bayleaf-node"
import { FpTerms, numberLiteral } from "../src/verify/ts-dafny/fp-terms"
import { encodeFloat64Smt } from "../src/verify/ts-dafny/fp-numeric"

test("a branching term graph gives a finite model and preserves signed zero and NaN", async () => {
  const terms = new FpTerms()
  const x = terms.placeholder("num")
  const positive = numberLiteral(0)
  const negative = numberLiteral(-0)
  let observed = x
  // An unfolded tree has over a billion leaves. Each step retains the same
  // value by left/right selection, including both zeros and NaN.
  for (let n = 0; n < 34; n++) {
    const choice = terms.placeholder("bool")
    observed = terms.num(`(ite ${choice.text} ${observed.text} (ite (= ${x.text} ${encodeFloat64Smt(n)}) ${observed.text} ${observed.text}))`)
  }
  const script = (assertion: string) => terms.script([terms.bool(assertion)], true)
  const sat = script(`(and (= ${x.text} ${negative.text}) (not (= ${observed.text} ${positive.text})))`)
  expect(sat.length).toBeLessThan(50_000)
  const answer = await runNodeSmt2(sat, { timeoutMs: 3000 })
  expect(answer?.status).toBe("sat")
  expect(answer?.model).toContain(x.text)
  const bad = await runNodeSmt2(script(`(and (fp.isNaN ${x.text}) (not (fp.isNaN ${observed.text})))`), { timeoutMs: 3000 })
  expect(bad?.status).toBe("unsat")
})
