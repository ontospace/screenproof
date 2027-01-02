// Regression tests for core verifier gaps: vacuity tautologies, loop unrolling, sqrt lowering, and solver-noise sanitizing.
import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { sanitizeSolverCounterexample } from "../src/verify/counterexample-human"
import { collectCfgEvents, lowerBodyToCfg, type CfgClassifier, type CfgStmt } from "../src/verify/symbolic-cfg"
import { lowerMathCall } from "../src/verify/ts-dafny/lower-methods"
import type { ExprLowerCtx } from "../src/verify/ts-dafny/lower-expr"
import { checkDafnyVacuity } from "../src/verify/vacuity-dafny"

const writeClassifier: CfgClassifier = {
  classifyNode: (t, sf, n) => (t.isCallExpression(n) && n.expression.getText(sf) === "db.write" ? [{ kind: "event", event: "db-write", line: 1, label: "db.write" }] : []),
}

const maxWritesOnPath = (stmts: readonly CfgStmt[]): number => {
  let total = 0
  for (const s of stmts) {
    if (s.kind === "event") total += 1
    else if (s.kind === "if") total += Math.max(maxWritesOnPath(s.thenBody), maxWritesOnPath(s.elseBody))
  }
  return total
}

const lowerLoop = async (code: string): Promise<ReturnType<typeof lowerBodyToCfg>> => {
  const sf = await parseSource("loop.ts", `function f(xs: number[]) { ${code} }`)
  const fn = sf.statements[0] as ts.FunctionDeclaration
  return lowerBodyToCfg(ts, sf, fn.body!, writeClassifier)
}

describe("core verifier gaps", () => {
  test("vacuity check flags x - x == 0 and assert 1 == 1 as tautologies", () => {
    expect(checkDafnyVacuity("method M(x: int) returns (r: int)\n  ensures x - x == 0\n{ r := 0; }").vacuous).toBe(true)
    expect(checkDafnyVacuity("method M() {\n  assert 1 == 1;\n}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method M(x: int) returns (r: int)\n  ensures r == x - 1\n{ r := x - 1; }").vacuous).toBe(false)
  })

  test("symbolic CFG unrolls loops with events to two iterations", async () => {
    for (const loop of ["for (const x of xs) { db.write(x) }", "while (xs.length > 0) { db.write(xs.pop()) }", "do { db.write(1) } while (xs.length > 0)"]) {
      const lowered = await lowerLoop(loop)
      expect(collectCfgEvents(lowered.stmts).length).toBeGreaterThanOrEqual(2)
      expect(maxWritesOnPath(lowered.stmts)).toBeGreaterThanOrEqual(2)
    }
    expect((await lowerLoop("for (const x of xs) { console.log(x) }")).branches).toHaveLength(0)
  })

  test("Math.sqrt lowers to a MathSqrt call", () => {
    const ctx = { usePrelude: () => undefined } as unknown as ExprLowerCtx
    expect(lowerMathCall("sqrt", [{ kind: "var", name: "x" }], ctx)).toEqual({ kind: "call", name: "MathSqrt", args: [{ kind: "var", name: "x" }] })
  })

  test("solver counterexample sanitizer drops step_N_g_M tokens", () => {
    const out = sanitizeSolverCounterexample("Counterexample:\nstep_3_g_1 = true\nstep_10_a_2 = 4\nuserId = 7")
    expect(out ?? "").not.toMatch(/step_\d+_[ga]_\d+/)
  })
})
