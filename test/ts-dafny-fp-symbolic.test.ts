// Unconstrained symbolic Z3 QF_FP tests for IEEE-754 Float64 TypeScript number contracts.
import { describe, expect, it } from "bun:test"
import { findExecutableOnPath } from "../src/verify/smt"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const HAS_Z3 = findExecutableOnPath("z3") !== undefined

describe("Symbolic Z3 QF_FP verification (IEEE-754 Float64)", () => {
  it("refutes non-invertible Float64 addition inside plain numeric range [3, 40]", async () => {
    if (!HAS_Z3) return
    const code = [
      `export function f1(a: number, b: number): number {`,
      `  //@ requires a >= 3 && a <= 40 && b >= 3 && b <= 40`,
      `  //@ ensures \\result - b == a`,
      `  return a + b`,
      `}`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "f1_range.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(res.status).toBe("sat")
    const finding = res.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(finding?.severity).toBe("error")
    expect(finding?.counterexample).toBeDefined()
    expect(finding?.counterexample).toMatch(/a\s*=\s*-?\d/)
    expect(finding?.counterexample).toMatch(/b\s*=\s*-?\d/)
  }, 25_000)

  it("proves Float64 addition commutativity for all non-NaN inputs (unsat)", async () => {
    if (!HAS_Z3) return
    const code = [`export function f2(a: number, b: number): number {`, `  //@ requires a >= 0 && b >= 0`, `  //@ ensures \\result == b + a`, `  return a + b`, `}`].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "f2_commute.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(res.status).toBe("verified")
    expect(res.verifiedCount).toBe(1)
    expect(res.receipt?.engine).toBe("smt")
    expect(res.receipt?.status).toBe("verified")
  }, 25_000)

  it("proves Float64 addition commutativity on bounded range [1, 10]", async () => {
    if (!HAS_Z3) return
    const code = [
      `export function f2Bounded(a: number, b: number): number {`,
      `  //@ requires a >= 1 && a <= 10 && b >= 1 && b <= 10`,
      `  //@ ensures \\result == b + a`,
      `  return a + b`,
      `}`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "f2_bounded.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(res.status).toBe("verified")
    expect(res.verifiedCount).toBe(1)
    expect(res.receipt?.status).toBe("verified")
  }, 25_000)

  it("refutes Float64 addition associativity inside plain numeric range [3, 40]", async () => {
    if (!HAS_Z3) return
    const code = [
      `export function f3(a: number, b: number, c: number): number {`,
      `  //@ requires a >= 3 && a <= 40 && b >= 3 && b <= 40 && c >= 3 && c <= 40`,
      `  //@ ensures \\result == a + (b + c)`,
      `  return (a + b) + c`,
      `}`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "f3_assoc.ts", resolveImports: false, timeoutMs: 30_000 })
    expect(res.status).toBe("sat")
    const finding = res.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(finding?.severity).toBe("error")
    expect(finding?.counterexample).toBeDefined()
    expect(finding?.counterexample).toMatch(/a\s*=\s*-?\d/)
    expect(finding?.counterexample).toMatch(/b\s*=\s*-?\d/)
    expect(finding?.counterexample).toMatch(/c\s*=\s*-?\d/)
  }, 35_000)

  it("refutes Float64 add-then-subtract cancellation inside plain numeric range [1, 10]", async () => {
    if (!HAS_Z3) return
    const code = [
      `export function fCancel(a: number, b: number): number {`,
      `  //@ requires a >= 1 && a <= 10 && b >= 1 && b <= 10`,
      `  //@ ensures \\result == a`,
      `  return (a + b) - b`,
      `}`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "f_cancel.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(res.status).toBe("sat")
    const finding = res.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(finding?.severity).toBe("error")
    expect(finding?.counterexample).toMatch(/a\s*=\s*-?\d/)
    expect(finding?.counterexample).toMatch(/b\s*=\s*-?\d/)
  }, 25_000)

  it("refutes Float64 multiplication self-equality via -0 * Infinity === NaN", async () => {
    if (!HAS_Z3) return
    const code = [`export function fMulRefl(a: number, b: number): number {`, `  //@ requires a >= 0 && b >= 0`, `  //@ ensures \\result == b * a`, `  return a * b`, `}`].join(
      "\n"
    )
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "f_mul_refl.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(res.status).toBe("sat")
    const finding = res.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(finding?.severity).toBe("error")
    expect(finding?.counterexample).toContain("-0")
    expect(finding?.counterexample).toContain("Infinity")
  }, 25_000)

  it("rejects vacuous QF_FP preconditions instead of claiming verified", async () => {
    if (!HAS_Z3) return
    const code = [
      `export function fVac(a: number, b: number): number {`,
      `  //@ requires a > 10 && a < 5 && b >= 0`,
      `  //@ ensures \\result == b + a`,
      `  return a + b`,
      `}`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "f_vac.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(res.status).toBe("unknown")
    expect(res.reason).toMatch(/vacuous|unsatisfiable/i)
  }, 25_000)

  it("refutes g1 (mul/div) and g4 (div/mul) quickly via concrete Float64 pre-search", async () => {
    const g1 = [`export function g1(a: number): number {`, `  //@ requires a >= 1 && a <= 2`, `  //@ ensures \\result == a`, `  return (a * 3) / 3`, `}`].join("\n")
    const t0 = performance.now()
    const r1 = await verifyTsModuleWithBayleaf(g1, { filePath: "g1.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(performance.now() - t0).toBeLessThan(2000)
    expect(r1.status).toBe("sat")
    expect(r1.findings.find((f) => f.ruleId === "ts/contract-violation")?.counterexample).toMatch(/a\s*=\s*\d/)

    const g4 = [
      `export function g4(a: number, b: number): number {`,
      `  //@ requires a >= 1 && a <= 100 && b >= 1 && b <= 100`,
      `  //@ ensures \\result * b == a`,
      `  return a / b`,
      `}`,
    ].join("\n")
    const t1 = performance.now()
    const r4 = await verifyTsModuleWithBayleaf(g4, { filePath: "g4.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(performance.now() - t1).toBeLessThan(2000)
    expect(r4.status).toBe("sat")
    expect(r4.findings.find((f) => f.ruleId === "ts/contract-violation")?.counterexample).toMatch(/a\s*=\s*\d.*b\s*=\s*\d/)
  }, 10_000)

  it("refutes scientific-notation Float64 absorption (F3_bug_absorb: 1e300 + 1 === 1e300)", async () => {
    const code = [`export function F3(a: number): number {`, `  //@ requires a >= 0 && a <= 1e300`, `  //@ ensures \\result > a`, `  return a + 1`, `}`].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "f3_bug_absorb.ts", resolveImports: false, timeoutMs: 20_000 })
    expect(res.status).toBe("sat")
    const finding = res.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(finding?.severity).toBe("error")
    expect(finding?.counterexample).toMatch(/a\s*=\s*1e\+\d+|a\s*=\s*\d{16,}/)
  }, 25_000)

  it("routes non-safe-integer-closed arithmetic with Number.isSafeInteger and Math.sqrt through Float64 QF_FP", async () => {
    const plus2 = [`export function p2(a: number): number {`, `  //@ requires Number.isSafeInteger(a) && a >= 0`, `  //@ ensures \\result > a + 1`, `  return a + 2`, `}`].join(
      "\n"
    )
    expect((await verifyTsModuleWithBayleaf(plus2, { filePath: "safe_p2.ts", resolveImports: false })).status).toBe("sat")

    const mul2 = [
      `export function m2(a: number): number {`,
      `  //@ requires Number.isSafeInteger(a) && a >= 2`,
      `  //@ ensures \\result + 1 > \\result`,
      `  return a * 2`,
      `}`,
    ].join("\n")
    expect((await verifyTsModuleWithBayleaf(mul2, { filePath: "safe_m2.ts", resolveImports: false })).status).toBe("sat")

    const isInt = [`export function ii(a: number): number {`, `  //@ requires Number.isInteger(a) && a >= 0`, `  //@ ensures \\result > a`, `  return a + 1`, `}`].join("\n")
    expect((await verifyTsModuleWithBayleaf(isInt, { filePath: "is_int.ts", resolveImports: false })).status).not.toBe("verified")

    const sq = [`export function sq(x: number): number {`, `  //@ ensures \\result >= 0`, `  return Math.sqrt(x)`, `}`].join("\n")
    const sqRes = await verifyTsModuleWithBayleaf(sq, { filePath: "sqrt_neg.ts", resolveImports: false })
    expect(sqRes.status).toBe("sat")
    expect(sqRes.findings.find((f) => f.ruleId === "ts/contract-violation")?.counterexample).toContain("x = -1")

    const closed = [
      `export function ok(a: number): number {`,
      `  //@ requires Number.isSafeInteger(a) && a >= 0 && a <= 1000`,
      `  //@ ensures \\result > a`,
      `  return a + 1`,
      `}`,
    ].join("\n")
    expect((await verifyTsModuleWithBayleaf(closed, { filePath: "safe_ok.ts", resolveImports: false, timeoutMs: 15_000 })).status).toBe("verified")
  }, 30_000)

  it("fails closed when a contract expression has trailing unparsed tokens", async () => {
    const code = [`export function bad(a: number): number {`, `  //@ requires a >= 0 garbageToken`, `  //@ ensures \\result >= 0`, `  return a`, `}`].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "tail.ts", resolveImports: false })
    expect(res.status).toBe("unknown")
  })

  it("refutes midpoint overflow (a + b) / 2 quickly via diagonal and extreme Float64 samples", async () => {
    const mid = [
      `export function mid(a: number, b: number): number {`,
      `  //@ requires a >= 0 && b >= a`,
      `  //@ ensures \\result >= a && \\result <= b`,
      `  return (a + b) / 2`,
      `}`,
    ].join("\n")
    const t0 = performance.now()
    const res = await verifyTsModuleWithBayleaf(mid, { filePath: "mid.ts", resolveImports: false })
    expect(performance.now() - t0).toBeLessThan(2000)
    expect(res.status).toBe("sat")
  })
})
