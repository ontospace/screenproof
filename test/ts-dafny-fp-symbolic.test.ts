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
})
