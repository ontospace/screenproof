// Regression tests for IEEE-754 Float64 QF_FP verification, Round 1 C soundness, Number.isSafeInteger, bare result, and proof-level reporting.
import { describe, expect, it } from "bun:test"
import { readFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { findExecutableOnPath } from "../src/verify/smt"
import { parseContractExpr } from "../src/verify/ts-dafny/contract-expr"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const ROOT = resolve(import.meta.dir, "..")
const HAS_Z3 = findExecutableOnPath("z3") !== undefined
const HAS_BAYLEAF = findBayleafBinary() !== undefined

const verify = async (code: string, filePath: string, timeoutMs = 15_000) => verifyTsModuleWithBayleaf(code, { filePath, resolveImports: false, timeoutMs })

describe("Float64 QF_FP held-out probes", () => {
  it("refutes all 5 buggy Float64 probes with real counterexamples", async () => {
    if (!HAS_Z3) return
    const cases: readonly [string, string][] = [
      ["precision-absorption", `//@ requires t >= 0 && t <= 1e20\n//@ ensures result > t\nexport function incrementTimestamp(t: number): number { return t + 1; }`],
      [
        "midpoint-overflow",
        `//@ requires lo >= 0 && hi >= lo && hi <= 1.7e308\n//@ ensures result >= lo && result <= hi\nexport function bisectInterval(lo: number, hi: number): number { return (lo + hi) / 2; }`,
      ],
      [
        "associativity",
        `//@ requires a >= -1e20 && a <= 1e20 && b >= -1e20 && b <= 1e20 && c >= -1e20 && c <= 1e20\n//@ ensures result === a + (b + c)\nexport function sumTelemetryLeft(a: number, b: number, c: number): number { return (a + b) + c; }`,
      ],
      [
        "cancellation",
        `//@ requires base >= 0 && base <= 1e18 && delta >= 1 && delta <= 10\n//@ ensures result === delta\nexport function recoverDelta(base: number, delta: number): number { return (base + delta) - base; }`,
      ],
      ["mul-div-three", `//@ requires x >= 1 && x <= 1000\n//@ ensures result === x\nexport function roundTripThird(x: number): number { return (x * 3) / 3; }`],
    ]
    for (const [name, code] of cases) {
      const res = await verify(code, `${name}.ts`, 20_000)
      expect(res.status).toBe("sat")
      const f = res.findings.find((x) => x.ruleId === "ts/contract-violation")
      expect(f?.severity).toBe("error")
      expect(f?.counterexample).toBeDefined()
    }
  }, 45_000)

  it("proves all 5 safe Float64 probes via Z3 QF_FP (smt-proved)", async () => {
    if (!HAS_Z3) return
    const cases: readonly [string, string][] = [
      ["add-zero", `//@ requires offset >= -1e6 && offset <= 1e6\n//@ ensures result === offset\nexport function identityOffset(offset: number): number { return offset + 0; }`],
      [
        "commutative-add",
        `//@ requires a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000\n//@ ensures result === b + a\nexport function combineScores(a: number, b: number): number { return a + b; }`,
      ],
      ["abs-nonneg", `//@ requires x >= -1e100 && x <= 1e100\n//@ ensures result >= 0\nexport function distanceFromZero(x: number): number { return Math.abs(x); }`],
      ["sqrt-times-zero", `//@ requires area >= 0 && area <= 1e12\n//@ ensures result === 0\nexport function zeroScaledRoot(area: number): number { return Math.sqrt(area) * 0; }`],
      ["pow2-scale", `//@ requires rate >= 1 && rate <= 1000\n//@ ensures result === rate\nexport function doubleThenHalve(rate: number): number { return (rate * 2) / 2; }`],
    ]
    for (const [name, code] of cases) {
      const res = await verify(code, `${name}.ts`, 20_000)
      expect(res.status).toBe("verified")
      expect(res.receipt?.engine).toBe("smt")
      expect(res.receipt?.status).toBe("verified")
    }
  }, 45_000)
})

describe("EscrowSplitContracts and Number.isSafeInteger soundness", () => {
  it("proves allocatePlatformFee and refutes splitEscrow with an odd integer counterexample", async () => {
    if (!HAS_BAYLEAF) return
    const code = readFileSync(join(ROOT, "examples/typescript/EscrowSplitContracts.ts"), "utf8")
    const full = await verify(code, "EscrowSplitContracts.ts")
    expect(full.status).toBe("sat")
    expect(full.verifiedCount).toBe(1)
    const violation = full.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(violation?.functionName).toBe("splitEscrow")
    expect(violation?.level).toBe("smt-proved")
    expect(violation?.counterexample).toMatch(/totalCents = (1|3|5)\b/)

    const allocOnly = code.slice(0, code.indexOf("export function splitEscrow"))
    const allocRes = await verify(allocOnly, "allocatePlatformFee.ts")
    expect(allocRes.status).toBe("verified")
    // The Float64 remainder and quotient bounds discharge this obligation
    // through the SMT enclosure backend. Require its actual proof evidence.
    expect(allocRes.receipt).toMatchObject({ engine: "smt", ruleId: "ts-dafny/fp-probe", status: "verified" })
    expect(allocRes.receipt?.assertionCount).toBeGreaterThan(0)
    expect(allocRes.receipt?.queryDigest).toBeTruthy()
  }, 30_000)

  it("enforces integer-ness in Number.isSafeInteger under QF_FP and rejects range-only assumptions", async () => {
    if (!HAS_Z3) return
    const prelude: string[] = []
    const parsed = await parseContractExpr("Number.isSafeInteger(a)", { usePrelude: (h) => prelude.push(h) })
    expect(parsed).toEqual({ kind: "call", name: "IsSafeInt", args: [{ kind: "var", name: "a" }] })
    expect(prelude).toContain("IsSafeInt")

    const floorOk = await verify(
      `export function f(a: number): number {\n  //@ requires Number.isSafeInteger(a) && a >= 0 && a <= 100\n  //@ ensures result === a\n  return Math.floor(a) + 0.0\n}`,
      "safe_int_floor.ts"
    )
    expect(floorOk.status).toBe("verified")

    const halfOk = await verify(
      `export function f(a: number): number {\n  //@ requires Number.isSafeInteger(a) && a >= 0 && a <= 10\n  //@ ensures result === a\n  return a + 0.5 - 0.5\n}`,
      "safe_int_half.ts"
    )
    expect(halfOk.status).toBe("verified")

    const absorb = await verify(
      `export function f(a: number): number {\n  //@ requires Number.isSafeInteger(a) && a >= 0\n  //@ ensures result > a + 1\n  return a + 2\n}`,
      "safe_int_absorb.ts"
    )
    expect(absorb.status).toBe("sat")
    expect(absorb.findings[0]?.counterexample).toContain("9007199254740991")

    const rangeOnly = await verify(
      `export function f(a: number): number {\n  //@ requires a >= -9007199254740991 && a <= 9007199254740991\n  //@ ensures result === a\n  return Math.floor(a)\n}`,
      "range_only_floor.ts"
    )
    expect(rangeOnly.status).toBe("sat")
  }, 45_000)
})

describe("Bare result scoping and NaN/Infinity edge cases", () => {
  it("does not allow bare result to shadow a parameter or quantifier variable", async () => {
    const shadowed = await verify(
      `export function f(result: number): number {\n  //@ requires result >= 0 && result <= 10\n  //@ ensures result === 5\n  return 5\n}`,
      "shadowed_param.ts"
    )
    expect(shadowed.status).toBe("sat")

    if (HAS_BAYLEAF) {
      const explicit = await verify(
        `export function f(result: number): number {\n  //@ requires Number.isSafeInteger(result) && result >= 0 && result <= 10\n  //@ ensures \\result === result + 1\n  return result + 1\n}`,
        "shadowed_backslash.ts"
      )
      expect(explicit.status).toBe("verified")
    }

    const quant = await parseContractExpr("forall result: int :: result >= 0", { usePrelude: () => {}, allowBareResult: true })
    expect(quant.kind).toBe("quant")
    if (quant.kind === "quant") {
      expect(quant.body.kind).toBe("binop")
      if (quant.body.kind === "binop") expect(quant.body.left).toEqual({ kind: "var", name: "result" })
    }
  })

  it("refutes NaN edge cases on unbounded Math.abs and Math.sqrt", async () => {
    if (!HAS_Z3) return
    const absNaN = await verify(`export function f(x: number): number {\n  //@ ensures result >= 0\n  return Math.abs(x)\n}`, "abs_nan.ts")
    expect(absNaN.status).toBe("sat")
    expect(absNaN.findings[0]?.counterexample).toContain("NaN")

    const sqrtNeg = await verify(`export function f(x: number): number {\n  //@ ensures result >= 0\n  return Math.sqrt(x)\n}`, "sqrt_neg.ts")
    expect(sqrtNeg.status).toBe("sat")
  })
})

describe("Round 1 C soundness and accurate proof levels", () => {
  it("never falsely verifies fractions, NaN trichotomy, rounding, remainder, large constants, or reference equality", async () => {
    if (!HAS_Z3) return
    const mustRefute: readonly [string, string][] = [
      ["boundedfraction", `export function f(x: number): number {\n  //@ requires x >= 0\n  //@ ensures \\result == 0 || \\result >= 1\n  return x\n}`],
      ["falsefraction", `export function f(x: number): boolean {\n  //@ ensures \\result == false\n  return x > 0 && x < 1\n}`],
      ["safeintdomain", `export function f(x: number): boolean {\n  //@ requires x >= 0 && x <= 1\n  //@ ensures \\result == true\n  return Number.isSafeInteger(x)\n}`],
      ["rounded", `export function f(x: number): number {\n  //@ ensures \\result == x\n  return Math.floor(x)\n}`],
      ["nantrichotomy", `export function f(x: number): boolean {\n  //@ ensures \\result == true\n  return x >= 0 || x < 0\n}`],
      ["nanequality", `export function f(x: number): number {\n  //@ ensures \\result == x\n  return x\n}`],
      ["largeConstant", `export function f(x: number): boolean {\n  //@ ensures \\result == true\n  return (9007199254740991 + 2) > (9007199254740991 + 1)\n}`],
      ["rounding", `export function f(x: number): number {\n  //@ ensures \\result == 0\n  return Math.floor((x + 1) - x) - 1\n}`],
      ["precondition", `export function f(x: number): boolean {\n  //@ requires x > 0 && x < 1\n  //@ ensures \\result == true\n  return false\n}`],
    ]
    for (const [name, code] of mustRefute) {
      const res = await verify(code, `${name}.ts`)
      expect(res.status).toBe("sat")
    }

    const mustNotVerify: readonly [string, string][] = [
      ["remainder", `export function f(x: number): number {\n  //@ ensures \\result == 0\n  return x % 1\n}`],
      ["arrref", `export function f(a: number[]): boolean {\n  //@ ensures \\result == true\n  return a === a.slice()\n}`],
      ["arrcontract", `export function f(a: number[]): number[] {\n  //@ ensures \\result == a\n  return a.slice()\n}`],
      ["arrbool", `export function f(a: number[], b: number[]): boolean {\n  //@ requires a.length == 0 && b.length == 0\n  //@ ensures \\result == true\n  return a === b\n}`],
      ["arrayValue", `export function f(a: number[]): boolean {\n  //@ ensures \\result == true\n  return a.length === 0 || a[0]! >= 0 || a[0]! < 0\n}`],
      ["property", `export function f(a: { x: number }): boolean {\n  //@ ensures \\result == true\n  return a.x >= 0 || a.x < 0\n}`],
    ]
    for (const [name, code] of mustNotVerify) {
      const res = await verify(code, `${name}.ts`)
      expect(res.status).not.toBe("verified")
    }
  }, 45_000)

  it("credits a sampled refutation to SMT only when the solver confirms the source violation", async () => {
    const code = `export function f(x: number): number {\n  //@ ensures \\result == x\n  return x / 49 * 49\n}`
    for (const [z3Path, level] of [
      [resolve(ROOT, "test", "unavailable-z3"), "property-checked"],
      [undefined, "smt-proved"],
    ] as const) {
      const result = await verifyTsModuleWithBayleaf(code, { filePath: "division.ts", resolveImports: false, timeoutMs: 15_000, ...(z3Path ? { z3Path } : {}) })
      expect(result.status).toBe("sat")
      const finding = result.findings.find((f) => f.ruleId === "ts/contract-violation")
      expect(finding?.level).toBe(level)
      expect(finding?.counterexample).toBe("x = 1, result = " + String((1 / 49) * 49))
      expect(result.counterexamples[0]).toMatchObject({ functionName: "f", replayed: true, confirmedObligation: true })
      expect(result.verifiedFunctions).toEqual([])
    }
  })
})
