// Guard runtime, mutation soundness, positive upgrades, and feedback probes (Parts C-F).
import { afterAll, describe, expect, it } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import * as ts from "../src/lang/ts"
import { generateGuardFiles } from "../src/bin/guard-cmd"
import { runAutoProofs } from "../src/verify/auto-proof/index"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { findExecutableOnPath } from "../src/verify/smt"
import { checkContractMutations, generateContractMutants } from "../src/verify/ts-dafny/mutation"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const HAS_SOLVER = findBayleafBinary() !== undefined || findExecutableOnPath("z3") !== undefined

describe("Part C — screenproof guard live runtime matrix (G1–G8)", () => {
  const tempDirs: string[] = []
  afterAll(() => {
    for (const dir of tempDirs) rmSync(dir, { recursive: true, force: true })
  })

  it("enforces G1–G8 attacks against dynamically imported .guarded.ts output", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-guard-diff-"))
    tempDirs.push(dir)
    const srcPath = join(dir, "attacks.ts")
    const src = [
      `//@ requires x >= 0 // trailing comment`,
      `export function nonNeg(x: number): number { return x }`,
      `//@ requires x == 0`,
      `export function exactZero(x: number): number { return x }`,
      `//@ requires a == 10 ==> b > 0`,
      `//@ requires forall(k, k >= 0)`,
      `export function implFn(a: number, b: number): number { return a + b }`,
      `//@  requires x > 0`,
      `export function dblSpace(x: number): number { return x }`,
      `//@ requires x >= 0`,
      `export function withDefault(x = 1): number { return x }`,
      `//@ requires x > 0`,
      `export default function defFn(x: number): number { return x }`,
      `//@ requires x > 0`,
      `function internal(x: number): number { return x }`,
      `export { internal }`,
    ].join("\n")
    writeFileSync(srcPath, src, "utf8")

    const gen = await generateGuardFiles({ targetPath: srcPath })
    expect(gen.files).toHaveLength(1)
    const g = gen.files[0]!
    writeFileSync(g.outputPath, g.code, "utf8")

    // G1: trailing comment stripped and parses cleanly.
    expect(g.code).not.toContain("// trailing comment")
    // G4: dropped forall precondition produces a warning.
    expect(g.warnings.some((w) => w.includes("forall"))).toBe(true)
    // G5 & G8: double-space directive and re-export registered.
    expect(g.functionNames).toContain("dblSpace")
    expect(g.functionNames).toContain("internal")

    interface GuardedAttacks {
      readonly nonNeg: (x: unknown) => number
      readonly exactZero: (x: unknown) => number
      readonly implFn: (a: unknown, b: unknown) => number
      readonly dblSpace: (x: unknown) => number
      readonly withDefault: (x?: unknown) => number
      readonly default: (x: unknown) => number
      readonly internal: (x: unknown) => number
    }
    const mod = (await import(`${g.outputPath}?v=${Date.now()}`)) as GuardedAttacks

    // G1: valid input passes, invalid throws.
    expect(mod.nonNeg(5)).toBe(5)
    expect(() => mod.nonNeg(-1)).toThrow()

    // G2: valueOf() TOCTOU object cannot bypass x >= 0.
    const toctou = {
      n: 0,
      valueOf() {
        return this.n++ === 0 ? 10 : -999
      },
    }
    expect(() => mod.nonNeg(toctou)).toThrow()

    // G3: coercion and non-finite attacks all throw on both x >= 0 and x == 0.
    const badNums: readonly unknown[] = ["", null, false, [], Number.NaN, Number.POSITIVE_INFINITY]
    for (const bad of badNums) {
      expect(() => mod.nonNeg(bad)).toThrow()
      expect(() => mod.exactZero(bad)).toThrow()
    }
    expect(mod.exactZero(0)).toBe(0)

    // G4: implication enforced at runtime.
    expect(mod.implFn(10, 1)).toBe(11)
    expect(mod.implFn(5, -3)).toBe(2)
    expect(() => mod.implFn(10, 0)).toThrow()

    // G5: double-space directive throws on 0.
    expect(mod.dblSpace(1)).toBe(1)
    expect(() => mod.dblSpace(0)).toThrow()

    // G6: default parameter works when omitted and throws when invalid.
    expect(mod.withDefault()).toBe(1)
    expect(() => mod.withDefault(-1)).toThrow()

    // G7: default export preserved and rejects invalid input.
    expect(mod.default(3)).toBe(3)
    expect(() => mod.default(0)).toThrow()

    // G8: re-exported internal wrapped and rejects invalid input.
    expect(mod.internal(4)).toBe(4)
    expect(() => mod.internal(0)).toThrow()
  })
})

describe("Part D — Mutation soundness matrix", () => {
  it("does not generate ill-typed a - b mutant for string concatenation", async () => {
    const code = `//@ ensures \\result.length >= 0\nexport function cat(a: string, b: string): string { return a + b }`
    const muts = await generateContractMutants(ts, code, "cat.ts")
    expect(muts.filter((m) => m.originalOp === "+" && m.mutatedOp === "-")).toHaveLength(0)
  })

  it("does not starve a weak second function behind a large first function (per-function maxMutants)", async () => {
    const code = [
      `//@ ensures \\result > 0`,
      `export function large(a: number, b: number, c: number, d: number): number { return a + b + c + d + a + b + c + d }`,
      `//@ ensures \\result >= 0 || \\result < 0`,
      `export function weak(x: number): number { return x > 0 ? x : -x }`,
    ].join("\n")
    const muts = await generateContractMutants(ts, code, "per-fn.ts", 2)
    expect(muts.filter((m) => m.functionName === "large").length).toBeLessThanOrEqual(2)
    expect(muts.some((m) => m.functionName === "weak")).toBe(true)
    if (!HAS_SOLVER) return
    const verifyRes = await verifyTsModuleWithBayleaf(code, { filePath: "per-fn.ts", resolveImports: false, timeoutMs: 10_000 })
    expect(verifyRes.status).not.toBe("verified")
  }, 20_000)

  it("produces zero false survived warnings for absVal and maxOf", async () => {
    if (!HAS_SOLVER) return
    const unrestricted = [
      `//@ ensures \\result >= 0`,
      `//@ ensures \\result == x || \\result == -x`,
      `export function absVal(x: number): number { if (x < 0) return -x; return x }`,
    ].join("\n")
    const negative = await verifyTsModuleWithBayleaf(unrestricted, { filePath: "abs-nan.ts", resolveImports: false })
    expect(negative.status).toBe("sat")
    expect(negative.findings[0]?.counterexample).toContain("NaN")
    // The boundary mutation swaps +0 and -0. JS callers can distinguish
    // those values, even though === and the magnitude conditions cannot.
    const absCode = "//@ requires !Number.isNaN(x)\n//@ ensures x == 0 ==> Object.is(\\result,x)\n" + unrestricted
    const absRes = await checkContractMutations(absCode, { filePath: "abs.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(absRes.originalVerified).toBe(true)
    expect(absRes.survived).toBe(0)

    const maxCode = [
      `//@ ensures a == 0 && b == 0 ==> Object.is(\\result,a)`,
      `//@ requires Number.isSafeInteger(a) && Number.isSafeInteger(b)`,
      `//@ ensures \\result >= a && \\result >= b`,
      `//@ ensures \\result == a || \\result == b`,
      `export function maxOf(a: number, b: number): number { if (a >= b) return a; return b }`,
    ].join("\n")
    const maxRes = await checkContractMutations(maxCode, { filePath: "max.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(maxRes.originalVerified).toBe(true)
    expect(maxRes.survived).toBe(0)
  }, 30_000)
})

describe("Part E — Sound positive upgrades (filter, switch fallthrough, counterexamples, property narrowing)", () => {
  it("verifies xs.filter(x => x > 0) length bound and element predicate", async () => {
    if (!HAS_SOLVER) return
    const code = [
      `//@ ensures \\result.length <= xs.length`,
      `//@ ensures forall(i: nat, i < \\result.length ==> \\result[i] > 0)`,
      `export function onlyPositive(xs: number[]): number[] { return xs.filter((x) => x > 0) }`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "filter_pos.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.status).toBe("verified")
  }, 20_000)

  it("rejects filter when predicate is unlowerable or element type is unknown", async () => {
    const code = [
      `interface Item { ok(): boolean }`,
      `//@ ensures \\result.length <= xs.length`,
      `export function badFilter(xs: Item[]): Item[] { return xs.filter((x) => x.ok()) }`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "filter_bad.ts", resolveImports: false, timeoutMs: 10_000 })
    expect(res.status).not.toBe("verified")
  }, 15_000)

  it("verifies switch fallthrough semantics soundly", async () => {
    if (!HAS_SOLVER) return
    const code = [
      `//@ ensures x == 1 ==> \\result == 2`,
      `export function swFallOk(x: number): number { let r = 0; switch (x) { case 1: r = 1; case 2: r = 2; break; default: r = 3 } return r }`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "sw_fall_ok.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.status).toBe("verified")
  }, 20_000)

  it("populates concrete readable counterexample bindings on ts/contract-violation", async () => {
    if (!HAS_SOLVER) return
    const code = [
      `export function feeBad(amount: number, bps: number): number {`,
      `  //@ requires amount >= 0 && bps >= 0 && bps <= 10000`,
      `  //@ ensures \\result <= amount`,
      `  return amount + bps`,
      `}`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "fee_bad.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.status).toBe("sat")
    const finding = res.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(finding?.counterexample).toBeDefined()
    expect(finding?.counterexample).toMatch(/amount\s*=\s*-?\d+/)
    expect(finding?.counterexample).toMatch(/bps\s*=\s*-?\d+/)
    expect(finding?.counterexample).not.toMatch(/v_\d+__|res_\d+__|poly!|\$Heap/)
  }, 20_000)

  it("verifies single-level property-access Option<T> narrowing in && and if body", async () => {
    if (!HAS_SOLVER) return
    const code = [
      `interface Input { count?: number }`,
      `//@ ensures \\result >= 0`,
      `export function incOpt(input: Input): number {`,
      `  if (input.count !== undefined && input.count >= 0) return input.count + 1`,
      `  return 0`,
      `}`,
    ].join("\n")
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "opt_narrow.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.status).toBe("verified")

    const loose = await verifyTsModuleWithBayleaf(code.replace("!== undefined", "!= null"), { filePath: "opt_loose.ts", resolveImports: false, timeoutMs: 10_000 })
    expect(loose.status).toBe("verified")
    const missing = await verifyTsModuleWithBayleaf(code.replace("return 0", "return -1"), { filePath: "opt-negative.ts", resolveImports: false })
    expect(missing.status).toBe("sat")
  }, 20_000)
})

describe("Part F — Feedback probes (auto-proof aliases, QF_FP, clean lowering diagnostics)", () => {
  it("Probe 4: BillingProration aliases catch ts/div-by-zero and ts/bounds-out-of-range", async () => {
    const code = [
      `export function prorateDailyCharge(totalCents: number, billingDays: number): number {`,
      `  const d = billingDays`,
      `  if (d >= 0) return totalCents / d`,
      `  return 0`,
      `}`,
      `export function seatTierLabel(tiers: readonly string[]): string {`,
      `  const i = tiers.length`,
      `  return tiers[i]!`,
      `}`,
    ].join("\n")
    const res = await runAutoProofs([{ path: "BillingProration.ts", code }])
    const codes = new Set(res.findings.map((f) => f.code))
    expect(codes.has("ts/div-by-zero")).toBe(true)
    expect(codes.has("ts/bounds-out-of-range")).toBe(true)
  }, 20_000)

  it("Probe 5: refutes non-invertible Float64 addition via Z3 QF_FP with real counterexample", async () => {
    if (!HAS_SOLVER) return
    const code = `//@ ensures \\result - b == a\nexport function addFp(a: number, b: number): number { return a + b }`
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "fp_add.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.status).toBe("sat")
    const finding = res.findings.find((f) => f.ruleId === "ts/contract-violation")
    expect(finding).toBeDefined()
    expect(finding?.message).toContain("IEEE-754 Float64")
    expect(finding?.counterexample).toMatch(/a\s*=\s*-?\d/)
    expect(finding?.counterexample).toMatch(/b\s*=\s*-?\d/)
  }, 20_000)

  it("Probe 6: return n / 2 and xs[0] = 1 under contracts emit clean diagnostics with zero temp .dfy paths", async () => {
    if (!HAS_SOLVER) return
    const divRes = await verifyTsModuleWithBayleaf(`//@ ensures \\result >= 0\nexport function half(n: number): number { return n / 2 }`, {
      filePath: "half.ts",
      resolveImports: false,
      timeoutMs: 15_000,
    })
    expect(divRes.status).toBe("sat")
    expect(divRes.findings.length).toBeGreaterThan(0)
    for (const f of divRes.findings) expect(f.message).not.toMatch(/\/tmp\/|\.dfy\b|var\/folders/)

    const mutRes = await verifyTsModuleWithBayleaf(
      `//@ requires xs.length > 0\n//@ ensures \\result == 1\nexport function setZero(xs: number[]): number { xs[0] = 1; return xs[0]! }`,
      {
        filePath: "set_zero.ts",
        resolveImports: false,
        timeoutMs: 15_000,
      }
    )
    expect(mutRes.status).not.toBe("verified")
    expect(mutRes.findings.length).toBeGreaterThan(0)
    for (const f of mutRes.findings) expect(f.message).not.toMatch(/\/tmp\/|\.dfy\b|var\/folders/)
  }, 25_000)
})
