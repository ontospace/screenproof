import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { generateGuardFiles } from "../src/bin/guard-cmd"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { emitTsModuleDafny } from "../src/verify/ts-dafny/emit"
import { lowerTsModule } from "../src/verify/ts-dafny/lower-stmt"
import { dafnySafeName } from "../src/verify/ts-dafny/lower-stmt-helpers"
import { checkContractMutations, generateContractMutants } from "../src/verify/ts-dafny/mutation"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const ROOT = resolve(import.meta.dir, "..")
const SRC_CLI = join(ROOT, "src/bin/screenproof.ts")
const HAS_BAYLEAF = findBayleafBinary() !== undefined

const lowerAndEmit = async (code: string, filePath = "test.ts") => {
  const sf = await parseSource(filePath, code)
  const mod = await lowerTsModule(ts, sf)
  return { mod, emitted: await emitTsModuleDafny(mod) }
}

describe("R1 ts-dafny soundness — all 15 exploit families fail closed", () => {
  const exploitCases: readonly [string, string][] = [
    ["E01 neg mod", `//@ requires b != 0\n//@ ensures \\result >= 0\nexport function mod(a: number, b: number): number { return a % b }`],
    ["E02 neg div", `//@ requires a == -7 && b == 2\n//@ ensures \\result == -4\nexport function d(a: number, b: number): number { return a / b }`],
    ["E03 int div", `//@ requires x == 1\n//@ ensures \\result == 0\nexport function h(x: number): number { return x / 2 }`],
    ["E04 Math.ceil div", `//@ requires a == 3 && b == 2\n//@ ensures \\result == 1\nexport function cd(a: number, b: number): number { return Math.ceil(a / b) }`],
    ["E05 Math.trunc div", `//@ requires a == -3 && b == 2\n//@ ensures \\result == -2\nexport function td(a: number, b: number): number { return Math.trunc(a / b) }`],
    ["E06 float exact eq", `//@ ensures \\result == true\nexport function f(): boolean { return 0.1 + 0.2 === 0.3 }`],
    ["E07b unbounded inc", `//@ ensures \\result > x\nexport function inc(x: number): number { return x + 1 }`],
    ["E08 NaN refl", `//@ ensures \\result == true\nexport function self(x: number): boolean { return x === x }`],
    ["E09 array alias mut", `//@ requires a.length > 0 && a[0] == 1\n//@ ensures \\result == 1\nexport function am(a: number[]): number { const b = a; b[0] = 99; return a[0]! }`],
    ["E10 array alias push", `//@ ensures \\result == old(a.length)\nexport function ap(a: number[]): number { const b = a; b.push(42); return a.length }`],
    ["E48 obj alias mut", `interface B { n: number }\n//@ requires x.n == 1\n//@ ensures \\result == 1\nexport function om(x: B): number { const y = x; y.n = 9; return x.n }`],
    ["E11 dropped pop", `//@ requires a.length == 2\n//@ ensures \\result == old(a.length)\nexport function pl(a: number[]): number { a.pop(); return a.length }`],
    [
      "E12 dropped prop assign",
      `interface C { count: number }\n//@ requires b.count == 1\n//@ ensures \\result == 1\nexport function pa(b: C): number { b.count = 99; return b.count }`,
    ],
    ["E32 reverse drop", `//@ requires a.length == 2 && a[0] == 1\n//@ ensures \\result == 1\nexport function rv(a: number[]): number { a.reverse(); return a[0]! }`],
    ["E40 shift drop", `//@ requires a.length == 3\n//@ ensures \\result == 3\nexport function sh(a: number[]): number { a.shift(); return a.length }`],
    [
      "E13 switch fallthrough",
      `//@ ensures x == 1 ==> \\result == 1\nexport function sw(x: number): number { let r = 0; switch (x) { case 1: r = 1; case 2: r = 2; break; default: r = 3 } return r }`,
    ],
    ["E14 try/finally", `//@ ensures \\result == 1\nexport function tf(): number { try { return 1 } finally { return 999 } }`],
    ["E15 try/catch", `//@ ensures \\result == 1\nexport function tc(s: string): number { try { const x = s.length; return x >= 0 ? 1 : 0 } catch { return -1 } }`],
    [
      "E42 throwing helper in try",
      `function boom() { throw new Error("boom") }\n//@ ensures \\result == 1\nexport function tb(): number { try { boom(); return 1 } catch { return -1 } }`,
    ],
    ["E16 filter identity", `//@ ensures \\result == xs.length\nexport function fl(xs: number[]): number { return xs.filter((x) => x > 0).length }`],
    ["E17 unlowerable method", `interface W { getBalance(): number }\n//@ ensures \\result == 0\nexport function gm(w: W): number { return w.getBalance() }`],
    ["E18 pow operator", `//@ ensures \\result == 0\nexport function pw(x: number): number { return x ** 2 }`],
    ["E29 indirect call", `//@ ensures \\result == 0\nexport function ic(): number { return ((x: number) => x + 1)(41) }`],
    ["E33 postfix inc expr", `//@ ensures \\result == 0\nexport function pi(x: number): number { return x++ }`],
    ["E34 assign expr", `//@ ensures \\result == 0\nexport function ae(x: number): number { return (x = 99) }`],
    ["E35 bitwise or", `//@ ensures \\result == 0\nexport function bo(a: number, b: number): number { return a | b }`],
    ["E37 untyped obj lit", `//@ ensures \\result == 0\nexport function ol(): number { return { a: 1 } as unknown as number }`],
    ["E19 unary tilde", `//@ ensures \\result == x\nexport function ut(x: number): number { return ~x }`],
    ["E20 prefix inc", `//@ ensures \\result == x\nexport function pre(x: number): number { return ++x }`],
    ["E31 unary plus", `//@ ensures \\result == x\nexport function up(x: string): string { return (+x) as unknown as string }`],
    [
      "E21b null === undefined",
      `//@ requires a == null && b == undefined\n//@ ensures \\result == true\nexport function nu(a: number | null | undefined, b: number | null | undefined): boolean { return a === b }`,
    ],
    ["E22 contradictory x>0 && x<0", `//@ requires x > 0\n//@ requires x < 0\n//@ ensures \\result == 999999\nexport function c1(x: number): number { return x }`],
    ["E44 1 == 2", `//@ requires 1 == 2\n//@ ensures \\result == 42\nexport function c2(x: number): number { return x }`],
    ["E45 false && x > 0", `//@ requires false && x > 0\n//@ ensures \\result == 42\nexport function c3(x: number): number { return x }`],
    ["E46 a == b && a != b", `//@ requires a == b && a != b\n//@ ensures \\result == 42\nexport function c4(a: number, b: number): number { return a }`],
    ["E23 reflexive tautology", `//@ ensures \\result == \\result\nexport function t1(x: number): number { return x }`],
    ["E24 split empty", `//@ requires s.length > 0\n//@ ensures \\result == 0\nexport function sp(s: string): number { return s.split("").length }`],
    ["E26 toUpperCase length", `//@ ensures \\result == s.length\nexport function upc(s: string): number { return s.toUpperCase().length }`],
    ["E27 new Set(var)", `//@ requires xs.length > 0\n//@ ensures \\result == 0\nexport function ss(xs: number[]): number { return new Set(xs).size }`],
    ["E28b new Map(entries)", `//@ ensures \\result == 0\nexport function ms(): number { const m: Map<string, number> = new Map([["a", 1], ["b", 2]]); return m.size }`],
    ["E30 for..in drop", `//@ ensures \\result == 0\nexport function fi(o: Record<string, number>): number { let c = 0; for (const k in o) { c++ } return c }`],
    ["Math.sqrt(-1)", `//@ ensures \\result == 0\nexport function sq(): number { return Math.sqrt(-1) }`],
  ]

  for (const [label, code] of exploitCases) {
    it(`never verifies ${label}`, async () => {
      const res = await verifyTsModuleWithBayleaf(code, { filePath: `${label.replace(/[^a-z0-9]/gi, "_")}.ts`, resolveImports: false, timeoutMs: 10_000 })
      expect(res.status).not.toBe("verified")
    }, 15_000)
  }

  it("reports verifiedCount excluding prelude helpers", async () => {
    if (!HAS_BAYLEAF) return
    const code = `//@ ensures \\result >= 0\nexport function splitLen(s: string): number { return s.split(",").length }`
    const res = await verifyTsModuleWithBayleaf(code, { filePath: "split-count.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(res.status).toBe("verified")
    expect(res.verifiedCount).toBe(1)
  }, 20_000)
})

describe("R1 vacuity checker", () => {
  it("detects per-function vacuity, contradictions, and tautologies", () => {
    expect(checkDafnyVacuity("method a(x: int) requires x > 0 requires x < 0 ensures result == 1 {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method a(x: int) requires 1 == 2 ensures result == 1 {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method a(x: int) requires false && x > 0 ensures result == 1 {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method a(a: int, b: int) requires a == b && a != b ensures result == 1 {}").vacuous).toBe(true)
    expect(checkDafnyVacuity("method a() returns (result: int) ensures result == result { result := 0; }").vacuous).toBe(true)
    expect(checkDafnyVacuity("method a() returns (result: int) ensures result >= 0 || result < 0 { result := 0; }").vacuous).toBe(true)
    expect(checkDafnyVacuity("method a() returns (result: bool) ensures result == true || result == false { result := true; }").vacuous).toBe(true)
    // Mixed-file ensures true must be caught even when a sibling has a real postcondition.
    const mixed = "method triv() returns (r: int) ensures true { r := 0; }\nmethod realFn(x: int) returns (r: int) ensures r >= x { r := x; }"
    expect(checkDafnyVacuity(mixed).vacuous).toBe(true)
  })
})

describe("R1 mutation checker", () => {
  it("skips + -> - on string variables, enforces per-function maxMutants, covers class methods/default exports, and skips nested functions", async () => {
    const strCode = `//@ ensures \\result.length >= 0\nexport function cat(a: string, b: string): string { return a + b }`
    const strMuts = await generateContractMutants(ts, strCode, "cat.ts")
    expect(strMuts.filter((m) => m.originalOp === "+" && m.mutatedOp === "-")).toHaveLength(0)

    const twoFn = [
      `//@ ensures \\result > 0`,
      `export function big(a: number, b: number): number { return a + b + a + b }`,
      `//@ ensures \\result >= 0`,
      `export function second(x: number): number { return x > 0 ? x : -x }`,
    ].join("\n")
    const muts = await generateContractMutants(ts, twoFn, "two.ts", 2)
    expect(muts.some((m) => m.functionName === "big")).toBe(true)
    expect(muts.some((m) => m.functionName === "second")).toBe(true)

    const clsCode = [
      `export class MathBox {`,
      `  //@ ensures \\result >= 0`,
      `  abs(x: number): number { const helper = (y: number) => y + 1; return x < 0 ? -x : x }`,
      `}`,
      `//@ ensures \\result >= x`,
      `export default function (x: number): number { return x + 1 }`,
    ].join("\n")
    const clsMuts = await generateContractMutants(ts, clsCode, "cls.ts")
    expect(clsMuts.some((m) => m.functionName === "abs")).toBe(true)
    expect(clsMuts.some((m) => m.functionName === "default")).toBe(true)
    expect(clsMuts.filter((m) => m.originalOp === "+" && m.line === 3)).toHaveLength(0)
  })

  it("does not report false survived warnings on equivalent boundary mutants (absVal, maxOf)", async () => {
    if (!HAS_BAYLEAF) return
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
    const absMut = await checkContractMutations(absCode, { filePath: "abs.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(absMut.originalVerified).toBe(true)
    expect(absMut.survived).toBe(0)

    const maxCode = [
      `//@ ensures a == 0 && b == 0 ==> Object.is(\\result,a)`,
      `//@ requires a >= -1000000 && a <= 1000000 && b >= -1000000 && b <= 1000000`,
      `//@ ensures \\result >= a && \\result >= b`,
      `//@ ensures \\result == a || \\result == b`,
      `export function maxOf(a: number, b: number): number { if (a >= b) return a; return b }`,
    ].join("\n")
    const maxMut = await checkContractMutations(maxCode, { filePath: "max.ts", resolveImports: false, timeoutMs: 15_000 })
    expect(maxMut.originalVerified).toBe(true)
    expect(maxMut.survived).toBe(0)
  }, 30_000)
})

describe("R1 guard-cmd G1–G8", () => {
  it("strips comments, checks finite numbers, rewrites == to ===, lowers ==>, handles double spaces, defaults, export default, and re-exports", async () => {
    const tmp = mkdtempSync(join(tmpdir(), "sp-guard-r1-"))
    try {
      const sample = [
        `//@ requires x > 0 // must be positive`,
        `//@ requires x == 10 ==> y > 0`,
        `//@ requires forall(k, k >= 0)`,
        `export function debit(x: number, y = 1): number { return x + y }`,
        `//@  requires x >= 0`,
        `export function dblSpace(x: number): number { return x }`,
        `//@ requires x > 0`,
        `export default function defFn(x: number): number { return x }`,
        `//@ requires x > 0`,
        `function internal(x: number): number { return x }`,
        `export { internal }`,
      ].join("\n")
      const file = join(tmp, "sample.ts")
      writeFileSync(file, sample, "utf8")
      const res = await generateGuardFiles({ targetPath: file })
      expect(res.files).toHaveLength(1)
      const g = res.files[0]!
      // G1: trailing comment stripped, valid TS
      expect(g.code).not.toContain("// must be positive")
      // G3: strict equality and finite number checks
      expect(g.code).toContain('typeof x === "number" && Number.isSafeInteger(x)')
      expect(g.code).toContain("x === 10")
      expect(g.code).not.toMatch(/[^=!]==[^=]/)
      // G4: implication lowered, forall warning emitted
      expect(g.code).toContain("(!(x === 10) || (y > 0))")
      expect(g.warnings.some((w) => w.includes("forall"))).toBe(true)
      // G5: double-space directive handled
      expect(g.functionNames).toContain("dblSpace")
      // G6: default parameter preserved
      expect(g.code).toContain("y = 1")
      // G7: export default preserved
      expect(g.code).toContain("export default function defFn")
      // G8: re-exported internal guarded
      expect(g.functionNames).toContain("internal")
      // Runtime G2/G3 verification
      const mod = await import(`${g.outputPath.replace(/\.guarded\.ts$/, ".ts")}`)
      void mod
      writeFileSync(g.outputPath, g.code, "utf8")
      const guarded = await import(g.outputPath)
      expect(() => guarded.debit({ valueOf: () => 5 })).toThrow()
      expect(() => guarded.debit(Number.NaN)).toThrow()
      expect(() => guarded.debit(Number.POSITIVE_INFINITY)).toThrow()
      expect(() => guarded.dblSpace("")).toThrow()
      expect(guarded.debit(10, 2)).toBe(12)
      expect(guarded.default(5)).toBe(5)
      expect(guarded.internal(3)).toBe(3)
    } finally {
      rmSync(tmp, { recursive: true, force: true })
    }
  })
})

describe("R1 prove-cmd and parity fixes", () => {
  it("preserves : nat in forall, escapes reserved names/$ keys, lowers Pick/Omit, emits pure functions, and narrows != null", async () => {
    const code = [
      `interface Obj { a: number; b: string; c: boolean }`,
      `type RecWithDollar = { $actors: number; $objects: number }`,
      `type OnlyA = Pick<Obj, "a">`,
      `type WithoutC = Omit<Obj, "c">`,
      `type MaybeNum = { awayDays?: number }`,
      `//@ ensures \\result >= 0`,
      `export function pureHelper(x: number): number { return x < 0 ? 0 : x }`,
      `//@ ensures \\result ==> pureHelper(n) >= 0 && forall(i: nat, i >= 0)`,
      `export function usesHelper(n: number): boolean { return n >= 0 }`,
      `export function kwLocals(d: RecWithDollar, a: OnlyA, b: WithoutC, m: MaybeNum): number {`,
      `  const map = d.$actors + a.a + b.a`,
      `  if (m.awayDays != null && m.awayDays >= 0) return m.awayDays + map`,
      `  return map`,
      `}`,
      `//@ ensures \\result == "\\u00a0"`,
      `export function nbsp(): string { return "\\u00a0" }`,
    ].join("\n")
    const { emitted } = await lowerAndEmit(code, "parity.ts")
    expect(emitted.dfySource).toContain("function pureHelper(")
    expect(emitted.dfySource).toContain("forall i: nat ::")
    expect(emitted.dfySource).toContain("var map_ :=")
    expect(emitted.dfySource).toMatch(/datatype (spRecord_\d+) = \1\(a: int\)\s+type OnlyA = \1\b/)
    expect(emitted.dfySource).toMatch(/datatype (spRecord_\d+) = \1\(a: int, b: string\)\s+type WithoutC = \1\b/)
    expect(emitted.dfySource).toContain("m.awayDays.value")
    expect(emitted.dfySource).not.toContain("$actors:")
    expect(dafnySafeName("opened")).toBe("opened_")
    expect(dafnySafeName("map")).toBe("map_")
    expect(dafnySafeName("ghost")).toBe("ghost_")
  })

  it("emits inconclusive ts/contract-unavailable when typescript or bayleaf is unavailable", () => {
    const tmp = mkdtempSync(join(tmpdir(), "sp-prove-r1-"))
    try {
      const f = join(tmp, "unavail.ts")
      writeFileSync(f, `//@ ensures \\result >= 0\nexport function id(x: number): number { return x < 0 ? -x : x }\n`, "utf8")
      const res = spawnSync(process.execPath, [SRC_CLI, "prove", f, "--json", "--no-cache"], {
        encoding: "utf8",
        timeout: 15_000,
        env: { ...process.env, PATH: "", BAYLEAF_PATH: "/nonexistent/bayleaf", Z3_PATH: "/nonexistent/z3" },
      })
      // Either WASM fallback verified (no native needed) or inconclusive was emitted — never silent pass with 0 proved & 0 findings.
      const parsed = JSON.parse(res.stdout) as { proved: unknown[]; findings: { code: string; severity: string }[] }
      expect(parsed.proved.length + parsed.findings.length).toBeGreaterThan(0)
    } finally {
      rmSync(tmp, { recursive: true, force: true })
    }
  })
})
