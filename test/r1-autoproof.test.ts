// Round 1 regression tests for auto-proof (P0-1, P0-2, P0-3, P0-6, P1-1..P1-8, hn P1-4/P2-5) and tsrs-oracle (P1-10, P2-1..P2-3).
import { describe, expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync, mkdirSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { runAutoProofs } from "../src/verify/auto-proof/index"
import { toSmtSym } from "../src/verify/auto-proof/smt-encode"
import { createTsrsTypeOracle } from "../src/verify/tsrs-oracle"

const ROOT = resolve(import.meta.dir, "..")

describe("Round 1: P0 auto-proof fixes", () => {
  test("P0-1: no false proved claims on mutated/multiplicative for loops", async () => {
    const nonTermCases = [
      { path: "src/loop-dec.ts", code: `export function f(n: number) { for (let i = 0; i < n; i++) { i--; } }` },
      { path: "src/loop-assign.ts", code: `export function f(arr: number[]) { for (let i = 0; i < arr.length; i++) { i = 100; arr[i]!; } }` },
      { path: "src/loop-mul.ts", code: `export function f(n: number) { for (let i = 0; i < n; i *= 2) {} }` },
    ]
    for (const c of nonTermCases) {
      const res = await runAutoProofs([c])
      expect(res.proved.some((p) => p.property.startsWith("ts/non-termination:"))).toBe(false)
      expect(res.proved.some((p) => p.property.startsWith("ts/bounds-out-of-range:"))).toBe(false)
    }
    // `arr.pop()` in `for (let i = 0; i < arr.length; i++)` strictly shrinks `arr.length - i` (terminates),
    // while `arr[i]!` remains out of bounds and must never be proved safe.
    const popRes = await runAutoProofs([{ path: "src/loop-pop.ts", code: `export function f(arr: number[]) { for (let i = 0; i < arr.length; i++) { arr.pop(); arr[i]!; } }` }])
    expect(popRes.proved.some((p) => p.property.startsWith("ts/bounds-out-of-range:"))).toBe(false)
    expect(popRes.findings.some((f) => f.code === "ts/bounds-out-of-range")).toBe(true)
    const dec = await runAutoProofs([nonTermCases[0]!])
    expect(dec.findings.some((f) => f.code === "ts/non-termination")).toBe(true)
    const assign = await runAutoProofs([nonTermCases[1]!])
    expect(assign.findings.some((f) => f.code === "ts/non-termination")).toBe(true)
    const mul = await runAutoProofs([nonTermCases[2]!])
    expect(mul.findings.some((f) => f.code === "ts/non-termination")).toBe(true)
  })

  test("P0-2: nested arrow callbacks and function expressions are checked", async () => {
    const res = await runAutoProofs([
      {
        path: "src/nested.ts",
        code: `
export function f(xs: number[]) {
  return xs.map((x) => {
    const y = x / 0;
    const a: number[] = [];
    return y + a[-1] + Math.sqrt(-1);
  });
}
export function g() {
  const fn = function (x: number) { return x / 0; };
  return fn(1);
}
`,
      },
    ])
    const codes = res.findings.map((f) => f.code)
    expect(codes).toContain("ts/div-by-zero")
    expect(codes).toContain("ts/bounds-out-of-range")
    expect(codes).toContain("ts/integer-overflow-nan")
  })

  test("P0-3: cross-file FunctionSummary collision does not suppress div-by-zero", async () => {
    const res = await runAutoProofs([
      { path: "src/a.ts", code: `export function helper(d: number) { return 10 / d; }\nexport function callA() { return helper(0); }` },
      { path: "src/b.ts", code: `export function helper(d: number) { if (d === 0) return 0; return 10 / d; }\nexport function callB() { return helper(0); }` },
    ])
    expect(res.findings.some((f) => f.code === "ts/div-by-zero" && f.location.startsWith("src/a.ts"))).toBe(true)
    expect(res.findings.some((f) => f.code === "ts/div-by-zero" && f.location.startsWith("src/b.ts"))).toBe(false)
  })

  test("P0-3b: imported helper resolves cross-file summary properly", async () => {
    const res = await runAutoProofs([
      { path: "src/lib.ts", code: `export function unsafeDiv(d: number) { return 10 / d; }` },
      { path: "src/use.ts", code: `import { unsafeDiv } from "./lib";\nexport function run() { return unsafeDiv(0); }` },
    ])
    expect(res.findings.some((f) => f.code === "ts/div-by-zero" && f.location.startsWith("src/use.ts"))).toBe(true)
  })

  test("P0-6: toSmtSym is injective for a__b, a.b, and a_dot_b", async () => {
    const s1 = toSmtSym("a__b")
    const s2 = toSmtSym("a.b")
    const s3 = toSmtSym("a_dot_b")
    expect(s1).not.toBe(s2)
    expect(s2).not.toBe(s3)
    expect(s1).not.toBe(s3)

    const res = await runAutoProofs([
      { path: "src/col.ts", code: `export function f(a__b: number, a: { b: number }) { if (a__b > 0) { if (a.b === 0) { return 1; } } return 0; }` },
    ])
    expect(res.findings.filter((f) => f.code === "ts/unreachable-or-assertion-fail")).toHaveLength(0)
  })
})

describe("Round 1: P1 auto-proof fixes", () => {
  test("P1-1: late-guard bypass in summary.ts does not suppress caller div-by-zero", async () => {
    const res = await runAutoProofs([
      {
        path: "src/late.ts",
        code: `export function divLate(x: number, d: number) { const r = x / d; if (d === 0) return 0; return r; }\nexport function call() { return divLate(1, 0); }`,
      },
    ])
    expect(res.findings.some((f) => f.code === "ts/div-by-zero")).toBe(true)
  })

  test("P1-2: ts/unsafe-non-null-assertion catches all missed patterns", async () => {
    const res = await runAutoProofs([
      {
        path: "src/nn.ts",
        code: `
declare function maybeNull(): string | null;
export function ifArr(arr: number[]) { if (arr) { return arr[0]!; } return 0; }
export function reassignCall(x: string | null) { if (x) { x = maybeNull(); return x!.length; } return 0; }
export function reassignBranch(x: string | null, c: boolean) { if (x !== null) { if (c) { x = null; } return x!.length; } return 0; }
export function reassignParam(x: string | null, y: string | null) { if (x !== null) { x = y; return x!.length; } return 0; }
export function mapDelVar(m: Map<string, number>, k: string) { if (m.has(k)) { const _ok = m.delete(k); return m.get(k)!; } return 0; }
export function mapClearIf(m: Map<string, number>, k: string, c: boolean) { if (m.has(k)) { if (c) m.clear(); return m.get(k)!; } return 0; }
export function mapDelOther(m: Map<string, number>, a: string, b: string) { if (m.has(a)) { m.delete(b); return m.get(a)!; } return 0; }
export function destrOpt(o: { a?: string }) { const { a } = o; return a!.length; }
export function optChainBang(o?: { a?: { b?: number } }) { return o?.a?.b! + 1; }
export function popTwice(arr: number[]) { if (arr.length > 0) { arr.pop(); return arr.pop()!; } return 0; }
export function idx1(arr: number[]) { if (arr.length > 0) return arr[1]!; return 0; }
`,
      },
    ])
    const nn = res.findings.filter((f) => f.code === "ts/unsafe-non-null-assertion")
    expect(nn.length).toBeGreaterThanOrEqual(11)
  })

  test("P1-3: ts/bounds-out-of-range catches pop/shift/splice/length=0/module-const/empty-minus-1/i+1", async () => {
    const res = await runAutoProofs([
      {
        path: "src/oob.ts",
        code: `
const ARR = [1, 2];
ARR.pop();
ARR.pop();
export function modConst() { return ARR[0]!; }
export function postPop() { const a = [1]; a.pop(); return a[0]; }
export function postShift() { const a = [1]; a.shift(); return a[0]; }
export function lenZero() { const a = [1, 2]; a.length = 0; return a[0]!; }
export function spliced() { const a = [1, 2]; a.splice(0, 2); return a[0]!; }
export function emptyMinus1(arr: number[]) { if (arr.length === 0) { return arr[arr.length - 1]; } return 0; }
export function step2Plus1(arr: number[]) { for (let i = 0; i < arr.length; i += 2) { arr[i + 1]!; } }
`,
      },
    ])
    const oob = res.findings.filter((f) => f.code === "ts/bounds-out-of-range")
    expect(oob.length).toBeGreaterThanOrEqual(7)
  })

  test("P1-4: ts/div-by-zero catches ternary, ??, ||, unguarded .length, reversed 0===d, module const", async () => {
    const res = await runAutoProofs([
      {
        path: "src/div.ts",
        code: `
const D = 0;
export function modZero(x: number) { return x / D; }
export function tern(x: number, cond: boolean) { const d = cond ? 0 : 2; return x / d; }
export function coal(x: number, y: number | null) { const d = y ?? 0; return x / d; }
export function orZ(x: number, y: number) { const d = y || 0; return x / d; }
export function lenDiv(x: number, arr: number[]) { return x / arr.length; }
export function revEq(x: number, d: number) { if (0 === d) { return x / d; } return 0; }
export function inlineCoal(x: number, d: number | null) { return x / (d ?? 0); }
`,
      },
    ])
    const divs = res.findings.filter((f) => f.code === "ts/div-by-zero")
    expect(divs.length).toBeGreaterThanOrEqual(7)
  })

  test("P1-5: ts/non-termination catches while(1), const true, unreachable break, float stalls, mutual recursion, unused &&", async () => {
    const res = await runAutoProofs([
      {
        path: "src/nt.ts",
        code: `
export function w1(x: number) { while (1) { x++; } }
export function wConst() { const always = true; while (always) {} }
export function wFalseBreak() { while (true) { if (false) break; } }
export function wNotDone() { let done = false; while (!done) {} }
export function fEps() { for (let x = 1e16; x < 1e16 + 10; x += 1) {} }
export function wFloatNeq() { let x = 0; while (x !== 1) { x += 0.1; } }
function a(n: number): number { return b(n); }
function b(n: number): number { return a(n); }
export function callMut() { return a(1); }
export function recUnusedAnd(n: number, flag: boolean): number { const ok = flag && true; return ok ? recUnusedAnd(n + 1, flag) : recUnusedAnd(n + 1, flag); }
`,
      },
    ])
    const nt = res.findings.filter((f) => f.code === "ts/non-termination")
    expect(nt.length).toBeGreaterThanOrEqual(8)
  })

  test("P1-6: ts/integer-overflow-nan catches Math.pow, acos/asin, parseInt radix, Array/TypedArray RangeError, Infinity - Infinity", async () => {
    const res = await runAutoProofs([
      {
        path: "src/nan.ts",
        code: `
export const p = () => Math.pow(2, 60);
export const ac = () => Math.acos(2);
export const as = () => Math.asin(2);
export const pn = () => Math.pow(-1, 0.5);
export const pi = () => parseInt("9", 2);
export const bigArr = () => new Array(2 ** 32);
export const callArr = () => Array(-1);
export const u8 = () => new Uint8Array(-1);
export const f64 = () => new Float64Array(-1);
export const inf = () => Infinity - Infinity;
export const floatEq = () => 0.1 + 0.2 === 0.3;
export const nanSelf = (x: number) => x === x;
`,
      },
    ])
    const nans = res.findings.filter((f) => f.code === "ts/integer-overflow-nan")
    expect(nans.length).toBeGreaterThanOrEqual(12)
  })

  test("P1-7: ts/unreachable-or-assertion-fail catches if(false), const flag, exhaustive guards, bool else, dead code after return/alwaysThrows", async () => {
    const res = await runAutoProofs([
      {
        path: "src/unr.ts",
        code: `
function fail(): never { throw new Error("x"); }
export function ifFalse() { if (false) { return 1; } return 0; }
export function constFalse() { const flag = false; if (flag) { return 1; } return 0; }
export function exhaustiveNum(x: number) { if (x >= 0) return 1; if (x < 0) return -1; return 0; }
export function exhaustiveBool(b: boolean) { if (b) return 1; else if (!b) return 2; else return 3; }
export function afterReturn() { return 1; const x = 2; return x; }
export function afterFail() { fail(); return 1; }
export function exhaustiveWithNaN(x: number) { if (Number.isNaN(x)) return 2; if (x >= 0) return 1; if (x < 0) return -1; return 0; }
export function exhaustiveChecked(x:number){if(typeof x!=="number")return 3;if(Number.isNaN(x))return 2;if(x>=0)return 1;if(x<0)return -1;return 0;}
`,
      },
    ])
    const unr = res.findings.filter((f) => f.code === "ts/unreachable-or-assertion-fail")
    expect(new Set(unr.map((f) => f.location))).toEqual(new Set([3, 4, 6, 7, 8, 10].map((line) => "src/unr.ts:" + line)))
    // NaN reaches exhaustiveNum's fallback. An omitted argument also
    // reaches exhaustiveWithNaN's fallback after type erasure.
    const fallback = (x?: number) => (Number.isNaN(x) ? 2 : x! >= 0 ? 1 : x! < 0 ? -1 : 0)
    expect(fallback()).toBe(0)
    expect(res.proved.some((p) => p.subject === "src/unr.ts:9" && p.ruleId === "ts/unreachable-or-assertion-fail" && p.property.includes("declared input types"))).toBe(true)
    expect(unr.every((f) => f.severity === "error")).toBe(true)
  })

  test("P1-8: zero false positives on 8 idiomatic safe TypeScript snippets", async () => {
    const res = await runAutoProofs([
      {
        path: "src/safe-idioms.ts",
        code: `
export function s1(arr: number[]) { if (!arr.length) return 0; return arr[0]!; }
export function s2(arr?: number[]) { if (arr?.length) return arr[0]!; return 0; }
export function s3(arr: number[]) { if (0 < arr.length) return arr[0]!; return 0; }
export function s4(x: string | null) { if (null !== x) return x!.length; return 0; }
function first(arr: number[]) { if (arr.length === 0) return 0; return arr[0]!; }
export function s5() { return first([]); }
export function s6(m: Map<number, number>, a: number, b: number) { if (m.has(a + b)) { return m.get(a+b)!; } return 0; }
export function s7(obj: { length: number }) { if (obj.length < 0) return 1; return 0; }
export function s8(arr: number[]) { if (arr.length > 0) return arr[0]!; return 0; }
`,
      },
    ])
    expect(res.findings).toHaveLength(0)
  })

  test("hn P1-4 & P2-5: BillingProration concrete witness and array alias invalidation", async () => {
    const bp = readFileSync(join(ROOT, "examples/typescript/BillingProration.ts"), "utf8")
    const res = await runAutoProofs([{ path: "examples/typescript/BillingProration.ts", code: bp }])
    const oob = res.findings.find((f) => f.code === "ts/bounds-out-of-range")
    expect(oob).toBeDefined()
    expect(oob?.counterexample).not.toBe("tiers.length = tiers.length")
    expect(oob?.counterexample).toContain("tiers.length = 0")

    const aliasRes = await runAutoProofs([{ path: "src/alias.ts", code: `export function aliasTest(a: number[]) { const b = a; a.pop(); return b[a.length]!; }` }])
    expect(aliasRes.findings.some((f) => f.code === "ts/bounds-out-of-range")).toBe(true)
  })
})

describe("Round 1: tsrs-oracle fixes (P1-10, P2-1, P2-2, P2-3)", () => {
  test("supports project references, rejects invalid tsconfig JSON, fixes array/tuple unions, and bounds-checks offsets", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-tsrs-r1-"))
    try {
      // P2-2: invalid JSON tsconfig returns undefined.
      const badDir = join(dir, "bad")
      mkdirSync(badDir, { recursive: true })
      writeFileSync(join(badDir, "tsconfig.json"), "{ invalid json", "utf8")
      expect(await createTsrsTypeOracle(badDir)).toBeUndefined()

      // P1-10: project-reference monorepo.
      const mono = join(dir, "mono")
      const pkgA = join(mono, "packages/a/src")
      mkdirSync(pkgA, { recursive: true })
      writeFileSync(join(mono, "tsconfig.json"), JSON.stringify({ files: [], references: [{ path: "./packages/a" }] }), "utf8")
      writeFileSync(
        join(mono, "packages/a/tsconfig.json"),
        JSON.stringify({ compilerOptions: { target: "ES2024", module: "ESNext", strict: true }, include: ["src/**/*.ts"] }),
        "utf8"
      )
      const fileA = join(pkgA, "a.ts")
      const codeA = [
        "type MyArr = (string | number)[]",
        "export const unionArr: Array<string | number> = ['x', 1]",
        "export const tup: [string, number] = ['x', 1]",
        "export const aliasArr: MyArr = ['x', 1]",
        "export const num = 7",
        "",
      ].join("\n")
      writeFileSync(fileA, codeA, "utf8")

      const oracle = await createTsrsTypeOracle(mono)
      expect(oracle).toBeDefined()
      try {
        // P1-10: unionArr, tup, aliasArr must all be array/string = true.
        expect(await oracle!.isArrayOrStringAt(fileA, codeA.indexOf("unionArr") + 1)).toBe(true)
        expect(await oracle!.isArrayOrStringAt(fileA, codeA.indexOf("tup") + 1)).toBe(true)
        expect(await oracle!.isArrayOrStringAt(fileA, codeA.indexOf("aliasArr") + 1)).toBe(true)
        expect(await oracle!.isArrayOrStringAt(fileA, codeA.indexOf("num") + 1)).toBe(false)
        // P2-1: out-of-bounds offsets return undefined.
        expect(await oracle!.getTypeStringAt(fileA, -5)).toBeUndefined()
        expect(await oracle!.getTypeStringAt(fileA, 999999)).toBeUndefined()
      } finally {
        await oracle!.close()
      }
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
})

describe("Round 1: auto-proof soundness and false-positive regressions", () => {
  test("closure-mutated let flags do not emit false ts/unreachable-or-assertion-fail", async () => {
    const res = await runAutoProofs([
      {
        path: "src/closure-flag.ts",
        code: `
export function run(cb: (fn: () => void) => void) {
  let cancelled = false;
  cb(() => { cancelled = true; });
  if (cancelled) return 1;
  return 0;
}
`,
      },
    ])
    expect(res.findings.filter((f) => f.code === "ts/unreachable-or-assertion-fail")).toHaveLength(0)
  })

  test("multi-offset bounds require a lower bound and integral offsets", async () => {
    const res = await runAutoProofs([
      {
        path: "src/multi-offset.ts",
        code: `
export function withBang(arr: number[], i: number) {
  if (i >= 0 && i + 3 < arr.length) return arr[i + 1]! + arr[i + 2]! + arr[i + 3]!;
  return 0;
}
export function withoutBang(arr: number[], i: number) {
  if (i >= 0 && i + 3 < arr.length) return arr[i + 1] + arr[i + 2] + arr[i + 3];
  return 0;
}
export function upperOnly(arr: number[], i: number) {
  if (i + 3 < arr.length) return arr[i + 1]! + arr[i + 2]! + arr[i + 3]!;
  return 0;
}
export function completeGuard(arr: number[], i: number) {
  if (Number.isInteger(i) && i >= 0 && i + 3 < arr.length) return arr[i+1]! + arr[i+2]! + arr[i+3]!;
  return 0;
}
`,
      },
    ])
    const bounds = res.findings.filter((f) => f.code === "ts/bounds-out-of-range")
    expect(bounds.map((f) => f.location)).toEqual([3, 3, 3, 7, 7, 7, 11, 11, 11].map((n) => "src/multi-offset.ts:" + n))
    for (const f of bounds) {
      expect(f.severity).toBe("error")
      const index = Number(f.counterexample?.match(/index = ([^,]+)/)?.[1])
      expect(f.counterexample).toContain("index = ")
      expect(!Number.isInteger(index) || index < 0).toBe(true)
    }
    expect(res.proved.filter((p) => p.subject === "src/multi-offset.ts:15" && p.ruleId === "ts/bounds-out-of-range")).toHaveLength(3)
    expect(res.findings.filter((f) => f.location === "src/multi-offset.ts:15")).toHaveLength(0)
  }, 25_000)

  test("implicit void fallthrough allows a recursive link, while a guarded depth bounds recursion", async () => {
    const res = await runAutoProofs([
      {
        path: "src/implicit-void-rec.ts",
        code: `
type Node = { next?: Node; done: boolean };
export function run(root: Node, cond: boolean) {
  const visit = (n: Node) => {
    if (cond) return visit(n.next!);
  };
  visit(root);
}
export function safe(root: Node, cond: boolean, depth:number) {
  const visit = (n: Node,k:number) => {
    if (cond && Number.isSafeInteger(k) && k>0 && n.next) return visit(n.next,k-1);
  };
  visit(root,depth);
}
`,
      },
    ])
    const cycles = res.findings.filter((f) => f.code === "ts/non-termination")
    expect(cycles).toHaveLength(1)
    expect(cycles[0]).toMatchObject({ severity: "error", location: "src/implicit-void-rec.ts:4", level: "smt-proved" })
    expect(cycles[0]?.counterexample).toContain("root.next === root")
    expect(cycles[0]?.counterexample).toContain("cond = true")
    expect(res.findings.some((f) => f.code === "ts/unsafe-non-null-assertion" && f.severity === "error" && f.location.endsWith(":5"))).toBe(true)
    expect(res.proved.some((p) => p.ruleId === "ts/non-termination" && p.subject.endsWith(":10"))).toBe(true)
  }, 15_000)

  test("mutual recursion stalls on large values and decreases on the safe integer domain", async () => {
    const res = await runAutoProofs([
      {
        path: "src/guarded-mutual.ts",
        code: `
export function isA(n: number): boolean {
  return n <= 0 || isB(n - 1);
}
export function isB(n: number): boolean {
  return n > 0 && isA(n - 1);
}
export function safeA(n: number) { if (!Number.isSafeInteger(n)) return false; return n <= 0 || safeB(n-1); }
export function safeB(n: number) { if (!Number.isSafeInteger(n)) return false; return n > 0 && safeA(n-1); }
`,
      },
    ])
    const cycles = res.findings.filter((f) => f.code === "ts/non-termination")
    expect(cycles.map((f) => f.location).sort()).toEqual(["src/guarded-mutual.ts:2", "src/guarded-mutual.ts:5"])
    for (const f of cycles) {
      expect(f.severity).toBe("error")
      expect(f.counterexample).toContain("isA -> isB -> isA")
      const n = Number(f.counterexample?.match(/n = ([^,]+)/)?.[1])
      expect(n > 0 && n - 1 === n).toBe(true)
    }
    expect(
      res.proved
        .filter((p) => p.ruleId === "ts/non-termination")
        .map((p) => p.subject)
        .sort()
    ).toEqual(["src/guarded-mutual.ts:8", "src/guarded-mutual.ts:9"])
  }, 15_000)

  test("non-terminating and OOB for loops emit zero bogus proved claims", async () => {
    const cases = [
      { path: "src/bad-dec.ts", code: `export function f(n: number) { for (let i = 0; i < n; i++) { i--; } }` },
      { path: "src/bad-mul.ts", code: `export function f(n: number) { for (let i = 0; i < n; i *= 2) {} }` },
    ]
    for (const c of cases) {
      const res = await runAutoProofs([c])
      expect(res.proved.some((p) => p.property.startsWith("ts/non-termination:"))).toBe(false)
      expect(res.proved.some((p) => p.property.startsWith("ts/bounds-out-of-range:"))).toBe(false)
    }
    const popRes = await runAutoProofs([{ path: "src/bad-pop.ts", code: `export function f(arr: number[]) { for (let i = 0; i < arr.length; i++) { arr.pop(); arr[i]!; } }` }])
    expect(popRes.proved.some((p) => p.property.startsWith("ts/bounds-out-of-range:"))).toBe(false)
  })
})
