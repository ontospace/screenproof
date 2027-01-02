// Synthetic tests for general Z3 transition-relation loop queries, uniform div/bounds queries,
// scientific-notation-free SMT literals, and signed (>>) vs unsigned (>>>) shift semantics.
import { describe, expect, test } from "bun:test"
import { loadTypeScript, parseSourceFile } from "../src/verify/ast-utils"
import { runAutoProofs } from "../src/verify/auto-proof"
import { createSmtEnv, encodeBitShiftSmt, exprToSmt, formatIntLit, formatRealLit } from "../src/verify/auto-proof/smt-encode"
import { runZ3Smt2 } from "../src/verify/smt"

describe("auto-proof general loop transition-relation queries", () => {
  test("proves multi-var, if/else, midpoint, and break-guarded loops, catches stalls, marks unmodelled inconclusive", async () => {
    const res = await runAutoProofs(
      [
        {
          path: "src/gen-loops.ts",
          code: `
declare function unknownStep(x: number): number
export function multiVar(a: number, b: number): number { if (!Number.isSafeInteger(a) || !Number.isSafeInteger(b) || a < 0 || b > 1_000_000) return a
  while (a < b) {
    if (a + 2 <= b) a += 2
    else a += 1
  }
  return a
}
export function binaryOk(arr: readonly number[], t: number): number {
  let lo = 0
  let hi = arr.length
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2)
    if (arr[mid]! < t) lo = mid + 1
    else hi = mid
  }
  return lo
}
export function binaryStall(arr: readonly number[], t: number): number {
  let lo = 0
  let hi = arr.length
  while (lo < hi) {
    const mid = (lo + hi) >>> 1
    if (arr[mid]! < t) lo = mid
    else hi = mid
  }
  return lo
}
export function deadLoop(): number {
  for (let i = 10; i < 5; ) {}
  return 0
}
export function unmodelledLoop(n: number): number {
  let i = 0
  while (i < n) {
    i = unknownStep(i)
  }
  return i
}
export function doWhileStall(n: number): number {
  let i = 0
  do {
    i += 0
  } while (i < n)
  return i
}
`,
        },
      ],
      { enabledRuleIds: new Set(["ts/non-termination"]), smtTimeoutMs: 1500 }
    )
    const nt = res.findings.filter((f) => f.code === "ts/non-termination")
    expect(nt.some((f) => f.location === "src/gen-loops.ts:12" && f.severity === "error")).toBe(false)
    expect(nt.some((f) => f.location === "src/gen-loops.ts:16" && f.severity === "error")).toBe(false)
    expect(nt.some((f) => f.location === "src/gen-loops.ts:23" && f.severity === "error")).toBe(true)
    expect(nt.some((f) => f.location === "src/gen-loops.ts:31")).toBe(false)
    const unm = nt.find((f) => f.location === "src/gen-loops.ts:36")
    expect(unm?.severity).toBe("inconclusive")
    expect(res.proved.some((p) => p.subject === "src/gen-loops.ts:36" && p.property.startsWith("ts/non-termination:"))).toBe(false)
    expect(nt.some((f) => f.location === "src/gen-loops.ts:43" && f.severity === "error")).toBe(true)
  }, 25_000)
})

describe("auto-proof uniform div-by-zero and array-bounds queries", () => {
  test("applies consistent policy to unguarded params/indexes, respects guards, ??, ||, filter, indexOf, and const literals", async () => {
    const res = await runAutoProofs([
      {
        path: "src/uniform.ts",
        code: `
declare function getDivisor(): number
const ITEMS = [10, 20, 30] as const
export const badParamDiv = (a: number, b: number) => a / b
export const badFilterDiv = (xs: number[]) => 100 / xs.filter((x) => x > 0).length
export const badNullishZero = (a: number, b: number | null) => a / (b ?? 0)
export const badNullishOne = (a: number, b: number | null) => a / (b ?? 1)
export const okOrOne = (a: number, b: number) => a / (b || 1)
export const okConstLenDiv = (a: number) => a / ITEMS.length
export const okConstIdx = () => ITEMS[2]
export const badConstIdx = () => ITEMS[3]
export const badPlainIdx = (xs: number[], i: number) => xs[i]
export const fractionalGuardedIdx = (xs: number[], i: number) => (i >= 0 && i < xs.length ? xs[i] : 0)
export const badIndexOf = (xs: string[], x: string) => xs[xs.indexOf(x)]
export const okIndexOf = (xs: string[], x: string) => {
  const i = xs.indexOf(x)
  return i !== -1 ? xs[i] : ""
}
export const okFindIndex = (xs: number[]) => {
  const i = xs.findIndex((n) => n > 0)
  return i >= 0 ? xs[i] : -1
}
export const unmodelledDiv = (a: number) => a / getDivisor()
export const integerGuardedIdx = (xs: number[], i: number) => (Number.isInteger(i) && i >= 0 && i < xs.length ? xs[i] : 0)
export const okNullishFallback = (a: number, b: number | null) => a / (b == null || b === 0 ? 1 : b)
`,
      },
    ])
    const divs = res.findings.filter((f) => f.code === "ts/div-by-zero")
    const divLines = divs.map((f) => `${f.location}:${f.severity}`)
    expect(divLines).toContain("src/uniform.ts:4:error")
    expect(divLines).toContain("src/uniform.ts:5:error")
    expect(divLines).toContain("src/uniform.ts:6:error")
    expect(divLines).toContain("src/uniform.ts:7:error")
    expect(divLines.some((l) => l.startsWith("src/uniform.ts:8:"))).toBe(false)
    expect(divLines.some((l) => l.startsWith("src/uniform.ts:9:"))).toBe(false)
    expect(divLines).toContain("src/uniform.ts:23:inconclusive")

    const bnds = res.findings.filter((f) => f.code === "ts/bounds-out-of-range")
    const bndLines = bnds.map((f) => `${f.location}:${f.severity}`)
    expect(bndLines.some((l) => l.startsWith("src/uniform.ts:10:"))).toBe(false)
    expect(bndLines).toContain("src/uniform.ts:11:error")
    expect(bndLines).toContain("src/uniform.ts:12:error")
    expect(bndLines).toContain("src/uniform.ts:13:error")
    expect(res.proved.some((p) => p.subject === "src/uniform.ts:24" && p.property.includes("the index is integral"))).toBe(true)
    expect(res.proved.some((p) => p.subject === "src/uniform.ts:25" && p.property.includes("ts/div-by-zero:"))).toBe(true)
    expect(bndLines).toContain("src/uniform.ts:14:error")
    expect(bndLines.some((l) => l.startsWith("src/uniform.ts:17:"))).toBe(false)
    expect(bndLines.some((l) => l.startsWith("src/uniform.ts:20:"))).toBe(false)
  }, 25_000)
})

describe("SMT-LIB2 numeric formatting and signed vs unsigned shift separation", () => {
  test("never emits scientific notation from formatIntLit, formatRealLit, or exprToSmt", async () => {
    const big = formatIntLit(1e300)
    const negBig = formatIntLit(-1e300)
    const tinyReal = formatRealLit(1e-20)
    const bigReal = formatRealLit(1e300)
    for (const s of [big, negBig, tinyReal, bigReal]) {
      expect(s).toBeDefined()
      expect(s).not.toMatch(/[eE][+-]/)
    }
    const ts = await loadTypeScript()
    expect(ts).toBeDefined()
    const sf = await parseSourceFile(ts!, "sci.ts", "const f = (x: number) => x + 1e300 < 1e-10")
    const st = sf.statements[0]! as import("../src/lang/ts").VariableStatement
    const body = (st.declarationList.declarations[0]!.initializer as import("../src/lang/ts").ArrowFunction).body as import("../src/lang/ts").Expression
    const env = createSmtEnv()
    const smt = exprToSmt(ts!, body, env)
    expect(smt).toBeDefined()
    expect(smt).not.toMatch(/[eE][+-]/)
    const check = await runZ3Smt2(`(set-logic QF_LIRA)\n(declare-const sp_x Real)\n(assert ${smt})\n(check-sat)`, { logic: "QF_LIRA" })
    expect(check.status === "sat" || check.status === "unsat").toBe(true)
  })

  test("separates unsigned >>> from signed >> and matches JS 32-bit semantics in Z3", async () => {
    const unsignedExpr = encodeBitShiftSmt("sp_x", 1, true)
    const signedExpr = encodeBitShiftSmt("sp_x", 1, false)
    expect(unsignedExpr).not.toBe(signedExpr)
    expect(unsignedExpr).toBe("(div (mod sp_x 4294967296) 2)")
    expect(signedExpr).toBe("(div (- (mod (+ sp_x 2147483648) 4294967296) 2147483648) 2)")

    const checkUnsigned = await runZ3Smt2(
      `(set-logic QF_LIA)\n(declare-const sp_x Int)\n(assert (= sp_x (- 1)))\n; @goal\n(assert (distinct ${unsignedExpr} 2147483647))\n(check-sat)`,
      { logic: "QF_LIA" }
    )
    expect(checkUnsigned.status).toBe("unsat")

    const checkSigned = await runZ3Smt2(`(set-logic QF_LIA)\n(declare-const sp_x Int)\n(assert (= sp_x (- 1)))\n; @goal\n(assert (distinct ${signedExpr} (- 1)))\n(check-sat)`, {
      logic: "QF_LIA",
    })
    expect(checkSigned.status).toBe("unsat")

    const res = await runAutoProofs([
      {
        path: "src/shifts.ts",
        code: `
export function unsignedSafe(x: number, arr: number[]) {
  const idx = x >>> 1
  if (idx < arr.length) return arr[idx]
  return 0
}
export function signedNeg(x: number, arr: number[]) {
  const idx = x >> 1
  if (idx < arr.length) return arr[idx]
  return 0
}
`,
      },
    ])
    expect(res.findings.some((f) => f.location === "src/shifts.ts:4" && f.code === "ts/bounds-out-of-range")).toBe(false)
    expect(res.findings.some((f) => f.location === "src/shifts.ts:9" && f.code === "ts/bounds-out-of-range")).toBe(true)
  }, 25_000)
})
