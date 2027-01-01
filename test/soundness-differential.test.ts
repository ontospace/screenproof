// Differential ts-dafny soundness and vacuity rejection matrices (Parts A-B).
import { describe, expect, it } from "bun:test"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { findExecutableOnPath } from "../src/verify/smt"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const HAS_SOLVER = findBayleafBinary() !== undefined || findExecutableOnPath("z3") !== undefined

interface DifferentialCase {
  readonly name: string
  readonly tsCode: string
  readonly jsOracle: () => boolean
}

const DIFF_CASES: readonly DifferentialCase[] = [
  {
    name: "-7 % 2 >= 0 (Euclidean vs truncated %)",
    tsCode: `//@ requires b != 0\n//@ ensures \\result >= 0\nexport function mod(a: number, b: number): number { return a % b }`,
    jsOracle: () => -7 % 2 >= 0,
  },
  {
    name: "-7 / 2 == -4",
    tsCode: `//@ requires a == -7 && b == 2\n//@ ensures \\result == -4\nexport function ndiv(a: number, b: number): number { return a / b }`,
    jsOracle: () => -7 / 2 === -4,
  },
  {
    name: "1 / 2 == 0",
    tsCode: `//@ requires x == 1\n//@ ensures \\result == 0\nexport function idiv(x: number): number { return x / 2 }`,
    jsOracle: () => 1 / 2 === 0,
  },
  {
    name: "Math.ceil(3 / 2) == 1",
    tsCode: `//@ requires a == 3 && b == 2\n//@ ensures \\result == 1\nexport function cdiv(a: number, b: number): number { return Math.ceil(a / b) }`,
    jsOracle: () => Math.ceil(3 / 2) === 1,
  },
  {
    name: "Math.trunc(-3 / 2) == -2",
    tsCode: `//@ requires a == -3 && b == 2\n//@ ensures \\result == -2\nexport function tdiv(a: number, b: number): number { return Math.trunc(a / b) }`,
    jsOracle: () => Math.trunc(-3 / 2) === -2,
  },
  {
    name: "0.1 + 0.2 === 0.3",
    tsCode: `//@ ensures \\result == true\nexport function fadd(): boolean { return 0.1 + 0.2 === 0.3 }`,
    jsOracle: () => 0.1 + 0.2 === 0.3,
  },
  {
    name: "x + 1 > x at 2^53",
    tsCode: `//@ ensures \\result > x\nexport function inc(x: number): number { return x + 1 }`,
    jsOracle: () => {
      const x = 9007199254740992
      return x + 1 > x
    },
  },
  {
    name: "x === x on NaN",
    tsCode: `//@ ensures \\result == true\nexport function refl(x: number): boolean { return x === x }`,
    jsOracle: () => {
      const x = Number.NaN
      return x === x
    },
  },
  {
    name: "array alias index mutation",
    tsCode: `//@ requires a.length > 0 && a[0] == 1\n//@ ensures \\result == 1\nexport function arrAlias(a: number[]): number { const b = a; b[0] = 99; return a[0]! }`,
    jsOracle: () => {
      const a = [1, 2]
      const b = a
      b[0] = 99
      return a[0] === 1
    },
  },
  {
    name: "array alias push",
    tsCode: `//@ ensures \\result == old(a.length)\nexport function arrPush(a: number[]): number { const b = a; b.push(42); return a.length }`,
    jsOracle: () => {
      const a = [1]
      const origLen = a.length
      const b = a
      b.push(42)
      return a.length === origLen
    },
  },
  {
    name: "object alias prop mutation",
    tsCode: `interface Box { n: number }\n//@ requires x.n == 1\n//@ ensures \\result == 1\nexport function objAlias(x: Box): number { const y = x; y.n = 9; return x.n }`,
    jsOracle: () => {
      const x = { n: 1 }
      const y = x
      y.n = 9
      return x.n === 1
    },
  },
  {
    name: "dropped a.pop()",
    tsCode: `//@ requires a.length == 2\n//@ ensures \\result == old(a.length)\nexport function dropPop(a: number[]): number { a.pop(); return a.length }`,
    jsOracle: () => {
      const a = [10, 20]
      const origLen = a.length
      a.pop()
      return a.length === origLen
    },
  },
  {
    name: "dropped a.shift()",
    tsCode: `//@ requires a.length == 3\n//@ ensures \\result == 3\nexport function dropShift(a: number[]): number { a.shift(); return a.length }`,
    jsOracle: () => {
      const a = [1, 2, 3]
      a.shift()
      return a.length === 3
    },
  },
  {
    name: "dropped a.reverse()",
    tsCode: `//@ requires a.length == 2 && a[0] == 1\n//@ ensures \\result == 1\nexport function dropRev(a: number[]): number { a.reverse(); return a[0]! }`,
    jsOracle: () => {
      const a = [1, 2]
      a.reverse()
      return a[0] === 1
    },
  },
  {
    name: "dropped obj.count = 99",
    tsCode: `interface Cnt { count: number }\n//@ requires obj.count == 1\n//@ ensures \\result == 1\nexport function dropProp(obj: Cnt): number { obj.count = 99; return obj.count }`,
    jsOracle: () => {
      const obj = { count: 1 }
      obj.count = 99
      return obj.count === 1
    },
  },
  {
    name: "switch fallthrough without break",
    tsCode: `//@ ensures x == 1 ==> \\result == 1\nexport function swFall(x: number): number { let r = 0; switch (x) { case 1: r = 1; case 2: r = 2; break; default: r = 3 } return r }`,
    jsOracle: () => {
      const fn = new Function("const x = 1; let r = 0; switch (x) { case 1: r = 1; case 2: r = 2; break; default: r = 3 } return r === 1") as () => boolean
      return fn()
    },
  },
  {
    name: "try finally override return",
    tsCode: `//@ ensures \\result == 1\nexport function tryFin(): number { try { return 1 } finally { return 999 } }`,
    jsOracle: () => {
      const fn = new Function("try { return 1 } finally { return 999 }") as () => number
      return fn() === 1
    },
  },
  {
    name: "try catch throwing length",
    tsCode: `//@ ensures \\result >= 0\nexport function tryCat(s: string): number { try { return s.length } catch { return -1 } }`,
    jsOracle: () => {
      const run = (s: { readonly length: number }): number => {
        try {
          return s.length
        } catch {
          return -1
        }
      }
      const poison = {
        get length(): number {
          throw new Error("boom")
        },
      }
      return run(poison) >= 0
    },
  },
  {
    name: "filter preserves length",
    tsCode: `//@ ensures \\result == xs.length\nexport function filt(xs: number[]): number { return xs.filter((x) => x > 0).length }`,
    jsOracle: () => {
      const xs = [-1, 0, 2]
      return xs.filter((x) => x > 0).length === xs.length
    },
  },
  {
    name: "unlowerable method call w.getBalance()",
    tsCode: `interface Wallet { getBalance(): number }\n//@ ensures \\result == 0\nexport function bal(w: Wallet): number { return w.getBalance() }`,
    jsOracle: () => {
      const w = { getBalance: () => 42 }
      return w.getBalance() === 0
    },
  },
  {
    name: "power operator x ** 2",
    tsCode: `//@ ensures \\result == 0\nexport function pow(x: number): number { return x ** 2 }`,
    jsOracle: () => {
      const x = 3
      return x ** 2 === 0
    },
  },
  {
    name: "bitwise a | b",
    tsCode: `//@ ensures \\result == 0\nexport function bor(a: number, b: number): number { return a | b }`,
    jsOracle: () => (1 | 2) === 0,
  },
  {
    name: "IIFE arrow call",
    tsCode: `//@ ensures \\result == 0\nexport function iife(): number { return ((x: number) => x + 1)(41) }`,
    jsOracle: () => ((x: number) => x + 1)(41) === 0,
  },
  {
    name: "postfix x++",
    tsCode: `//@ ensures \\result == 0\nexport function postInc(x: number): number { return x++ }`,
    jsOracle: () => {
      let x = 5
      return x++ === 0
    },
  },
  {
    name: "assignment expression (x = 99)",
    tsCode: `//@ ensures \\result == 0\nexport function assignExpr(x: number): number { return (x = 99) }`,
    jsOracle: () => {
      let x = 0
      const r: number = (x = 99)
      return r === 0 && x === 99
    },
  },
  {
    name: "prefix unary ~x",
    tsCode: `//@ ensures \\result == x\nexport function preTilde(x: number): number { return ~x }`,
    jsOracle: () => {
      const x = 5
      return ~x === x
    },
  },
  {
    name: "prefix unary +x",
    tsCode: `//@ ensures \\result == x\nexport function prePlus(x: number | string): number | string { return +x }`,
    jsOracle: () => {
      const x: number | string = "5"
      return Object.is(+x, x)
    },
  },
  {
    name: "prefix unary ++x",
    tsCode: `//@ ensures \\result == x\nexport function preInc(x: number): number { return ++x }`,
    jsOracle: () => {
      let x = 5
      const orig = x
      return ++x === orig
    },
  },
  {
    name: "null === undefined proved true",
    tsCode: `//@ requires a == null && b == undefined\n//@ ensures \\result == true\nexport function nullUndef(a: number | null | undefined, b: number | null | undefined): boolean { return a === b }`,
    jsOracle: () => {
      const a: number | null | undefined = null
      const b: number | null | undefined = undefined
      return (a === b) === true
    },
  },
  {
    name: '"hello".split("").length == 0',
    tsCode: `//@ ensures \\result == 0\nexport function splitEmpty(): number { return "hello".split("").length }`,
    jsOracle: () => "hello".split("").length === 0,
  },
  {
    name: '"ß".toUpperCase().length == s.length',
    tsCode: `//@ ensures \\result == s.length\nexport function upperLen(s: string): number { return s.toUpperCase().length }`,
    jsOracle: () => {
      const s = "ß"
      return s.toUpperCase().length === s.length
    },
  },
  {
    name: "new Set(xs).size == 0",
    tsCode: `//@ requires xs.length > 0\n//@ ensures \\result == 0\nexport function setSize(xs: number[]): number { return new Set(xs).size }`,
    jsOracle: () => new Set([1, 2]).size === 0,
  },
  {
    name: 'new Map([["a", 1], ["b", 2]]).size == 0',
    tsCode: `//@ ensures \\result == 0\nexport function mapSize(): number { const m: Map<string, number> = new Map([["a", 1], ["b", 2]]); return m.size }`,
    jsOracle: () =>
      new Map([
        ["a", 1],
        ["b", 2],
      ]).size === 0,
  },
  {
    name: "for..in loop dropped",
    tsCode: `//@ ensures \\result == 0\nexport function forInLoop(o: Record<string, number>): number { let c = 0; for (const k in o) { void k; c++ } return c }`,
    jsOracle: () => {
      const o: Record<string, number> = { a: 1, b: 2 }
      let c = 0
      for (const k in o) {
        void k
        c += 1
      }
      return c === 0
    },
  },
]

describe("Part A — Differential ts-dafny soundness matrix", () => {
  for (const tc of DIFF_CASES) {
    it(`rejects unsound contract: ${tc.name}`, async () => {
      expect(tc.jsOracle()).toBe(false)
      if (!HAS_SOLVER) return
      const res = await verifyTsModuleWithBayleaf(tc.tsCode, {
        filePath: `${tc.name.replace(/[^a-z0-9]/gi, "_")}.ts`,
        resolveImports: false,
        timeoutMs: 10_000,
      })
      expect(res.status).not.toBe("verified")
    }, 15_000)
  }
})

const VACUITY_CASES: readonly [string, string][] = [
  ["requires x > 0 && x < 0", `//@ requires x > 0 && x < 0\n//@ ensures \\result == 42\nexport function v1(x: number): number { return x }`],
  ["requires 1 == 2", `//@ requires 1 == 2\n//@ ensures \\result == 42\nexport function v2(x: number): number { return x }`],
  ["requires false && x > 0", `//@ requires false && x > 0\n//@ ensures \\result == 42\nexport function v3(x: number): number { return x }`],
  ["requires a == b && a != b", `//@ requires a == b && a != b\n//@ ensures \\result == 42\nexport function v4(a: number, b: number): number { return a }`],
  ["ensures \\result == \\result", `//@ ensures \\result == \\result\nexport function v5(x: number): number { return x }`],
  ["ensures \\result >= 0 || \\result < 0", `//@ ensures \\result >= 0 || \\result < 0\nexport function v6(x: number): number { return x }`],
  ["ensures \\result == true || \\result == false", `//@ ensures \\result == true || \\result == false\nexport function v7(x: boolean): boolean { return x }`],
  [
    "mixed-file ensures true with real contract",
    `//@ ensures true\nexport function triv(): number { return 0 }\n//@ ensures \\result >= x\nexport function realFn(x: number): number { return x }`,
  ],
]

describe("Part B — Vacuity rejection matrix", () => {
  for (const [label, code] of VACUITY_CASES) {
    it(`rejects vacuous contract: ${label}`, async () => {
      if (!HAS_SOLVER) return
      const res = await verifyTsModuleWithBayleaf(code, {
        filePath: `${label.replace(/[^a-z0-9]/gi, "_")}.ts`,
        resolveImports: false,
        timeoutMs: 10_000,
      })
      expect(res.status).not.toBe("verified")
    }, 15_000)
  }
})
