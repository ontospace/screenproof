import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { all, decodeScalar, encodeTerms, literal, not, term, type Term } from "../src/verify/auto-proof/float-terms"
import { runZ3Smt2 } from "../src/verify/smt"

describe("module graphs and recursive calls", () => {
  test("a throwing initializer cannot erase an unrelated entry point or its imported function", async () => {
    const files = [
      { path: "unrelated.ts", code: "export const oops=new Array(-1)" },
      { path: "a.ts", code: 'import {divide as apply} from "./b";export const run=()=>apply(7)' },
      { path: "b.ts", code: "const x=7;export const divide=(n:number)=>1/(n-x)" },
      { path: "c.ts", code: "export const ok=(n:number)=>n===0?0:1/n" },
    ]
    const report = await runAutoProofs(files)
    expect(
      report.findings
        .filter((f) => f.code === "ts/div-by-zero")
        .map((f) => f.location)
        .sort()
    ).toEqual(["a.ts:1", "b.ts:1"])
    expect(report.proved.some((p) => p.subject === "c.ts:1" && p.ruleId === "ts/div-by-zero")).toBe(true)
    const only = await runAutoProofs(files.toReversed(), { onlyFiles: new Set(["a.ts"]) })
    expect(only.findings).toHaveLength(1)
    expect(only.findings[0]).toMatchObject({ location: "a.ts:1", severity: "error", code: "ts/div-by-zero" })
  })

  test("independent functions do not share a single project-wide path budget", async () => {
    const fns = Array.from({ length: 144 }, (_, i) => `export function run${i}(){let k=5;while(k>0)k--}`)
    const report = await runAutoProofs([{ path: "all.ts", code: [...fns, "export function last(){while(true){}}"].join("\n") }])
    expect(report.proved.filter((p) => p.ruleId === "ts/non-termination")).toHaveLength(144)
    expect(report.findings).toHaveLength(1)
    expect(report.findings[0]).toMatchObject({ location: "all.ts:145", severity: "error", code: "ts/non-termination" })
  }, 15_000)

  test("the first recursive transition decreases but its successor is a fixed point", async () => {
    const report = await runAutoProofs([
      {
        path: "entry.ts",
        code: [
          "export function main(){const go=(k:number):number=>k>0?go(k===1?k:k-1):0;return go(2)}",
          "export function ok(enabled:boolean){const go=(k:number):number=>enabled&&k>0?go(k-1):0;return go(5)}",
          "export function up(){function go(k:number):number{return k>=9?0:go(k+1)}return go(0)}",
        ].join("\n"),
      },
    ])
    expect(report.findings).toHaveLength(1)
    expect(report.findings[0]).toMatchObject({ location: "entry.ts:1", severity: "error", code: "ts/non-termination" })
    expect(report.findings[0]?.counterexample).toContain("go.k = 1")
    expect(report.proved.map((p) => p.subject)).toEqual(["entry.ts:2", "entry.ts:3"])
  })

  test("exclude a self link, replay a two-object cycle, keep the heap mutation case separate", async () => {
    const report = await runAutoProofs([
      {
        path: "links.ts",
        code: `type Node={next?:Node}
export function visit(n:Node):void{if(n.next && n.next!==n)return visit(n.next)}
export function detach(n:Node):void{if(n.next){const x=n.next;n.next=undefined;return detach(x)}}
export function limit(n:Node, depth:number):void{if(Number.isSafeInteger(depth)&&depth>0&&n.next)return limit(n.next,depth-1)}
`,
      },
    ])
    const bug = report.findings.filter((f) => f.severity === "error")
    expect(bug).toHaveLength(1)
    expect(bug[0]).toMatchObject({ location: "links.ts:2", code: "ts/non-termination" })
    expect(bug[0]?.counterexample).toContain("n.next.next === n")
    expect(report.proved.find((p) => p.subject === "links.ts:3" && p.ruleId === "ts/non-termination")?.property).toContain("present .next fields")
    expect(report.proved.filter((p) => p.subject === "links.ts:4" && p.ruleId === "ts/non-termination")).toHaveLength(1)
  }, 15_000)

  test("a recursive component needs a feasible cycle through each refuted function", async () => {
    const result = await runAutoProofs([
      {
        path: "group.ts",
        code: [
          "export function a(k:number):number{return k===0?a(k):k===1?b(4):0}",
          "export function b(k:number):number{return k===1?a(4):0}",
          "export function p(k:number,b:number):number{return k===1&&b===8?q(k+3,b-1):0}",
          "export function q(k:number,b:number):number{return k===4&&b===7?p(k-3,b+1):0}",
        ].join("\n"),
      },
    ])
    expect(
      result.findings
        .filter((f) => f.severity === "error")
        .map((f) => f.location)
        .sort()
    ).toEqual(["group.ts:1", "group.ts:3", "group.ts:4"])
    expect(result.findings.find((f) => f.location === "group.ts:4")?.counterexample).toContain("p -> q -> p")
  })
})

test("bit-vector projections agree with native Int32 truncation and both Z3 model printers", async () => {
  expect(decodeScalar("(fp (_ bv0 1) (_ bv1023 11) (_ bv0 52))")).toBe(1)
  expect(Object.is(decodeScalar("(_ -zero 11 53)"), -0)).toBe(true)
  const symbol: Term = { kind: "symbol", sort: "Float64", id: "spv_0", label: "x", input: true }
  for (const n of [
    0,
    -0,
    NaN,
    -Infinity,
    Infinity,
    Number.MIN_VALUE,
    0.5,
    1.5,
    2.5,
    254.5,
    255.5,
    0.75,
    -2.75,
    2 ** 31,
    2 ** 32 + 7,
    2 ** 51 + 33,
    2 ** 53 + 6,
    -(2 ** 62 + 4096),
    2 ** 83 + 2 ** 31,
    2 ** 84,
  ]) {
    const low = term("same", term("int32", symbol), literal(n | 0))
    const high = term("same", term("unsignedShift", symbol, literal(4)), literal(n >>> 2))
    const arithmetic = term("same", term("signedShift", symbol, literal(8)), literal(n >> 3))
    const left = term("same", term("leftShift", symbol, literal(2)), literal(n << 1))
    const typed = (
      [
        ["int8", new Int8Array([n])[0]!],
        ["uint8", new Uint8Array([n])[0]!],
        ["clamp8", new Uint8ClampedArray([n])[0]!],
        ["int16", new Int16Array([n])[0]!],
        ["uint16", new Uint16Array([n])[0]!],
        ["uint32", new Uint32Array([n])[0]!],
        ["float32", new Float32Array([n])[0]!],
      ] as const
    ).map(([op, result]) => term("same", term(op, symbol), literal(result)))
    const actual = encodeTerms([term("same", symbol, literal(n))], not(all([low, high, arithmetic, left, ...typed])))
    const result = await runZ3Smt2(actual.script(undefined, false), { logic: "QF_FP", ruleId: "ts/bounds-out-of-range" })
    expect(result.status, String(n) + " " + result.reason).toBe("unsat")
  }
}, 12_000)

test("pinned remainder witnesses preserve JavaScript signs and cannot narrow a later symbolic proof", async () => {
  const x: Term = { kind: "symbol", sort: "Float64", id: "spv_0", label: "x", input: true }
  const y: Term = { kind: "symbol", sort: "Float64", id: "spv_1", label: "y", input: true }
  const z: Term = { kind: "symbol", sort: "Float64", id: "spv_2", label: "z", input: true }
  const encoded = encodeTerms([], term("same", term("mod", x, y), z))
  const retry = encoded.script()
  expect(encoded.logic).toBe("QF_FPBV")
  for (const [a, b] of [
    [5.75, 2],
    [-4, 2],
    [0, -3.25],
    [Number.MIN_VALUE, 1],
    [7, 0],
    [Infinity, -2],
    [-0, Infinity],
    [Number.MAX_VALUE, 7.25],
  ] as const) {
    const expected = a % b
    const pins = new Map([
      [x.id, a],
      [y.id, b],
      [z.id, expected],
    ])
    const options = { logic: encoded.logic, ruleId: "deep/react/identity-leak-missing-key" }
    expect((await runZ3Smt2(encoded.script(pins, false), options)).status).toBe("sat")
    pins.set(z.id, expected === 0 ? -expected : 0)
    expect((await runZ3Smt2(encoded.script(pins, false), options)).status).toBe("unsat")
    expect(encoded.script()).toBe(retry)
  }
})
