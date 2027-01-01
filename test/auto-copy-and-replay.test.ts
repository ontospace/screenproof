import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const div = "ts/div-by-zero"
const dead = "ts/unreachable-or-assertion-fail"

test("typed array construction retains a converted snapshot across independent writes", async () => {
  const r = await runAutoProofs(
    [
      {
        path: "copy.ts",
        code: [
          "export function copied(){const a=[257,0];const b=new Uint8Array(a);a[0]=9;return 1/(b[0]-1)}",
          "export function independent(){const a=new Float64Array([4]);const b=new Float64Array(a);b[0]=0;return 1/a[0]}",
          "export function same(a:Float64Array){if(!a.length)return 1;const b=new Float64Array(a);if(a[0]===0)return 1;return 1/b[0]}",
          "export function width(){return 1/(Float64Array.BYTES_PER_ELEMENT-8)}",
          "export function instance(){return 1/(new Uint16Array(0).BYTES_PER_ELEMENT-2)}",
          "export function own(){const Uint16Array={BYTES_PER_ELEMENT:3};return 1/(Uint16Array.BYTES_PER_ELEMENT-2)}",
        ].join("\n"),
      },
    ],
    { enabledRuleIds: new Set([div]) }
  )
  expect(r.findings.map((f) => [f.location, f.severity])).toEqual([1, 4, 5].map((n) => ["copy.ts:" + n, "error"]))
  expect(r.proved.map((p) => p.subject)).toEqual([2, 3, 6].map((n) => "copy.ts:" + n))
})

test("UTF-16 operations distinguish code units, full codepoints and absent positions", async () => {
  const r = await runAutoProofs(
    [
      {
        path: "codes.ts",
        code: [
          "export function pair(){return 1/('😀'.codePointAt(0)!-128512)}",
          "export function unit(){return 1/('😀'.charCodeAt(0)-128512)}",
          "export function missing(){return 1/('x'.charAt(2).length)}",
          "export function code(s:string){return 1/(s.charCodeAt(-1))}",
          "export function same(s:string){const a=s.charCodeAt(0);if(a===0)return 1;return 1/s.charCodeAt(0)}",
          "export function chars(){return 1/(String.fromCharCode(65536+65).charCodeAt(0)-65)}",
        ].join("\n"),
      },
    ],
    { enabledRuleIds: new Set([div]) }
  )
  expect(r.findings.map((f) => [f.location, f.severity])).toEqual([1, 3, 6].map((n) => ["codes.ts:" + n, "error"]))
  expect(r.proved.map((p) => p.subject)).toEqual([2, 4, 5].map((n) => "codes.ts:" + n))
})

test("explicit branch cases have fresh modules, equal aliases and precise nested control", async () => {
  const path = "entry.ts"
  const code = [
    "let calls=0",
    "function internal(xs:number[], ys:number[]){if(ys[0]===7)return 1;return 2}",
    "export function entry(xs:number[],ys:number[]){calls++;if(calls>1)return 0;xs[0]=7;return internal(xs,ys)}",
  ].join("\n")
  const xs = [4]
  const cases = [
    [xs, xs],
    [xs, [4]],
  ].map((args) => ({ file: path, exportName: "entry", args }))
  const r = await replayBranchInputs([{ path, code }], cases)
  expect(xs).toEqual([4])
  expect(r.map((t) => t.reached.map((b) => [b.location, b.arm]))).toEqual([
    [
      ["entry.ts:3", "else"],
      ["entry.ts:2", "then"],
    ],
    [
      ["entry.ts:3", "else"],
      ["entry.ts:2", "else"],
    ],
  ])
  expect(r.every((t) => !t.truncated && !t.incomplete.length)).toBe(true)
})

test("concrete code-unit loops exhibit both decisions and preserve the unbounded source check", async () => {
  const path = "reader.ts"
  const code = [
    "export default function read(s:string){",
    "let pos=0;while(s.charCodeAt(pos)===48)pos++",
    "if(s.charCodeAt(pos)===69){",
    "if(s.charCodeAt(pos+1)===43)return 2;return 1}",
    "return 0}",
  ].join("\n")
  const cases = ["00", "0E", "0E+"].map((s) => ({ file: path, exportName: "default", args: [s] }))
  const traces = await replayBranchInputs([{ path, code }], cases)
  expect(traces.map((t) => t.reached.map((b) => b.arm))).toEqual([["else"], ["then", "else"], ["then", "then"]])
  const r = await runAutoProofs([{ path, code }], { enabledRuleIds: new Set([dead]) })
  expect(r.findings.filter((f) => f.severity === "error")).toEqual([])
})

test("branch traces lower const enum selections and non-stateful regexp tests", async () => {
  const path = "scanner.ts"
  const code = [
    "const enum Kind { Space=1, Word }",
    "export function scan(input:string){",
    "const k=/\\s/.test(input) ? Kind.Space : Kind.Word",
    "if(k===2)return input;return undefined}",
    "export function shadow(Kind:{Word:number}){if(Kind.Word===2)return 2;return 0}",
    "export function stateful(input:string){const matcher=/a/g;matcher.test(input);if(matcher.test(input))return 1;return 0}",
  ].join("\n")
  const traces = await replayBranchInputs(
    [{ path, code }],
    [
      { file: path, exportName: "scan", args: ["a"] },
      { file: path, exportName: "scan", args: ["a b"] },
      { file: path, exportName: "shadow", args: [{ Word: 3 }] },
      { file: path, exportName: "stateful", args: ["a"] },
    ]
  )
  expect(traces.map((t) => t.reached.filter((p) => p.location !== "scanner.ts:3").map((p) => p.arm))).toEqual([["then"], ["else"], ["else"], []])
  expect(traces[3]?.incomplete.length).toBeGreaterThan(0)
})
