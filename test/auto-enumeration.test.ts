import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const analyze = async (...lines: string[]) => {
  const r = await runAutoProofs([{ path: "iterate.ts", code: lines.join("\n") }])
  const at = (n: number) => "iterate.ts:" + n
  return {
    findings: r.findings.filter((f) => f.severity === "error").map((f) => [f.location, f.code]),
    proved: (n: number, rule: string) => r.proved.filter((p) => p.subject === at(n) && p.ruleId === rule),
    all: r,
  }
}
const loop = "ts/non-termination",
  div = "ts/div-by-zero",
  bounds = "ts/bounds-out-of-range"

describe("source-derived enumeration and joins", () => {
  test("computed keys evaluate before values, copied and overridden fields keep source order", async () => {
    const { findings, proved } = await analyze(
      "export function effect(){let n=1;const o={[n--]:n};return 1/o[1]}",
      "export function bad(k:string){const o={x:1,[k]:0};return 1/o.x}",
      "export function ok(k:string){const o={[k]:0,x:4};return 1/o.x}",
      "export function spread(x:object){const o={...x,n:2};return 1/o.n}",
      "export function get(){let i=2;const o={get n(){return --i}};return 1/o.n+1/o.n}",
      "export function key(k:string){const o={[k]:0};return 1/o[k]}"
    )
    expect(findings).toEqual([
      ["iterate.ts:1", div],
      ["iterate.ts:2", div],
      ["iterate.ts:5", div],
      ["iterate.ts:6", div],
    ])
    for (const n of [3, 4, 5]) expect(proved(n, div)).toHaveLength(1)
  })
  test("Object snapshots, for-in, and array.entries provide finite cursors and fresh tuple slots", async () => {
    const { findings, proved } = await analyze(
      "export function all(o:Record<string,number>){for(const k of Object.keys(o))console.log(k)}",
      "export function pairs(o:Record<string,number>){for(const pair of Object.entries(o))console.log(pair[1])}",
      "export function keys(o:Record<string,number>){for(const k in o)console.log(k)}",
      "export function ordered(){let i=0; for(const [k,v] of Object.entries({b:2,0:1})){if(++i===1)return 1/(v-1)}}",
      "export function indexes(xs:number[]){for(const [i,n] of xs.entries())console.log(xs[i],n)}"
    )
    expect(findings).toEqual([["iterate.ts:4", div]])
    for (const n of [1, 2, 3, 4, 5]) expect(proved(n, loop)).toHaveLength(1)
    expect(proved(2, bounds)).toHaveLength(1)
    expect(proved(5, bounds)).toHaveLength(1)
  }, 20000)
  test("native string iteration visits code points and Map and Set iterators observe invalidations", async () => {
    const { findings, proved } = await analyze(
      "export function points(){for(const ch of '🦊')return 1/(ch.length-2)}",
      "export function map(){for(const [k,n] of new Map([['a',2],['b',0]]))console.log(1/n)}",
      "export function set(){for(const n of new Set([1,2,2]))console.log(1/(n-2))}",
      "export function changed(){const s=new Set([1]);for(const n of s){s.delete(n);s.add(n)}}"
    )
    expect(findings).toEqual([
      ["iterate.ts:1", div],
      ["iterate.ts:2", div],
      ["iterate.ts:3", div],
    ])
    for (const n of [1, 2, 3]) expect(proved(n, loop)).toHaveLength(1)
    expect(proved(4, loop)).toHaveLength(0)
  })
  test("mutually exclusive arms merge without discarding a later feasible witness", async () => {
    const body = Array.from({ length: 9 }, (_, i) => "if(b" + i + ")x+=" + 2 ** i).join(";")
    const args = Array.from({ length: 9 }, (_, i) => "b" + i + ":boolean").join(",")
    const { findings, proved } = await analyze(
      "export function bad(" + args + "){let x=0;" + body + ";return 1/(x-199)}",
      "export function ok(" + args + "){let x=0;" + body + ";return 1/(x+1)}"
    )
    expect(findings).toEqual([["iterate.ts:1", div]])
    expect(proved(2, div)).toHaveLength(1)
  }, 20000)
})

test("later visits and merged exits do not establish global unreachability", async () => {
  const branches = Array.from({ length: 8 }, (_, i) => "if(flags[" + i + "]) o.x=" + i).join(";")
  const r = await runAutoProofs([
    {
      path: "visits.ts",
      code: [
        "export function skip(){for(let i=0;i<2;i++){if(i===0)continue;const v=1/(i-1);console.log(v)}}",
        "export function fanout(flags:readonly [boolean,boolean,boolean,boolean,boolean,boolean,boolean,boolean]){const o={x:22};" + branches + ";return 1/2}",
        "export function maybe(x:unknown){if(typeof x==='object')return; if(typeof x!=='object')return;return 'impossible'}",
      ].join("\n"),
    },
  ])
  expect(r.findings.filter((f) => f.severity === "error").map((f) => [f.location, f.code])).toEqual([
    ["visits.ts:1", div],
    ["visits.ts:3", "ts/unreachable-or-assertion-fail"],
  ])
  expect(r.proved.some((p) => p.subject === "visits.ts:2" && p.ruleId === div)).toBe(true)
  expect(r.findings.some((f) => f.message.includes("bound exhausted"))).toBe(false)
}, 15000)
