import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
const run = async (...lines: string[]) => {
  const { findings, proved } = await runAutoProofs([{ path: "api.ts", code: lines.join("\n") }])
  return {
    findings,
    proved,
    faults: findings.filter((f) => f.severity === "error").map((f) => [f.location, f.code]),
    claims: proved.map((p) => [p.subject, p.ruleId]),
  }
}
const bounds = "ts/bounds-out-of-range",
  div = "ts/div-by-zero",
  dead = "ts/unreachable-or-assertion-fail",
  loop = "ts/non-termination"

describe("input domains and runtime validation", () => {
  test("tuple arity survives alias, nesting and iteration, with optional and rest edges", async () => {
    const { claims, faults } = await run(
      "type Pair=[string,string]; export function map(pairs:Pair[],rev?:boolean){for(const pair of pairs) { const v=pair[rev?1:0]; if(v)return v }}",
      "export function bad(p:readonly [number,number]){return p[2]}",
      "export function opt(p:[string,number?]){return p[1]}",
      "export function tail(p:[number,...string[]]){return p[0]}",
      "export function exact(p:[1,0]){return 1/p[0]}",
      "export function zero(p:[1,0]){return 1/p[1]}"
    )
    expect(faults).toEqual([
      ["api.ts:2", bounds],
      ["api.ts:3", bounds],
      ["api.ts:6", div],
    ])
    for (const n of [1, 4, 5, 6]) expect(claims).toContainEqual(["api.ts:" + n, bounds])
    expect(claims).toContainEqual(["api.ts:5", div])
  })
  test("an external object may be the last member removed from a collection", async () => {
    const { findings } = await run(
      "type O={id:string}; export function remove(xs:O[], x:O){const i=xs.indexOf(x);if(i!==-1){xs.splice(i,1);if(!xs.length)return 1/0}}",
      "export function independent(xs:O[]){const o={id:'z'};if(xs.indexOf(o)>=0)return 1/0}"
    )
    expect(findings.filter((f) => f.severity === "error")).toEqual([
      expect.objectContaining({ location: "api.ts:1", code: div, counterexample: expect.stringContaining("xs.length = 1") }),
      expect.objectContaining({ location: "api.ts:2", code: dead }),
    ])
  }, 15000)
  test("runtime checks at a JS boundary are reachable even when type-correct callers cannot trigger them", async () => {
    const { faults } = await run(
      "export class Options{constructor(options?:{code?:string}){if(options===null)throw new TypeError();if(options?.code!==undefined&&typeof options.code!=='string')throw new TypeError()}}",
      "export const check=(n:number)=>{if(typeof n!=='number')return; if(n==null)throw new Error(); if(n>10&&n<3)return 0;return n}",
      "export const validate=(a:'red'|'blue')=>{if(a!=='red'&&a!=='blue')throw new Error();if(a==='red'&&a==='blue')throw new Error()}",
      "export function contradicted(b:boolean){if(b)return 1;if(!b)return 2;return 3}"
    )
    expect(faults).toEqual([
      ["api.ts:2", dead],
      ["api.ts:2", dead],
      ["api.ts:3", dead],
      ["api.ts:4", dead],
    ])
  })
  test("erased zero annotations admit both IEEE signs, and independent string selections preserve their guards", async () => {
    const { faults } = await run(
      "export function zero(n:0){return 1/(Object.is(n,-0)?0:1)}",
      "export function split(a:boolean,b:boolean){const x=a?'y':'n'; const y=b?'y':'n';return 1/(x===y?1:0)}",
      "export function same(a:'one'|'two'){return 1/(a==='xx'?0:1)}"
    )
    expect(faults).toEqual([
      ["api.ts:1", div],
      ["api.ts:2", div],
    ])
  })
  test("a later caller of a local function cannot be dropped by finite unfolding", async () => {
    const { claims, faults } = await run(
      "export function factory(){function go(k:number):number{return k>0?go(k===3?k:k-1):0}go(1);return ()=>go(3)}",
      "export function finite(){function go(k:number):number{return k>0?go(k-1):0}go(1);return ()=>go(3)}",
      "export function division(){function go(k:number):number{return 1/k}go(1);return ()=>go(0)}"
    )
    expect(faults).toEqual([
      ["api.ts:1", loop],
      ["api.ts:3", div],
    ])
    expect(claims).toContainEqual(["api.ts:2", loop])
    expect(claims).not.toContainEqual(["api.ts:1", loop])
    expect(claims).not.toContainEqual(["api.ts:3", div])
  })
})
