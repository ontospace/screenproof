import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const dead = "ts/unreachable-or-assertion-fail"
const div = "ts/div-by-zero"
const inspect = async (...lines: string[]) => runAutoProofs([{ path: "capture.ts", code: lines.join("\n") }], { enabledRuleIds: new Set([dead, div]) })

test("ambient bindings distinguish an absent global from an ordinary uninitialized cell", async () => {
  const r = await inspect(
    "declare const injected: number",
    "export function supplied(){if(typeof injected==='number')return 1/injected; return 1}",
    "export function absent(){if(typeof injected!=='undefined')return 1;return 1/0}",
    "export function guarded(){if(typeof injected==='undefined'||injected===0)return 1; return 1/injected}",
    "export function local(){let injected:number|undefined; if(typeof injected==='number')return 2;return 3}",
    "export function direct(){try{return injected}catch{return 1/0}}"
  )
  expect(r.findings.map((f) => [f.location, f.code, f.severity])).toEqual([
    ["capture.ts:2", div, "error"],
    ["capture.ts:3", div, "error"],
    ["capture.ts:5", dead, "error"],
    ["capture.ts:6", div, "error"],
  ])
  expect(r.proved).toContainEqual(expect.objectContaining({ ruleId: div, subject: "capture.ts:4" }))
})

test("escaped callback effects traverse captures, nested writers and suspension", async () => {
  const r = await inspect(
    "declare function install(callback:()=>void):void",
    "declare function later(callback:()=>void):void",
    "export async function run(){let pending=false; const queue=()=>later(()=>{pending=true}); install(()=>queue()); pending=false; await 0; if(pending)return 1;return 2}",
    "export async function scoped(){let pending=false; install(()=>{let pending=false; later(()=>{pending=true})}); pending=false;await 0;if(pending)return 1;return 2}",
    "export async function privateCell(){let pending=false;const unsent=()=>{pending=true};await 0;if(pending)return 1;return 2}",
    "export async function stored(){let n=3; const ref={bump:()=>{n=0}};install(()=>ref.bump());n=3;await 0;return 1/n}"
  )
  expect(r.findings.filter((f) => f.severity === "error").map((f) => [f.location, f.code])).toEqual([
    ["capture.ts:4", dead],
    ["capture.ts:5", dead],
  ])
  expect(r.proved.some((p) => p.subject === "capture.ts:6" && p.ruleId === div)).toBe(false)
})

test("opaque effects invalidate only reachable aliases, including objects retained from a prior call", async () => {
  const r = await inspect(
    "declare function accept(x:object):void; declare function tick():void",
    "export function privateStore(){const a=new Set([3]);accept({});return 1/a.size}",
    "export function direct(){const a=new Set([3]);accept(a);return 1/a.size}",
    "export function stored(){const a=new Set([3]);accept({child:a});a.clear();a.add(2);tick();return 1/a.size}",
    "export function through(holder:{inner:Set<number>}){const a=new Set([3]);holder.inner=a;tick();return 1/a.size}",
    "export function exposed(){const a=Object.freeze(new Set([3]));accept(a);return 1/a.size}"
  )
  expect(r.proved.filter((p) => p.ruleId === div).map((p) => p.subject)).toEqual(["capture.ts:2"])
  expect(r.findings.filter((p) => p.code === div).map((p) => [p.location, p.severity])).toEqual([3, 4, 5, 6].map((n) => ["capture.ts:" + n, "inconclusive"]))
})

test("an aliased structural data property takes precedence over an array method", async () => {
  const r = await inspect(
    "interface Matrix{values:Float64Array}",
    "export function head(a:number[], m:Matrix) {if (m.values.length === 0) return 1; return 1/m.values.length}",
    "export function head2(m:Matrix,a:readonly number[]){if(!m.values.length)return 1;return 1/m.values.length}"
  )
  expect(r.findings).toEqual([])
  expect(r.proved.filter((p) => p.ruleId === div).map((p) => p.subject)).toEqual(["capture.ts:2", "capture.ts:3"])
})

test("retained closures re-read captures on each call, including defaults and shorthand", async () => {
  const r = await inspect(
    "declare function install(callback:()=>unknown):void;declare function tick():void",
    "export function defaults(){let a=new Set([3]);install((x=a)=>x.clear());a=new Set([2]);tick();return 1/a.size}",
    "export function nested(){let a=new Set([3]);install(()=>({a}));a=new Set([2]);tick();return 1/a.size}",
    "export function scoped(){let a=new Set([3]);install(()=>{let a=new Set([4]);return {a}});tick();return 1/a.size}",
    "export function split(flag:boolean){const a=new Set([1]);if(flag)install(()=>a.clear());else {tick();return 1/a.size} tick();return 1/a.size}"
  )
  expect(r.findings.filter((p) => p.code === div).map((p) => [p.location, p.severity])).toEqual([2, 3, 5].map((n) => ["capture.ts:" + n, "inconclusive"]))
  expect(r.proved.filter((p) => p.ruleId === div).map((p) => p.subject)).toEqual(["capture.ts:4", "capture.ts:5"])
})
