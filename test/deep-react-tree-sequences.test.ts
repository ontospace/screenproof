import { expect, test } from "bun:test"
import { verifyBailoutContracts } from "../src/verify/deep/react-tree/bailout-contracts"
const bailout = "react-reducer-inplace-mutation-bailout"
const reduce = async (program: string) =>
  verifyBailoutContracts([
    {
      path: "flow.tsx",
      code: `
 import {useReducer} from "react"
 let turns=0
 const reducer=(state:{n:number},next:boolean)=>{${program}}
 export function Panel(){ const [s]=useReducer(reducer,{n:0});return <p>{s.n}</p> }
`,
    },
  ])
test("a captured counter can advance while reducer state keeps its identity", async () => {
  const result = await reduce("turns++; if(turns===4) state.n++; return state")
  expect(result.findings).toContainEqual(expect.objectContaining({ code: bailout, level: "smt-proved", counterexample: expect.stringContaining("Action 4") }))
  expect(result.receipts).toContainEqual(expect.objectContaining({ engine: "bayleaf", ruleId: "deep/react/" + bailout }))
}, 30000)
test("ordered writes restore a field but creating an own undefined field changes shape", async () => {
  const restored = await reduce("const old=state.n; state.n++; state.n=old; return state")
  expect(restored.findings).toEqual([])
  expect(restored.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + bailout, level: "smt-proved" }))
  const added = await reduce("state.extra=undefined; return state")
  expect(added.findings).toContainEqual(expect.objectContaining({ code: bailout, level: "smt-proved", counterexample: expect.stringContaining("absent") }))
}, 30000)
test("the action value must reach both a same-reference result and an observable change", async () => {
  const result = await reduce("if(next) {state.n++;return {...state}} return state")
  expect(result.findings.filter((f) => f.code === bailout && f.severity === "error")).toEqual([])
  const failed = await reduce("if(next){state.n++;return {...state}} if(state.n===3)state.n++; return state")
  expect(failed.findings).toContainEqual(expect.objectContaining({ code: bailout, counterexample: expect.stringContaining("Action 4") }))
}, 30000)

import { verifySyncStore } from "../src/verify/deep/react-tree/store-runtime"
const silent = "react-sync-store-silent-mutation"
const leak = "react-sync-store-subscribe-leak"
const store = async (change: string, subscribe = "listeners.add(cb); return ()=>listeners.delete(cb)", read = "()=>count") =>
  verifySyncStore([
    {
      path: "store.tsx",
      code: `
 import {useSyncExternalStore} from "react"
 let count=0
 const listeners=new Set<()=>void>()
 const send=()=>{ for(const cb of listeners)cb() }
 const subscribe=(cb:()=>void)=>{${subscribe}}
 export function change(){${change}}
 export function Panel(){useSyncExternalStore(subscribe,${read}); return null}
`,
    },
  ])
test("a silent restore must be checked against the listener's most recent observation", async () => {
  const before = await store("count=1;send();count=0")
  expect(before.findings).toContainEqual(expect.objectContaining({ code: silent, level: "smt-proved", counterexample: expect.stringContaining("from 1 to 0") }))
  const after = await store("count=1;send();count=2;count=1")
  expect(after.findings).toEqual([])
  expect(after.receipts).toContainEqual(expect.objectContaining({ engine: "bayleaf", ruleId: "deep/react/" + silent }))
  const changed = await store("count=1;send();count=3", undefined, "()=>count%2")
  expect(changed.findings).toEqual([])
}, 20000)
test("no-op snapshots and a temporary collection cannot produce a listener leak", async () => {
  const result = await store("count=0", "const local=new Set(); local.add(cb); return ()=>{}")
  expect(result.findings).toEqual([])
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + leak }))
  const bad = await store("count=0", "return 1")
  expect(bad.findings).toContainEqual(expect.objectContaining({ code: leak, level: "smt-proved", counterexample: expect.stringContaining("not callable") }))
}, 20000)
test("a fresh wrapper cannot explain away a repeatable scalar delta", async () => {
  const result = await store("count++", undefined, "()=>({count})")
  expect(result.findings).toContainEqual(
    expect.objectContaining({ code: silent, severity: "error", level: "smt-proved", counterexample: expect.stringContaining('snapshot["count"] changes from 0 to 1') })
  )
  expect(result.findings).toContainEqual(expect.objectContaining({ code: "react-sync-store-unstable-snapshot", level: "smt-proved", severity: "error" }))
}, 20000)

test("new identities alone cannot incriminate a writer and mutable payloads retain the prior observation", async () => {
  const fixed = await store("count++", undefined, "()=>{ void count; return {label:'fixed'} }")
  expect(fixed.findings.some((f) => f.code === silent && f.severity === "error")).toBe(false)
  expect(fixed.proved.some((f) => f.ruleId === "deep/react/" + silent)).toBe(false)
  const restored = await store("count++;send();count++", undefined, "()=>({stats:[count]})")
  expect(restored.findings).toContainEqual(
    expect.objectContaining({ code: silent, severity: "error", counterexample: expect.stringContaining('snapshot["stats"]["0"] changes from 1 to 2') })
  )
  const impure = await store("count++", undefined, "()=>({count:count++})")
  expect(impure.findings.some((f) => f.code === silent && f.severity === "error")).toBe(false)
  const mutable = await verifySyncStore([
    {
      path: "mutable.tsx",
      code: `
 import {useSyncExternalStore} from "react"
 const box={inner:{n:0}}, listeners=new Set<()=>void>()
 const subscribe=(cb:()=>void)=>{listeners.add(cb);return ()=>listeners.delete(cb)}
 export function change(){box.inner.n++}
 export function Panel(){return <p>{useSyncExternalStore(subscribe,()=>box).inner.n}</p>}
 `,
    },
  ])
  expect(mutable.findings).toContainEqual(
    expect.objectContaining({ code: silent, severity: "error", counterexample: expect.stringContaining('snapshot["inner"]["n"] changes from 0 to 1') })
  )
}, 30000)
