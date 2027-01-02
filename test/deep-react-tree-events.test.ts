import { test, expect } from "bun:test"
import { verifyReconcileHydration, verifySyncStore, verifyBailoutContracts } from "../src/verify/deep/react-tree"

const flush = "react-flush-sync-reentry"
const silent = "react-sync-store-silent-mutation"
test("a nested event flush is idle, but a nested layout flush is reentrant", async () => {
  const render = async (body: string) =>
    verifyReconcileHydration([
      {
        path: "events.tsx",
        code: `
 import {flushSync as flush} from "react-dom"
 import {useLayoutEffect} from "react"
 export function Action(){${body}}`,
      },
    ])
  const good = await render("return <button onClick={()=>flush(()=>flush(()=>{}))} />")
  expect(good.findings.filter((f) => f.code === flush)).toEqual([])
  expect(good.proved.filter((p) => p.ruleId === "deep/react/" + flush)).toHaveLength(2)
  expect(good.receipts).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + flush, engine: "bayleaf", projection: "holds" }))
  const bad = await render("useLayoutEffect(()=>{flush(()=>flush(()=>{}))},[]);return <main />")
  expect(bad.findings.filter((f) => f.code === flush && f.severity === "error")).toHaveLength(2)
  expect(bad.receipts).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + flush, engine: "bayleaf", projection: "violated" }))
}, 20000)

test("DOM registration, disabled state, aliases, event type and dispatch guards all constrain a writer", async () => {
  const read = async (markup: string) =>
    verifySyncStore([
      {
        path: "events.tsx",
        code: `
 import {useSyncExternalStore} from "react"
 let x=0
 const listeners=new Set<()=>void>()
 const subscribe=(cb:()=>void)=>{listeners.add(cb);return ()=>listeners.delete(cb)}
 export function Screen({pending}:{pending:boolean}){
  const snapshot=useSyncExternalStore(subscribe,()=>x)
  const change=()=>{x++}
  return <section>{snapshot}${markup}</section>
 }`,
      },
    ])
  const quiet = await read(`<button disabled onClick={change} onClickCapture={change} /><div onBespoke={change}/>
   <button disabled={pending} onMouseDown={()=>{if(pending)change()}}/>
   <button onDoubleClick={e=>{if(e.type==='click')change()}}/>`)
  expect(quiet.findings.filter((f) => f.code === silent)).toEqual([])
  for (const markup of [
    "<button disabled onFocus={change}/>",
    "<button disabled={pending} onClick={()=>{if(!pending)change()}}/>",
    '<button onDoubleClick={e=>{if(e.type==="dblclick")change()}}/>',
    '<input type="checkbox" onChange={e=>{if(e.target===e.currentTarget && e.target.value==="on")change()}}/>',
  ]) {
    const actual = await read(markup)
    expect(actual.findings, markup).toContainEqual(expect.objectContaining({ code: silent, severity: "error", level: "smt-proved" }))
  }
}, 30000)

test("an inductive shape may contain aliased records and cycles, but a changing hidden cell defeats induction", async () => {
  const probe = async (reduce: string) =>
    verifyBailoutContracts([
      {
        path: "graph.tsx",
        code: `
 import {useReducer} from "react"
 let turns=0
 const initial={n:0}
 export function Screen(){
   const [state]=useReducer((s,a:boolean)=>{${reduce}}, {left:initial,right:initial})
   return <p>{state.left.n}</p>
 }`,
      },
    ])
  const good = await probe("const v={n:s.right.n+1};return a?{left:v,right:v}:s")
  expect(good.proved).toContainEqual(expect.objectContaining({ detail: expect.stringContaining("Induction over arbitrary action prefixes") }))
  const bad = await probe("turns++;if(turns===5)s.right.n++;return s")
  expect(bad.findings).toContainEqual(expect.objectContaining({ severity: "error", counterexample: expect.stringContaining("Action 5") }))
}, 30000)

import { verifyCommitOrder } from "../src/verify/deep/react-tree"
test("attachment order covers both host refs and imperative factories", async () => {
  const code = "commit-order-layout-reads-unattached-ref"
  const probe = async (content: string) =>
    verifyCommitOrder([
      {
        path: "attachment.tsx",
        code: `
 import {useImperativeHandle,useLayoutEffect,useRef} from "react"
 function Reader({slot,ref}){
  useImperativeHandle(ref,()=>({current:slot.current}),[])
  useLayoutEffect(()=>{void slot.current},[])
  return null
 }
 export function App(){
  const slot=useRef(null), api=useRef(null)
  return <main>${content}</main>
 }`,
      },
    ])
  const off = await probe("<Reader slot={slot} ref={api}/><div ref={slot}/>")
  expect(off.findings.filter((f) => f.code === code && f.level === "smt-proved")).toHaveLength(2)
  expect(off.findings).toContainEqual(expect.objectContaining({ code, counterexample: expect.stringContaining("Reader.useImperativeHandle") }))
  const ok = await probe("<div ref={slot}/><Reader slot={slot} ref={api}/>")
  expect(ok.findings.filter((f) => f.code === code)).toEqual([])
  expect(ok.proved.filter((f) => f.ruleId === "deep/react/" + code && f.level === "smt-proved")).toHaveLength(2)
}, 20000)

test("native drag dispatch follows the captured snapshot cell and exact consumer identity", async () => {
  const ruleId = "deep/react/" + silent
  const run = (notify: string, property = "types", name = "dragged") =>
    verifySyncStore(
      [
        {
          path: "Drag.tsx",
          code: `
import { useSyncExternalStore as watch } from "react"
let ${name} = false
const listeners = new Set<() => void>()
const onDrag = (event: DragEvent) => {
  if (!Array.from(event.dataTransfer?.${property} ?? []).includes("Files")) return
  ${name} = true
  window.removeEventListener("dragenter", onDrag)
  ${notify}
}
function subscribe(listener: () => void) {
  if (!${name} && !listeners.size) window.addEventListener("dragenter", onDrag)
  listeners.add(listener)
  return () => {
    listeners.delete(listener)
    if (!listeners.size) window.removeEventListener("dragenter", onDrag)
  }
}
const read = () => ${name}
export function Screen() {
  const ${name} = watch(subscribe, read)
  return <span>{String(${name})}</span>
}
`,
        },
      ],
      { enabledRuleIds: new Set([ruleId]) }
    )

  const deliver = "const current = listeners; current.forEach((notify) => notify())"
  const good = await run(deliver, "types", "arrived")
  expect(good.proved).toContainEqual(
    expect.objectContaining({ ruleId, level: "smt-proved", subject: "Screen (Drag.tsx:21)", property: expect.stringContaining("One modeled native dispatch") })
  )
  expect(good.findings.filter((f) => f.code === silent)).toHaveLength(0)
  expect(good.receipts).toContainEqual(expect.objectContaining({ ruleId, engine: "bayleaf", projection: "holds" }))

  const bad = await run("new Set<() => void>().forEach((notify) => notify())")
  expect(bad.proved.filter((p) => p.ruleId === ruleId)).toHaveLength(0)
  expect(bad.findings).toContainEqual(
    expect.objectContaining({
      code: silent,
      component: "Screen",
      line: 21,
      level: "smt-proved",
      severity: "error",
      counterexample: expect.stringContaining("dragenter dataTransfer.types contains Files=true"),
    })
  )
  expect(bad.receipts).toContainEqual(expect.objectContaining({ ruleId, engine: "bayleaf", projection: "violated" }))

  const unresolved = await run(deliver, "files")
  expect(unresolved.proved.filter((p) => p.ruleId === ruleId)).toHaveLength(0)
  expect(unresolved.findings).toContainEqual(
    expect.objectContaining({ code: silent, severity: "inconclusive", message: expect.stringContaining("native drag event property files has no model") })
  )
}, 30000)
