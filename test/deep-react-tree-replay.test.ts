import { describe, expect, test } from "bun:test"
import { verifyConcurrent } from "../src/verify/deep/react-tree/concurrent"
import { verifyTransitionsSuspense } from "../src/verify/deep/react-tree/transitions-suspense"
import { decideKernel } from "../src/verify/kernel-decision"
const policy = "react-action-unhandled-failure"
const action = "deep/react/" + policy
const read = "deep/react/concurrent-use-promise-livelock"
const reorder = "deep/react/concurrent-optimistic-rollback-clobber"

const source = (code: string) => [{ path: "app.tsx", code }]
const submit = async (body: string) =>
  verifyTransitionsSuspense(
    source(`
 import {useActionState} from "react"
 export function Form(){
   const [value,send]=useActionState(async()=>{
     try {const r=await fetch("/orders"); ${body} } catch { return "offline" }
   },"")
   return <form action={send}>{value}</form>
 }`)
  )

describe("React failure routing and typed optimistic actions", () => {
  test("proves the exact slot projection or its complement, independent of the choice of numbers", async () => {
    const verify = (ids: string) => decideKernel({ ruleId: read, kernelId: "react/TransitionsSuspense", proposition: "RetrySlot([4,2], " + ids + ", 1) == SameThenable" })
    const left = await verify("[8,2]"),
      right = await verify("[2,4]")
    expect(left.status).toBe("holds")
    expect(right.status).toBe("violated")
    if (left.status === "inconclusive" || right.status === "inconclusive") throw Error("Missing certificate")
    expect(left.receipt.queryDigest).not.toBe(right.receipt.queryDigest)
    expect(right.receipt.ruleId).toBe(read)
  })
  test("catch handles parse rejection only if the body read is awaited in the try", async () => {
    const direct = await submit("return r.json()")
    expect(direct.findings).toContainEqual(expect.objectContaining({ severity: "error", code: policy, counterexample: expect.stringContaining("invalid JSON") }))
    expect(direct.receipts).toContainEqual(expect.objectContaining({ ruleId: action, engine: "bayleaf" }))
    const awaited = await submit("return await r.json()")
    expect(awaited.findings).toEqual([])
    expect(awaited.proved).toContainEqual(expect.objectContaining({ ruleId: action }))
    const empty = new Response(null, { status: 204 })
    expect(await empty.text()).toBe("")
    await expect(empty.json()).rejects.toBeInstanceOf(SyntaxError)
    expect(empty.bodyUsed).toBe(false)
  }, 20000)
  test("a clone shares HTTP status and a null body cannot be disturbed", async () => {
    const report = await submit(`
    const twin=r.clone()
    if(twin.status===204){
      await r.text()
      if(r.bodyUsed||!r.ok)return Promise.reject("impossible")
    }
    if(!twin.ok&&r.status>=200&&r.status<300)return Promise.reject("impossible")
    return "ok"`)
    expect(report.findings).toEqual([])
    expect(report.proved).toContainEqual(expect.objectContaining({ ruleId: action, level: "smt-proved" }))
    expect(report.receipts).toContainEqual(expect.objectContaining({ ruleId: action, engine: "smt" }))
  }, 20000)
  test("an enclosing boundary handles the hook transition, while standalone failures go to the host", async () => {
    const check = async (which: string) =>
      verifyTransitionsSuspense(
        source(`
     import {startTransition,useTransition} from 'react'
     import {ErrorBoundary} from 'react-error-boundary'
     function Controls(){
       const [,inHook]=useTransition()
       return <button onClick={()=>${which}(()=>{throw new Error("offline")})}/>
     }
     export function App(){return <ErrorBoundary fallback={null}><Controls/></ErrorBoundary>}`)
      )
    const caught = await check("inHook"),
      escaped = await check("startTransition")
    expect(caught.findings).toEqual([])
    expect(caught.proved).toContainEqual(expect.objectContaining({ ruleId: action }))
    expect(escaped.findings).toContainEqual(expect.objectContaining({ code: policy, severity: "error", message: expect.stringContaining("standalone") }))
    expect(escaped.proved.some((p) => p.ruleId === action)).toBe(false)
  })
  test("a boundary below the hook does not own that hook's rejection", async () => {
    const bad = await verifyTransitionsSuspense(
      source(`
    import {useActionState} from "react"
    import {ErrorBoundary} from "react-error-boundary"
    export function Owner(){
      const [,act]=useActionState(async()=>{throw new Error("saving")},null)
      return <ErrorBoundary fallback={null}><form action={act}/></ErrorBoundary>
    }`)
    )
    expect(bad.findings).toContainEqual(expect.objectContaining({ code: policy, level: "smt-proved" }))
  })
  test("a rebase changes declared record fields at arbitrary indices, with no synthetic fields", async () => {
    const check = async (predicate: string) =>
      verifyConcurrent(
        source(`
    import {useOptimistic} from "react"
    type Parcel={tracking:string,status:string}
    export function Grid({data}:{data:Parcel[]}){
      const [shown]=useOptimistic(data,(rows:Parcel[],command:{position:7,tracking:string,label:string})=>
        rows.map((parcel,slot)=> ${predicate}?{...parcel,status:command.label}:parcel))
      return <div>{shown.length}</div>
    }`)
      )
    const bad = await check("command.position===slot")
    expect(bad.findings).toContainEqual(expect.objectContaining({ code: reorder.slice(11), severity: "error", counterexample: expect.stringContaining("position=7") }))
    const stable = await check("parcel.tracking===command.tracking")
    expect(stable.findings).toEqual([])
    expect(stable.proved).toContainEqual(expect.objectContaining({ ruleId: reorder, level: "smt-proved" }))
    const unmodeled = await check("rows[0].tracking===command.tracking")
    expect(unmodeled.proved).toHaveLength(0)
    expect(unmodeled.findings).toContainEqual(expect.objectContaining({ code: reorder.slice(11), severity: "inconclusive" }))
  }, 20000)
})

test("a retry reuses an imported loader's cached promise unless the module evicts it", async () => {
  const view = {
    path: "view.tsx",
    code: `import {use as wait} from "react"
      import {catalogue} from "./translations"
      export function Dictionary({keyName}:{keyName:string}) {
        const result=wait(catalogue(keyName))
        return <p>{result.title}</p>
      }`,
  }
  const files = (evict: string) => [
    view,
    {
      path: "translations.ts",
      code: `import {make} from "./factory"
      export const catalogue=make(k=>import("./text/"+k+".json"))`,
    },
    {
      path: "factory.ts",
      code: `export function make(fetchText) {
      const cache=new Map()
      return key => {
        let hit=cache.get(key)
        if (!hit) {
          hit=fetchText(key).then(x=>x.default)
          hit.catch(()=>cache.delete(key))
          cache.set(key,hit)
          ${evict}
        }
        return hit
      }
    }`,
    },
  ]
  const stable = await verifyConcurrent(files(""))
  expect(stable.proved).toContainEqual(expect.objectContaining({ ruleId: read, level: "smt-proved", subject: "Dictionary (view.tsx:4)" }))
  expect(stable.receipts).toContainEqual(expect.objectContaining({ ruleId: read, engine: "bayleaf", projection: "holds" }))
  const fresh = await verifyConcurrent(files("cache.delete(key)"))
  const hit = fresh.findings.find((f) => "deep/react/" + f.code === read)
  expect(hit).toMatchObject({ file: "view.tsx", line: 4, level: "smt-proved", severity: "error", component: "Dictionary" })
  expect(hit?.counterexample).toContain("slot 1")
  expect(fresh.receipts).toContainEqual(expect.objectContaining({ ruleId: read, engine: "bayleaf", projection: "violated" }))
  const missing = await verifyConcurrent([view])
  expect(missing.findings).toContainEqual(expect.objectContaining({ code: read.slice("deep/react/".length), severity: "inconclusive", level: "unverified", line: 4 }))
  expect(missing.proved.some((p) => p.ruleId === read)).toBe(false)
}, 30000)
