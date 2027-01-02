import { test, expect } from "bun:test"
import { verifyReactComponent, verifyReactEffectScenario } from "../src/verify/react"
import { createDataflowProgram } from "../src/verify/ts-dataflow"
import ts from "typescript"

const retry = `import {useEffect as after,useState as slot} from "react"
import {useSnapshot as read} from "./store"
export function Work(){
 const entry=read()
 const [stage,setStage]=slot("start")
 after(()=>{
   if(entry.busy) return
   if(stage==="start"){setStage("active");return}
   if(stage==="active" && entry.error){setStage("idle");return}
   if(stage==="idle" && entry.phase==="pending")setStage("active")
 },[stage,entry])
 return <strong>{stage}</strong>
}`

const transaction = `import React from "react"
import {useMutation as start} from "@tanstack/react-query"
import {createJob as configure, useAlerts as alerts, useStatus, Submit} from "services"
export function Worker(){
 const [panel,present]=React.useState(null)
 const [counter,tick]=React.useState(0)
 const {open}=alerts()
 const {data:state}=useStatus()
 React.useEffect(()=>{
   if(!state || !panel)return
   if(state.stage==="waiting"){
     tick(c=>c+1)
     panel.update(counter)
   }
 },[state,panel,counter])
 const action=start(configure({onSuccess:reply=>{
   if(reply.stage==="waiting"){
     const view=open()
     present(view)
   }
 }}))
 return <Submit onClick={()=>action.mutate()}/>
}`

const settings = { enabledRuleIds: new Set(["react/effect-termination"]) }
test("ordinary analysis discovers and replays the triggering request and ordered writes", async () => {
  const found = await verifyReactComponent(transaction, settings)
  expect(found.termination).toMatchObject({ status: "fail", depth: 53, cycle: ["counter"] })
  const hit = found.findings.find((f) => f.code === "effect-infinite-loop")
  expect(hit).toMatchObject({ severity: "error", level: "bounded-model-checked", line: 12, component: "Worker" })
  expect(hit?.counterexample).toContain("onSuccess")
  expect(hit?.counterexample).toContain("waiting")
  expect(found.effectScenarios).toHaveLength(1)
  const [replay] = found.effectScenarios!
  expect(replay?.event).toEqual({ element: "Submit", prop: "onClick" })
  const failed = await verifyReactEffectScenario(transaction, replay!)
  expect(failed.termination).toEqual(found.termination)
  const fixed = transaction.replace("[state,panel,counter]", "[state,panel]")
  const success = await verifyReactEffectScenario(fixed, replay!)
  expect(success.termination).toMatchObject({ status: "proved", reason: "fixed-point" })
  expect((await verifyReactComponent(fixed, settings)).findings.some((f) => f.code === "effect-infinite-loop")).toBe(false)
  const disabled = transaction.replace("<Submit ", "<Submit disabled ")
  expect((await verifyReactComponent(disabled, settings)).findings.some((f) => f.code === "effect-infinite-loop")).toBe(false)
})
test("states reached only through an external provider have explicit assumptions and a checked control", async () => {
  const failure = await verifyReactComponent(retry, settings)
  expect(failure.termination).toMatchObject({ status: "fail", depth: 53, cycle: ["stage"] })
  expect(failure.findings).toContainEqual(expect.objectContaining({ code: "effect-infinite-loop", line: 10, component: "Work" }))
  const scenario = failure.effectScenarios![0]!
  expect(scenario.imports.some((i) => i.name === "useSnapshot" && i.from === "./store")).toBe(true)
  const fixed = retry.replace('stage==="idle" &&', 'stage==="idle" && !entry.error &&')
  expect((await verifyReactEffectScenario(fixed, scenario)).termination).toMatchObject({ status: "proved", reason: "fixed-point" })
})
test("a resolved implementation, cancelled work or disabled rule cannot gain a synthetic provider witness", async () => {
  const fileName = "app.tsx"
  const program = createDataflowProgram(ts, [
    { path: fileName, code: retry },
    { path: "store.ts", code: 'export function useSnapshot(){return {error:false,phase:"done",busy:false}}' },
  ])
  const controller = new AbortController()
  controller.abort()
  for (const opts of [{ ...settings, fileName, program }, { ...settings, signal: controller.signal }, { enabledRuleIds: new Set(["react/hook-order"]) }, { maxStateCells: 1 }]) {
    const result = await verifyReactComponent(retry, opts)
    expect(result.effectScenarios?.length ?? 0).toBe(0)
    expect(result.termination.status).not.toBe("fail")
  }
})
