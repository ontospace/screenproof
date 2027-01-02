import { expect, test } from "bun:test"
import { ReactProvider, verifyReactEffectScenario, type ReactEffectScenario } from "../src/verify/react"

const feed = `import {useEffect, useState} from "react"
import {useSnapshot as read} from "store"
export function Panel(){
 const snapshot=read()
 const [mode,setMode]=useState("loading")
 useEffect(()=>{
   if(snapshot.loading) return
   if(mode==="loading"){setMode("working");return}
   if(mode==="working" && snapshot.error){setMode("retry");return}
   if(mode==="retry" && snapshot.phase==="busy")setMode("working")
 },[mode,snapshot])
 return <div>{mode}</div>
}`
const input = (error: boolean) => ({
  name: "stable snapshot",
  component: "Panel",
  props: {},
  imports: [{ from: "store", name: "useSnapshot", value: new ReactProvider({ loading: false, error, phase: "busy" }) }],
})
test("proves or refutes effect settling under a named environment and the actual dependency list", async () => {
  const failed = await verifyReactEffectScenario(feed, input(true))
  expect(failed.termination).toMatchObject({ status: "fail", depth: 53, cycle: ["mode"] })
  expect(failed.findings).toContainEqual(expect.objectContaining({ line: 10, code: "effect-infinite-loop", severity: "error", level: "bounded-model-checked" }))
  const safe = await verifyReactEffectScenario(feed, input(false))
  expect(safe.termination).toMatchObject({ status: "proved", reason: "fixed-point" })
  const stopped = await verifyReactEffectScenario(feed.replace("[mode,snapshot]", "[snapshot]"), input(true))
  expect(stopped.termination).toMatchObject({ status: "proved", reason: "fixed-point" })
})

const action = `import {useEffect, useState} from "react"
import {useRequest,Command} from "api"
export function Panel(){
 const [active,start]=useState(false)
 const [n,setN]=useState(0)
 const request=useRequest({onResult:result=>{if(result.ok)start(true)}})
 useEffect(()=>{ if(active)setN(x=>x+1) },[active,n])
 return <Command onClick={()=>request.send()}/>
}`
const request: ReactEffectScenario = {
  name: "successful response",
  component: "Panel",
  props: {},
  event: { prop: "onClick", element: "Command" },
  imports: [
    {
      from: "api",
      name: "useRequest",
      value: new ReactProvider(
        { send: new ReactProvider(undefined, { deliver: { channel: "result", args: [{ ok: true }] } }) },
        { capture: { channel: "result", argument: 0, property: "onResult" } }
      ),
    },
  ],
}
test("a registered callback must be exposed, invoked and take the activating branch before the effect runs", async () => {
  const failed = await verifyReactEffectScenario(action, request)
  expect(failed.termination).toMatchObject({ status: "fail", depth: 53, cycle: ["n"] })
  expect(failed.findings[0]).toMatchObject({ line: 7, severity: "error" })
  const safe = await verifyReactEffectScenario(action.replace("if(active)", "if(active && n<17)"), request)
  expect(safe.termination).toMatchObject({ status: "proved", reason: "fixed-point" })
  const disabled = await verifyReactEffectScenario(action.replace("<Command ", "<Command disabled "), request)
  expect(disabled.termination.status).toBe("inconclusive")
  const noCallback = await verifyReactEffectScenario(action.replace("onResult:", "unused:"), request)
  expect(noCallback.termination.status).toBe("inconclusive")
  const shadowed = await verifyReactEffectScenario(
    action.replace("useRequest,", "useRequest as get,").replace("const request=", "const useRequest=()=>({send(){}});const request="),
    request
  )
  expect(shadowed.termination.status).toBe("proved")
})
