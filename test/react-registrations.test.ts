import { expect, test } from "bun:test"
import { verifyReactComponent } from "../src/verify/react"

const check = async (source: string) => verifyReactComponent(source, { fileName: "Subscriptions.tsx", skipSmt: true })
const listeners = (change: string, remove: string) => `
import {useEffect} from "react"
export function Widget({capture}:{capture:boolean}) {
  useEffect(()=>{
    const listen=()=>{}
    const options={capture}
    window.addEventListener("scroll",listen,options)
    ${change}
    return ()=>window.removeEventListener("scroll",listen,${remove})
  },[capture])
  return null
}`

test("registration snapshots the capture value and teardown compares the current value", async () => {
  const shared = await check(listeners("", "options"))
  const equal = await check(listeners("", "{capture}"))
  for (const result of [shared, equal]) {
    expect(result.findings.filter((f) => f.code === "strictmode-resource-leak")).toEqual([])
    expect(result.checked.find((c) => c.ruleId === "react/strict-mode-idempotency")).toMatchObject({ level: "static-ir-proved", count: 1 })
  }
  const changed = await check(listeners("options.capture=!capture", "options"))
  const different = await check(listeners("", "false"))
  expect(changed.findings.some((f) => f.code === "strictmode-resource-leak")).toBe(true)
  expect(different.findings.find((f) => f.code === "strictmode-resource-leak")?.counterexample).toContain("capture=true")
})

test("the React Native BackHandler import returns a removable subscription", async () => {
  const fixture = (cleanup: string) => `import {BackHandler as Back} from "react-native"
 import {useEffect} from "react"
 export function Widget(){
  useEffect(()=>{
   const sub=Back.addEventListener("hardwareBackPress",()=>false)
   ${cleanup}
  },[])
  return null
 }`
  const ok = await check(fixture("return ()=>sub.remove()"))
  expect(ok.findings.filter((f) => f.code === "strictmode-resource-leak")).toEqual([])
  expect(ok.checked.find((c) => c.ruleId === "react/strict-mode-idempotency")?.count).toBe(1)
  const bad = await check(fixture(""))
  expect(bad.findings.find((f) => f.code === "strictmode-resource-leak")?.message).toContain("addEventListener")
})
