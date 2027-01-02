import { expect, test } from "bun:test"
import { verifyReactComponent } from "../src/verify/react"
import { runFormalVerifiers } from "../src/verify/formal-verifiers"

const rule = "react/async-unmount-race"
const path = "UserView.tsx"
const run = async (code: string) =>
  runFormalVerifiers({
    project: { rootDir: ".", files: [path], readFile: () => code },
    enabledRuleIds: new Set([rule]),
    skipSmt: true,
  })
const model = async (source: string) => verifyReactComponent(source, { fileName: path, enabledRuleIds: new Set([rule]), skipSmt: true })
const sample = (handler: string, dispose = "", deps = "id") => `import { useState, useRef, useEffect } from "react"
export function View({id}:{id:string}){
 const [state,show]=useState("")
 const called=useRef(false)
 useEffect(()=>{
   let valid=true
   ${handler}
   return ()=>{${dispose}}
 },[${deps}])
 return <p>{state}</p>
}`
test("a new prop commits first, then the previous request changes its live slot", async () => {
  const source = sample('fetch("/"+id).then(()=>show(id))')
  const report = await run(source)
  const errors = report.findings.filter((f) => f.code === rule)
  expect(errors, JSON.stringify(report)).toMatchObject([
    {
      severity: "error",
      code: rule,
      location: path + ":7",
      level: "bounded-model-checked",
      counterexample: expect.stringMatching(/newer request.*finishes first.*older request.*finishes last.*show\(id\)/),
    },
  ])
  expect(report.proved.some((p) => p.ruleId === rule && p.subject === path)).toBe(false)
})
test("an abandoned instance cannot render, even if the request finishes", async () => {
  const source = sample('if(called.current)return; called.current=true; fetch("/"+id).then(()=>show(id))')
  const report = await run(source)
  expect(report.findings.filter((f) => f.code === rule)).toEqual([])
  expect(report.proved, JSON.stringify(report)).toContainEqual(
    expect.objectContaining({ ruleId: rule, subject: path + ":7", property: expect.stringContaining("after unmount"), detail: expect.stringContaining("unmount -> then resumes") })
  )
})
test("an equal write and a cancelled request cannot overwrite a newer value", async () => {
  for (const source of [sample('fetch("/"+id).then(()=>show("finished"))'), sample('fetch("/"+id).then(()=>{if(valid)show(id)})', "valid=false")]) {
    const report = await model(source)
    expect(report.findings.filter((f) => f.code === "async-unmount-race" && f.severity === "error")).toEqual([])
    expect(report.checked, JSON.stringify(report)).toContainEqual(expect.objectContaining({ ruleId: rule, level: "bounded-model-checked" }))
  }
})
test("an immediate microtask has no second external request to overtake it", async () => {
  const report = await model(sample("Promise.resolve(id).then(()=>show(id))"))
  expect(report.findings.filter((f) => f.code === "async-unmount-race" && f.severity === "error")).toEqual([])
  expect(report.checked).toContainEqual(expect.objectContaining({ ruleId: rule, count: 1, level: "static-ir-proved" }))
})

test("two callers of an opaque operation do not establish independent results", async () => {
  const report = await run(sample('load("is-created").then((value)=>show(!value))'))
  expect(report.findings.filter((f) => f.code === rule)).toEqual([])
  expect(report.trustBoundary).toContainEqual(expect.objectContaining({ reason: expect.stringContaining("provider model") }))
  expect(report.proved.some((p) => p.ruleId === rule && p.subject === path)).toBe(false)
})
test("a request body returned from a promise handler is consumed before the response update", async () => {
  const report = await run(sample('fetch("/"+id).then(r=>r.json()).then(d=>show(d.name))'))
  expect(
    report.findings.filter((f) => f.code === rule),
    JSON.stringify(report)
  ).toMatchObject([{ severity: "error", location: path + ":7", counterexample: expect.stringContaining("show(d.name)") }])
})
