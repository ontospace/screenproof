import { expect, test } from "bun:test"
import {
  parseReactResponseScenario,
  ReactProvider,
  stringifyReactResponseScenario,
  verifyReactComponent,
  verifyReactResponseScenario,
  type ReactResponseScenario,
} from "../src/verify/react"
import { createDataflowProgram } from "../src/verify/ts-dataflow"
import { loadTypeScript } from "../src/verify/ast-utils"
import { runFormalVerifiers } from "../src/verify/formal-verifiers"

const rule = "react/async-unmount-race"
const options = { fileName: "view.tsx", enabledRuleIds: new Set([rule]), skipSmt: true }
const view = (call = "load(id)", guard = "") => `import {useEffect,useState} from "react"
import {lookup as load} from "./api"
export function Detail({id}:{id:string}){
  const [name,show]=useState("")
  useEffect(()=>{
    let active=true
    ${call}.then(row=>{${guard}show(row.name)})
    return ()=>{active=false}
  },[id])
  return <p>{name}</p>
}`
test("a conditional witness carries its response table through the public replay API", async () => {
  const source = view()
  const report = await verifyReactComponent(source, options)
  const scenario = report.responseScenarios?.[0]
  expect(scenario, JSON.stringify(report)).toBeDefined()
  const finding = report.findings.find((f) => f.code === "async-unmount-race" && f.severity === "warning")
  expect(finding).toMatchObject({ line: 7, level: "bounded-model-checked", message: expect.stringContaining("independent external requests") })
  const payload = finding!.counterexample!.split("React response replay ")[1]!
  const parsed = parseReactResponseScenario(payload)
  expect(stringifyReactResponseScenario(parsed)).toBe(stringifyReactResponseScenario(scenario!))
  const yes = await verifyReactResponseScenario(source, parsed, options)
  expect(yes).toMatchObject({ status: "violation", findings: [{ line: 7 }] })
  const guarded = await verifyReactResponseScenario(view("load(id)", "if(active)"), parsed, options)
  expect(guarded).toMatchObject({ status: "checked", findings: [], traces: [expect.stringContaining("finishes last")] })
  expect(report.trustBoundary).toContainEqual(expect.objectContaining({ reason: expect.stringContaining("96 transitions") }))
})

test("the source rule surfaces assumptions separately from a detached update", async () => {
  const report = await runFormalVerifiers({ project: { rootDir: ".", files: [options.fileName], readFile: () => view() }, enabledRuleIds: options.enabledRuleIds, skipSmt: true })
  expect(
    report.findings.filter((f) => f.code === rule),
    JSON.stringify(report)
  ).toMatchObject([{ severity: "warning", location: "view.tsx:7", counterexample: expect.stringContaining("React response replay ") }])
  expect(report.proved.filter((p) => p.ruleId === rule && p.subject === options.fileName)).toEqual([])
})

test("a changing prop is insufficient when request identity is constant, guards block writes or the state cannot be explored", async () => {
  for (const report of [
    await verifyReactComponent(view('load("same")'), options),
    await verifyReactComponent(view("load(id)", "if(active)"), options),
    await verifyReactComponent(view(), { ...options, maxStateCells: 1 }),
    await verifyReactComponent(view().replace("id:string", 'id:"only"'), options),
  ]) {
    expect(report.responseScenarios ?? []).toEqual([])
    expect(report.findings.filter((f) => f.code === "async-unmount-race" && ["error", "warning"].includes(f.severity))).toEqual([])
  }
})

test("resolved and shadowed operations never receive synthetic service behavior", async () => {
  const source = view()
  const program = await createDataflowProgram((await loadTypeScript())!, [
    { path: "view.tsx", code: source },
    { path: "api.ts", code: 'export const lookup=async(id:string)=>({name:"same"})' },
  ])
  for (const report of [
    await verifyReactComponent(source, { ...options, program }),
    await verifyReactComponent(source.replace("let active=true", 'const load=async()=>({name:"same"}); let active=true'), options),
  ])
    expect(report.responseScenarios ?? []).toEqual([])
})

test("a rendered input drives a constructor method with the selected key inside its second argument", async () => {
  const source = `import {useEffect,useState} from "preact/hooks"
 import {Reader} from "./api"
 const reader=new Reader()
 export function Demo(){
  const [key,update]=useState("")
  const [title,show]=useState("")
  useEffect(()=>{
    async function go(){
      const {records}=await reader.read("items",{ids:[key.startsWith("item/")?key:"item/0"]})
      show(records[0].name)
    }
    go()
  },[key])
  return <input value={title} onInput={e=>update(e.currentTarget.value)}/>
 }`
  const report = await verifyReactComponent(source, options)
  expect(report.responseScenarios?.[0]?.event, JSON.stringify(report)).toMatchObject({ element: "input", prop: "onInput" })
  expect(report.findings).toContainEqual(expect.objectContaining({ line: 10, code: "async-unmount-race", severity: "warning" }))
})

test("replay preserves aliases and JS scalar values through JSON", () => {
  const shared = new ReactProvider(7)
  const record = { missing: undefined, big: 12n, negative: -0, numbers: [NaN, Infinity, -Infinity], shared }
  const a: ReactResponseScenario = { component: "Form", name: "record", props: record, nextProps: { nested: record }, imports: [{ name: "run", from: "api", value: shared }] }
  const b = parseReactResponseScenario(stringifyReactResponseScenario(a))
  expect(b.props).toEqual(record)
  expect(b.imports[0]?.value).toBeInstanceOf(ReactProvider)
  expect((b.props as typeof record).shared).toBe(b.imports[0]!.value as ReactProvider)
  expect((b.nextProps as { nested: typeof record }).nested).toBe(b.props as typeof record)
  expect(() => parseReactResponseScenario('["screenproof/react-response/1",["ref",0]]')).toThrow()
})
test("a second service with an unknown result is not assumed to settle or pass a guard", async () => {
  const source = view()
    .replace("import {lookup", "import {permit} from './auth';import {lookup")
    .replace("load(id).then(row=>{show(row.name)})", "async function go(){const row=await load(id); if(!await permit()) show(row.name)} go()")
  const report = await verifyReactComponent(source, options)
  expect(report.responseScenarios ?? []).toEqual([])
})
