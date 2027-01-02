import { createState } from "../src/verify/react/model"
import { effectEnvironment } from "../src/verify/react/effect-environment"
import { expect, test } from "bun:test"
import { ReactProvider, verifyReactResponseScenario, type ReactResponseScenario } from "../src/verify/react/index"
import { createDataflowProgram } from "../src/verify/ts-dataflow"
import { loadTypeScript } from "../src/verify/ast-utils"

const request = (b = "second", rejected = false) =>
  new ReactProvider(undefined, {
    responses: {
      argument: 0,
      cases: [
        { key: "A", value: { text: "first" }, ...(rejected ? { rejected: true } : {}) },
        { key: "B", value: { text: b } },
      ],
    },
  })
const paired = (provider = request()): ReactResponseScenario => ({
  name: "article B then A",
  component: "Article",
  props: { id: "A" },
  nextProps: { id: "B" },
  imports: [{ from: "./api", name: "load", value: provider }],
})
const article = (statement: string, cleanup = "", deps = "id") => `import {useState,useEffect,useRef} from "react"
import {load} from "./api"
export function Article({id}:{id:string}){
 const [text,setText]=useState("")
 const [busy,setBusy]=useState(false)
 const latest=useRef(0)
 useEffect(()=>{
   let live=true
   const token=++latest.current
   setBusy(true)
   ${statement}
   return ()=>{${cleanup}}
 },[${deps}])
 return <span>{text}</span>
}`
const set = `load(id).then(r=>{setText(r.text);setBusy(false)})`
test("a prior response replaces the current result but repeated busy=false is harmless", async () => {
  const result = await verifyReactResponseScenario(article(set), paired())
  expect(result, JSON.stringify(result)).toMatchObject({
    status: "violation",
    traces: [expect.stringMatching(/newer request.*B.*older request.*A/)],
    findings: [{ code: "async-unmount-race", severity: "error", line: 11, level: "bounded-model-checked", counterexample: expect.stringContaining("setText(r.text)") }],
  })
})

test("a cleanup guard, a generation guard and equal strings reach both actual completions", async () => {
  for (const [source, env] of [
    [article("load(id).then(r=>{if(live)setText(r.text)})", "live=false"), paired()],
    [article("load(id).then(r=>{if(latest.current===token)setText(r.text)})"), paired()],
    [article(set), paired(request("first"))],
    [article('load(id).then(r=>{setText(r.text);setText("constant")})'), paired()],
  ] as const) {
    const result = await verifyReactResponseScenario(source, env)
    expect(result, JSON.stringify(result)).toMatchObject({ status: "checked", traces: [expect.stringContaining("finishes last")], findings: [] })
  }
})

test("an older rejection reaches catch after the successful update", async () => {
  const source = article("load(id).then(r=>setText(r.text)).catch(e=>setText(e.text))")
  const result = await verifyReactResponseScenario(source, paired(request("second", true)))
  expect(result, JSON.stringify(result)).toMatchObject({ status: "violation", findings: [{ line: 11, counterexample: expect.stringContaining("setText(e.text)") }] })
})

test("an event must come from an enabled, rendered element and trigger a second request", async () => {
  const source = `import {useState,useEffect} from "react"
 import {Client} from "service"
 const client=new Client()
 export function Search(){
   const [key,setKey]=useState("A")
   const [title,setTitle]=useState("")
   useEffect(()=>{
     async function go(){
       const result=await client.lookup("read",{ids:[key]})
       setTitle(result.label)
     }
     go()
   },[key])
   return <input value={title} onInput={e=>setKey(e.currentTarget.value)}/>
 }`
  const lookup = new ReactProvider(undefined, {
    responses: {
      argument: 1,
      path: ["ids", "0"],
      cases: [
        { key: "A", value: { label: "old" } },
        { key: "B", value: { label: "new" } },
      ],
    },
  })
  const scenario: ReactResponseScenario = {
    name: "search for B",
    component: "Search",
    props: {},
    imports: [{ from: "service", name: "Client", value: new ReactProvider({ lookup }, { construct: true }) }],
    event: { prop: "onInput", element: "input", args: [{ currentTarget: { value: "B" } }] },
  }
  const yes = await verifyReactResponseScenario(source, scenario)
  expect(yes, JSON.stringify(yes)).toMatchObject({ status: "violation", findings: [{ line: 10, counterexample: expect.stringContaining("setTitle(result.label)") }] })
  const disabled = await verifyReactResponseScenario(source.replace("<input", "<input disabled"), scenario)
  expect(disabled).toMatchObject({ status: "inconclusive", findings: [], reason: expect.stringContaining("enabled") })
})

test("an unreached order, missing response or exhausted budget cannot count as a checked schedule", async () => {
  const same: ReactResponseScenario = { ...paired(), nextProps: { id: "A" } } as ReactResponseScenario
  const missing: ReactResponseScenario = { ...paired(), nextProps: { id: "C" } } as ReactResponseScenario
  for (const result of [
    await verifyReactResponseScenario(article(set), same),
    await verifyReactResponseScenario(article(set), missing),
    await verifyReactResponseScenario(article(set, "", ""), paired()),
    await verifyReactResponseScenario(article(set), paired(), { maxStateCells: 1 }),
  ])
    expect(result, JSON.stringify(result)).toMatchObject({ status: "inconclusive", findings: [], reason: expect.any(String) })
})

test("a model cannot displace a resolved module", async () => {
  const ts = (await loadTypeScript())!
  const source = article(set)
  const program = await createDataflowProgram(ts, [
    { path: "component.tsx", code: source },
    { path: "api.ts", code: 'export const load=async (_id:string)=>({text:"same"})' },
  ])
  expect(await verifyReactResponseScenario(source, paired(), { program })).toMatchObject({
    status: "inconclusive",
    reason: expect.stringContaining("resolved source"),
    findings: [],
  })
})
test("ambiguous provider behavior and invalid indexes are rejected before exploration", () => {
  for (const invalid of [
    new ReactProvider(undefined, { returnArgument: -1 }),
    new ReactProvider(undefined, { responses: { argument: 0, cases: [] }, returnArgument: 0 }),
    new ReactProvider("primitive", { construct: true }),
  ])
    expect(() => effectEnvironment(createState(), paired(invalid))).toThrow(TypeError)
})
test("enum access observes forward and reverse writes in declaration order", async () => {
  const code = article('load(id).then(r=>{if(Mode.Text==="name"&&Mode[2]==="Alias"&&Mode.Next===3)setText(r.text)})')
  const declaration = 'enum Mode { Text="name", First=2, Alias=2, Next }'
  const hit = await verifyReactResponseScenario(declaration + "\n" + code, paired())
  expect(hit, JSON.stringify(hit)).toMatchObject({ status: "violation", findings: [{ line: 12 }] })
  const safe = await verifyReactResponseScenario(declaration + "\n" + code.replace('==="Alias"', '==="First"'), paired())
  expect(safe, JSON.stringify(safe)).toMatchObject({ status: "checked", findings: [], traces: [expect.stringContaining("finishes last")] })
})
test("an effect inside a computed enum initializer participates in the same heap", async () => {
  const source = "let calls=0;function advance(){calls+=1;return 7} enum Code { A=advance() }\n" + article('load(id).then(r=>{if(calls===1&&Code[7]==="A")setText(r.text)})')
  const hit = await verifyReactResponseScenario(source, paired())
  expect(hit, JSON.stringify(hit)).toMatchObject({ status: "violation", findings: [{ line: 12 }] })
})
