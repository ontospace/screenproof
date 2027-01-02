import { expect, test } from "bun:test"
import { verifyReactComponent } from "../src/verify/react"
import { verifyIdentityLeak } from "../src/verify/deep/react-tree"

const control = "controlled-uncontrolled-transition"
const batch = "react/lost-updates"
const source = (body: string) => [
  {
    path: "Events.tsx",
    code: `import {useState,useReducer} from "react"
${body}`,
  },
]
const component = async (body: string) => verifyReactComponent(source(body)[0]!.code, { fileName: "Events.tsx" })

test("a single click batches its capture and bubble listeners in the order they actually run", async () => {
  for (const capture of [true, false]) {
    const run = async (body: string) =>
      component(`export function Step(){
      const [n,write]=useState(0)
      const increment=()=>write(n+1)
      return <section ${capture ? "onClickCapture" : "onClick"}={increment}>
        <button onClick={e=>{${body}}}>{n}</button>
      </section>
    }`)
    const bad = await run("write(n+1)")
    const trace = capture ? "section.onClickCapture -> button.onClick" : "button.onClick -> section.onClick"
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        code: "batched-lost-update",
        severity: "error",
        component: "Step",
        level: "static-ir-proved",
        fileName: "/Events.tsx",
        counterexample: expect.stringContaining(trace + "): replacement queue yields 1; functional queue yields 2"),
      })
    )
    const safe = await run(capture ? "write(x=>x+1)" : "e.stopPropagation();write(n+1)")
    expect(safe.findings.filter((f) => f.code === "batched-lost-update")).toEqual([])
    expect(safe.checked).toContainEqual({ ruleId: batch, count: 2, level: "static-ir-proved" })
  }
}, 30000)

test("inherited listener guards use the dispatched target, and disabled controls do not dispatch a click", async () => {
  const run = async (attribute: string) =>
    component(`export function Editor(){
    const [n,set]=useState(0)
    return <main onClick={e=>{
      set(n+1)
      if(e.currentTarget!==e.target && e.target.id==="save")set(n+1)
    }}><button ${attribute}/></main>
  }`)
  const bad = await run('id="save"')
  expect(bad.findings).toContainEqual(
    expect.objectContaining({ code: "batched-lost-update", level: "static-ir-proved", component: "Editor", counterexample: expect.stringContaining("replacement queue yields 1") })
  )
  for (const attr of ['id="save" disabled', 'id="cancel"']) {
    const good = await run(attr)
    expect(good.checked).toContainEqual({ ruleId: batch, count: 1, level: "static-ir-proved" })
    expect(good.findings.filter((f) => f.code === "batched-lost-update")).toEqual([])
  }
})

test("a cross-component reducer queue preserves event phase, target, cancellation and the prefix before await", async () => {
  for (const [stop, expected] of [
    ["none", 1234],
    ["parent", 1],
    ["capture", 12],
    ["bubble", 123],
    ["later", 1234],
    ["throw", 1234],
  ] as const) {
    const run = async (value: number) =>
      verifyIdentityLeak(
        source(`
      function Action({send}){
        return <button id="hit" onClickCapture={e=>{
          if(e.currentTarget===e.target && e.eventPhase===1 && e.defaultPrevented)send(2)
          ${stop === "capture" ? "e.stopPropagation()" : ""}
        }} onClick={${stop === "later" ? "async " : ""}e=>{
          if(e.currentTarget===e.target && e.eventPhase===3 && e.isDefaultPrevented())send(3)
          ${stop === "bubble" ? "e.stopPropagation()" : stop === "later" ? "await Promise.resolve();e.stopPropagation()" : stop === "throw" ? 'throw "event"' : ""}
        }}/>
      }
      const append=(n:number,digit:number)=>n*10+digit
      export function App(){
        const [n,send]=useReducer(append,0)
        return <section onClickCapture={e=>{
          if(e.target.id!=="hit")return
          e.preventDefault()
          if(e.target!==e.currentTarget && e.eventPhase===1)send(1)
          ${stop === "parent" ? "e.stopPropagation()" : ""}
        }} onClick={e=>{
          if(e.target.id==="hit" && e.eventPhase===3 && e.currentTarget!==e.target && e.defaultPrevented)send(4)
        }}>
          <Action send={send}/><input value={n===${value}?"changed":undefined}/>
        </section>
      }`)
      )
    const hit = await run(expected)
    expect(hit.findings, stop).toContainEqual(
      expect.objectContaining({
        code: control,
        severity: "error",
        component: "App",
        file: "Events.tsx",
        level: "smt-proved",
        counterexample: expect.stringContaining(stop === "parent" ? "onClickCapture" : "section.onClickCapture -> button.onClickCapture"),
      })
    )
    const miss = await run(4321)
    expect(miss.findings, stop).toEqual([])
    expect(miss.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + control, subject: expect.stringContaining("App (Events.tsx:"), level: "smt-proved" }))
  }
}, 30000)

test("literal JSX whitespace survives expression evaluation and empty comments do not add child positions", async () => {
  const result = async (expression: string) =>
    verifyIdentityLeak(
      source(`
    function Field({children}){return <input value={children}/>}
    export function App(){
      const [on,set]=useState(false)
      return <main><button onClick={()=>set(true)}/><Field>
        {/* a source comment */}
        {on?${expression}:undefined}
      </Field></main>
    }`)
    )
  const hit = await result('" "')
  expect(hit.findings).toContainEqual(
    expect.objectContaining({ code: control, component: "Field", level: "smt-proved", severity: "error", counterexample: expect.stringContaining("render controlled") })
  )
  const safe = await result("undefined")
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + control, level: "smt-proved", subject: expect.stringContaining("Field (Events.tsx:") }))
})

test("effect setup and dependency cleanup visit children first, but subtree deletion visits parents first", async () => {
  for (const operation of ["setup", "update", "remove", "key"]) {
    const expectTrace = operation === "setup" || operation === "update" ? 21 : 12
    const check = async (trace: number) =>
      verifyIdentityLeak(
        source(`
    import {useEffect,useRef} from "react"
    function Inner({order,n}){
      useEffect(()=>${operation === "setup" ? "" : "()=>"}{order.current=order.current*10+2},[n])
      return null
    }
    function Group({order,n}){
      useEffect(()=>${operation === "setup" ? "" : "()=>"}{order.current=order.current*10+1},[n])
      return <Inner order={order} n={n}/>
    }
    export function App(){
      const [n,set]=useState(0),[observed,record]=useState(0)
      const order=useRef(0)
      return <main>
        <button id="apply" onClick={()=>set(1)}/>
        <button id="read" onClick={()=>record(order.current)}/>
        ${operation === "remove" ? "{n===0&&" : ""}<Group ${operation === "key" ? "key={n}" : ""} n={n} order={order}/>${operation === "remove" ? "}" : ""}
        <input value={observed===${trace}?"seen":undefined}/>
      </main>
    }`)
      )
    const hit = await check(expectTrace)
    expect(hit.findings, operation).toContainEqual(
      expect.objectContaining({
        code: control,
        severity: "error",
        component: "App",
        level: "smt-proved",
        counterexample: expect.stringContaining(operation === "setup" ? "onClick (#read)" : "onClick (#apply) -> commit -> onClick (#read)"),
      })
    )
    const safe = await check(33 - expectTrace)
    expect(safe.findings, operation).toEqual([])
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + control, subject: expect.stringContaining("App (Events.tsx:"), level: "smt-proved" }))
  }
}, 30000)

test("object and callback refs receive the same committed host as a listener, and detach on removal", async () => {
  for (const mode of ["object", "callback", "cleanup", "remove"]) {
    const remove = mode === "cleanup" || mode === "remove"
    const check = async (equal: boolean) =>
      verifyIdentityLeak(
        source(`
    import {useRef} from "react"
    export function App(){
     const slot=useRef(null)
     const [observed,observe]=useState(false),[shown,show]=useState(true)
     const connect=node=>{slot.current=node;return ()=>{slot.current="released"}}
     return <main>
       {shown?<button id="select" ref={${mode === "object" || mode === "remove" ? "slot" : "connect"}}
        onClick={e=>{${remove ? "show(false)" : "observe(slot.current.id==='select'&&slot.current" + (equal ? "===" : "!==") + "e.currentTarget)"}}}/>:null}
       ${remove ? '<button id="read" onClick={()=>{if(!shown)observe(slot.current' + (equal ? "===" : "!==") + (mode === "cleanup" ? '"released"' : "null") + ")}}/>" : ""}
       <input value={observed?"changed":undefined}/>
     </main>
    }`)
      )
    const hit = await check(true)
    expect(hit.findings, mode).toContainEqual(
      expect.objectContaining({
        code: control,
        severity: "error",
        component: "App",
        level: "smt-proved",
        counterexample: expect.stringContaining(remove ? "onClick (#select) -> commit -> onClick (#read)" : "onClick (#select)"),
      })
    )
    const safe = await check(false)
    expect(safe.findings, mode).toEqual([])
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + control, subject: expect.stringContaining("App (Events.tsx:"), level: "smt-proved" }))
  }
}, 30000)
