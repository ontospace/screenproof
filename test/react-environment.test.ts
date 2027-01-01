import { expect, test } from "bun:test"
import { verifyReactComponent } from "../src/verify/react"
const run = async (body: string) => verifyReactComponent(body, { fileName: "Widget.tsx" })
const order = async (program: string) => (await run(program)).findings.filter((f) => f.code.startsWith("hook-slot"))
const widget = (body: string) => `export function Widget({ready,n,m}:{ready:boolean,n:number,m:number}){
 ${body}
 return <div/>
}`

test("keep one build and one module instance across hook transitions", async () => {
  for (const program of [
    widget('if(process.env.NODE_ENV!=="production") useRef(1)'),
    'const dev=process.env.NODE_ENV!=="production";' + widget("if(dev) useRef(1)"),
    'const hasDom=typeof window!=="undefined";' + widget("if(hasDom) useRef(1)"),
    "const init=Math.random()<0.5;" + widget("if(init) useRef(1)"),
    widget("const [initial]=useState(ready); if(initial) useRef(1)"),
  ]) {
    const report = await run(program)
    expect(report.findings.filter((f) => f.code.startsWith("hook-slot"))).toEqual([])
    expect(report.checked.find((c) => c.ruleId === "react/hook-order")?.level).toBe("static-ir-proved")
  }
})

test("rerender a mounted fiber when a parent replaces props and report one shifted slot", async () => {
  const issue = await order(widget("if(ready)useRef(0); useState(0);useState(1);useEffect(()=>{},[])"))
  expect(issue).toHaveLength(1)
  expect(issue[0]?.message).toContain("useRef")
  expect(issue[0]?.counterexample).toContain("ready=")
  expect(await order(widget("const [initial]=useState(ready); if(initial!==ready)useRef(1)"))).toHaveLength(1)
  expect(await order(widget('if(process.env.NODE_ENV==="development" && ready)useRef(0)'))).toHaveLength(1)
})

test("dependency tuples require a pair of reachable renders and a changed observation", async () => {
  const report = async (body: string) => (await run(widget(body))).findings.filter((f) => f.code === "missing-effect-dep")
  expect(await report("const [id]=useState(n);useEffect(()=>console.log(id),[])")).toEqual([])
  expect(await report("useEffect(()=>console.log(n>0),[n>0])")).toEqual([])
  expect(await report("const handler=()=>console.log(n);useEffect(()=>handler(),[handler])")).toEqual([])
  expect(await report("const ref=useRef(n);ref.current=n;useEffect(()=>console.log(ref.current),[])")).toEqual([])
  expect(await report("useEffect(()=>console.log(n),[n+m])")).toHaveLength(1)
  const stale = await report("useEffect(()=>console.log(n),[m])")
  expect(stale).toHaveLength(1)
  expect(stale[0]?.counterexample).toContain("Object.is")
  expect(stale[0]?.counterexample).toContain("n=")
  const transition = await report("const [id,set]=useState(0);useEffect(()=>console.log(id),[]);return <button onClick={()=>set(3)}/>;")
  expect(transition[0]?.counterexample).toContain("3")
})

test("render-phase updates are retried before effects and use the React render retry limit", async () => {
  const ok = await run(widget("const [id,set]=useState(0);if(id<12)set(id+1);useEffect(()=>{if(id<12)set(0)},[id])"))
  expect(ok.findings.filter((f) => f.code === "effect-infinite-loop")).toEqual([])
  const bad = await run(widget("const [id,set]=useState(0);set(id)"))
  expect(bad.termination).toMatchObject({ status: "fail", depth: 26 })
  expect(bad.findings.find((f) => f.code === "effect-infinite-loop")?.counterexample).toContain("26 render-phase")
  const countdown = await run(widget("const [id,set]=useState(0);useEffect(()=>{ if(id!==15)set(id+1) },[id])"))
  expect(countdown.termination.status).toBe("proved")
  const active = await run(widget("const [id,set]=useState(0);useEffect(()=>{set(id+1)},[id])"))
  expect(active.termination).toMatchObject({ status: "fail", depth: 53 })
})

test("a type-conforming tuple stays strictly equal to itself and a missing type cannot supply a NaN witness", async () => {
  const fixture = (type: string) => `export function useCache(tree:${type}){
  const [entry,set]=useState(()=>({tree}))
  if(entry.tree===tree)return entry
  const next={tree}
  set(next)
  return next
 }`
  const safe = await run(fixture("readonly [string,number]"))
  expect(safe.findings).toEqual([])
  const unknown = await run('import type {Tree} from "./missing";' + fixture("Tree"))
  expect(unknown.findings.some((f) => f.code === "effect-infinite-loop")).toBe(false)
  expect(unknown.inconclusive).toBe(true)
  const num = await run(fixture("number"))
  expect(num.findings.find((f) => f.code === "effect-infinite-loop")?.counterexample).toContain("NaN")
})

test("compare corresponding callback observations under the equal-dependency projection", async () => {
  const result = await run(`
 export function Tree({node}:{node:{items:string[],name:string}}){
   const many=useMemo(()=>node.items.length>0 || node.name.match(/x/),[node])
   const label=useMemo(()=>node.items.map(a=>node.name==="x"?a:null),[node])
   useEffect(()=>{ if(node.items.length===0 || !node.name)return; consume(node) },[node])
   return <b>{many}{label}</b>
 }`)
  expect(result.findings.filter((f) => f.code === "missing-effect-dep")).toEqual([])
  const changed = await run(widget("useEffect(()=>{if(ready)console.log(n)},[n])"))
  expect(changed.findings.filter((f) => f.code === "missing-effect-dep")).toHaveLength(1)
})
test("a repeated primitive is not a reordered item but a unique item can move", async () => {
  const stable = await run(widget('return <span>{["...",ready?"A":"B","..."].map((text,i)=><b key={i}>{text}</b>)}</span>'))
  expect(stable.findings.filter((f) => f.code === "unstable-list-key")).toEqual([])
  const moved = await run(widget('const data=ready?["a","b"]:["b","a"];return <span>{data.map((text,i)=><b key={i}>{text}</b>)}</span>'))
  expect(moved.findings.find((f) => f.code === "unstable-list-key")?.counterexample).toContain("position")
})
test("a private ref snapshot is different from an escaping identity observed by a callback", async () => {
  const report = await run(widget("const box=useRef({n});box.current={n};return <button onClick={()=>consume(box.current)}/>"))
  expect(report.findings.some((f) => f.code === "use-ref-render-mutation")).toBe(true)
})
test("follow alias mutations in the module that defines a hook guard", async () => {
  const report = await run(
    `const model={ready:false}
 const alias=model
 alias.ready=true
 ` + widget("if(model.ready&&ready)useRef(0)")
  )
  expect(report.findings.some((f) => f.code === "hook-slot-conditional")).toBe(true)
})

test("conditional placeholders in fixed slots are not list item moves", async () => {
  const view = "return <div>{data.flatMap((text,i)=><span key={i}>{text}</span>)}</div>"
  const fixed = await run(widget('const data=[ready?"...":"",n,ready?"":"..."];' + view))
  expect(fixed.findings.filter((f) => f.code === "unstable-list-key")).toEqual([])
  const reordered = await run(widget('const data=["alpha","beta"];if (ready)data.reverse();' + view))
  expect(reordered.findings.find((f) => f.code === "unstable-list-key")?.counterexample).toContain("position")
  const byId = await run(widget('const data=ready?[{id:"a"}]:[{id:"b"},{id:"a"}];return <div>{data.map((item,i)=><span key={i}>{item.id}</span>)}</div>'))
  expect(byId.findings.some((f) => f.code === "unstable-list-key")).toBe(true)
})
