import { expect, test } from "bun:test"
import { verifyBailoutContracts } from "../src/verify/deep/react-tree/bailout-contracts"
import { frameProposition } from "../src/verify/deep/react-tree/updater-proof"
import { decideKernel } from "../src/verify/kernel-decision"
import { getFrameworkPlugin } from "../src/frameworks"
import { loadTypeScript } from "../src/verify/ast-utils"
import { createDataflowProgram, createDataflowProgramCache } from "../src/verify/ts-dataflow"
import { projectPaths } from "../src/verify/ts-dataflow/project-paths"

const code = "react-reducer-inplace-mutation-bailout"
const ruleId = "deep/react/" + code
const property = "Updater preserves the state on bailout"
const driver = (body: string, prefix = "") => ({
  path: "Widget.tsx",
  code:
    'import {useState as init} from "react"\n' +
    prefix +
    String.raw`
 export function Widget(){
   const [state,update]=init({count:0,child:{value:1}})
   const save=update
   return <button onClick={()=>save(prev=>{
     ${body}
   })}>{state.count}</button>
 }`,
})
const run = async (body: string, prefix = "") => verifyBailoutContracts([driver(body, prefix)])

test("all-path frame separates the unchanged guard from work on a fresh result", async () => {
  const safe = await run("if(!prev)return prev; const rows=mapRecords();return {...prev,rows}")
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId, property, file: "Widget.tsx", line: 7, level: "smt-proved" }))
  expect(safe.receipts).toContainEqual(expect.objectContaining({ ruleId, engine: "bayleaf", projection: "holds" }))
  expect(safe.findings.filter((f) => f.code === code && f.severity === "error")).toEqual([])
  const dirty = await run("if(!prev) return prev;const other=prev.child; other.value++;return prev")
  expect(dirty.findings).toContainEqual(
    expect.objectContaining({ code, severity: "error", file: "Widget.tsx", level: "smt-proved", counterexample: expect.stringContaining("1 -> 2") })
  )
  expect(dirty.proved.filter((r) => r.ruleId === ruleId)).toEqual([])
})

test("changing or unresolved helpers cannot earn a frame on an old-identity exit", async () => {
  const change = await run("return check(prev)?prev:{...prev}", "const check=(v)=>{v.count++;return true}")
  expect(change.findings).toContainEqual(expect.objectContaining({ code, severity: "error", level: "smt-proved" }))
  for (const s of [
    change,
    await run("if(check(prev))return prev;return {...prev}"),
    await run("try{return prev} finally {prev.count++}"),
    await run("const flip=()=>{prev.count++};flip();return prev"),
  ]) {
    expect(s.proved.some((p) => p.property === property)).toBe(false)
  }
})
test("the kernel rejects the abstract exit allowing an arbitrary new heap and prior identity", async () => {
  const ts = (await loadTypeScript())!
  const f = (await createDataflowProgram(ts, [driver("return prev")])).getSourceFile("Widget.tsx")!
  const result = await decideKernel({ kernelId: "react/UpdateQueue", ruleId, proposition: frameProposition([{ fresh: false, changed: true, node: f }]) })
  expect(result.status).toBe("violated")
})

test("dispatch ownership follows imports through aliases but cannot assume mutable pair slots or shadowed names", async () => {
  const res = await verifyBailoutContracts([
    {
      path: "Editor.tsx",
      code: `import * as Router from "react-router"
 import {useSetAtom as write} from "jotai"
 import {useState} from "react"
 export function Editor(){
   const [state,update]=useState({count:0})
   const [,navigate]=Router.useSearchParams()
   const alias=navigate
   const send=write(action)
   const pair=Router.useSearchParams()
   pair[1]=update
   return <button onClick={()=>{
      alias(params=>{params.delete("key");return params})
      send(x=>x)
      const navigate=update
      navigate(x=>{x.count++;return x})
      pair[1](x=>{x.count++;return x})
   }}>{state.count}</button>
 }`,
    },
  ])
  const dispatch = res.proved.filter((c) => c.property === "Dispatch target is outside the React state queue")
  expect(dispatch.map((r) => r.line)).toEqual([12, 13])
  expect(dispatch[0]?.detail).toContain("React Router")
  expect(dispatch[1]?.detail).toContain("Jotai")
  expect(res.findings).toContainEqual(expect.objectContaining({ code, line: 15, severity: "error" }))
})

const component = {
  path: "web/components/Picker.tsx",
  code: `import { useMemo } from "react"
 import {create} from "@/calendar"
 interface Props { apply: (draft: Data | ((v:Data)=>Data)) => void }
 type Data={start:Date, end:Date}
 export function Picker({apply}:Readonly<Props>){
   const { day } = useMemo(()=>create(),[])
   return <button onClick={()=>apply(prev=>{
     if(!prev.start)return prev
     const target=day(prev.start)
     if(target.getTime()>prev.end.getTime())return prev
     return {...prev,end:target}
   })}/>
 }`,
}
const paths = '{"compilerOptions":{/* local */"paths":{"@/*":["./*"]}}}'
const calendar = (edit: string) => ({
  path: "web/calendar.ts",
  code: `export const create=()=>{
 const day=(d:Date)=>{${edit} if(d.getTime()===0)return new Date(0);return new Date(d.getTime())}
 return {day}
}`,
})
test("summarize both normal returns of a memoized local factory through a path alias", async () => {
  const analyze = async (edit: string, config?: string) => {
    const files = [component, calendar(edit)]
    const all = files.map((f) => f.path)
    return getFrameworkPlugin("react")!.verify!({
      project: { rootDir: "/", files: all, readFile: (p) => (p === "web/tsconfig.json" ? config : files.find((f) => f.path === p)?.code) },
      allProjectPaths: all,
      enabledRuleIds: new Set([ruleId]),
      codeFiles: files,
      tsxFiles: [component],
    })
  }
  const good = await analyze("", paths)
  expect(good.proved).toContainEqual(expect.objectContaining({ ruleId, property, file: component.path, line: 8, level: "smt-proved" }))
  const bad = await analyze("d.setTime(1);", paths)
  expect(bad.proved.some((r) => r.property === property)).toBe(false)
  const missing = await analyze("")
  expect(missing.proved.some((r) => r.property === property)).toBe(false)
})
test("changing only the import graph invalidates a cached program", async () => {
  const ts = (await loadTypeScript())!
  const cache = createDataflowProgramCache()
  const files = [component, calendar(""), { path: "web/deps/calendar.ts", code: "export const create=0" }]
  const load = async (dir: string) => await cache.get(ts, await projectPaths(ts, files, (path) => (path === "web/tsconfig.json" ? paths.replace("./*", dir + "/*") : undefined)))
  const one = await load(".")
  const two = await load("./deps")
  expect<string | undefined>(one.resolveSourceFile(component.path, "@/calendar")?.fileName).toBe("/web/calendar.ts")
  expect<string | undefined>(two.resolveSourceFile(component.path, "@/calendar")?.fileName).toBe("/web/deps/calendar.ts")
  expect(cache.size()).toBe(2)
})
