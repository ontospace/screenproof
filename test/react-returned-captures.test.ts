import { expect, test } from "bun:test"
import { verifyHydration } from "../src/verify/hydration/index"
import { verifyReactComponent } from "../src/verify/react/index"

const card = async (body: string) => {
  const src = `import { useCallback, useMemo, useRef } from "react"
  export function Card({className,ready}:{className:string,ready:boolean}){
    ${body}
  }`
  const report = await verifyReactComponent(src, { fileName: "Card.tsx" })
  const check = report.checked.find((x) => x.ruleId === "react/effect-termination")
  expect(check?.count).toBeGreaterThan(0)
  expect(check?.incomplete).toBeUndefined()
  return report.findings.filter((f) => f.code === "missing-effect-dep")
}
const stale = async (body: string, path: string) => {
  const hits = await card(body)
  expect(hits).toHaveLength(1)
  expect(hits[0]).toMatchObject({ component: "Card", line: 3, level: "static-ir-proved", severity: "warning", message: expect.stringContaining('"className"') })
  expect(hits[0]?.counterexample).toContain(path)
  expect(hits[0]?.counterexample).toContain("Object.is")
}

for (const hook of ["useMemo", "useCallback"]) {
  test(hook + " compares the returned value at the specific JSX prop or field", async () => {
    const src = (expr: string, deps: string) =>
      hook === "useMemo"
        ? `const item=useMemo(()=> <p className={${expr}}/>,${deps});return item`
        : `const item=useCallback(()=>({className:${expr}}),${deps});return <p>{item().className}</p>`
    expect(await card(src('"static"', "[]"))).toEqual([])
    expect(await card(src("className", "[className]"))).toEqual([])
    expect(await card(src("className", "[ready,className]"))).toEqual([])
    const issue = src("className", "[]")
    await stale(issue, hook === "useMemo" ? 'result/prop:"className"' : 'result/field:"className"')
  })
}

test("follows nested object, array and JSX child paths through aliases and overwrites", async () => {
  await stale("const name=className;const view=useMemo(()=><p><span>{name}</span></p>,[]);return view", "child:0/child:0")
  await stale("const item=useCallback(()=>({style:[{color:className}]}),[]);return <p>{item().style[0].color}</p>", 'field:"style"/field:"0"/field:"color"')
  expect(await card('const value=useMemo(()=>{const props={className};props.className="last";return props},[]);return <p {...value}/>')).toEqual([])
  expect(await card('const item=useCallback((className:string)=>({className}),[]);return <p>{item("local").className}</p>')).toEqual([])
  expect(await card("const item=useMemo(()=> <p children={className}>explicit</p>,[]);return item")).toEqual([])
})

test("uses the cached calculation and the heap at the hook, even if the render writes later", async () => {
  await stale('const box=useRef("");box.current=className;const item=useMemo(()=>({name:box.current}),[]);box.current="later";return <p>{item.name}</p>', 'field:"name"')
  expect(await card('const box=useRef("");box.current=className;const item=useCallback(()=>({name:box.current}),[]);return <p>{item().name}</p>')).toEqual([])
  expect(await card("const item=useMemo(()=>({name:className}),[{}]);return <p>{item.name}</p>")).toEqual([])
})

test("a lexical value named like a browser global has the same host tree on both sides", async () => {
  for (const id of ["document", "window", "navigator"]) {
    const check = async (props: string) =>
      verifyHydration(`export function Widget(${props}){return <p>{typeof ${id}==="undefined"?"server":"client"}</p>}`, { fileName: "Widget.tsx" })
    const safe = await check(`{${id}}:{${id}:string}`)
    expect(safe.findings).toEqual([])
    expect(safe.inconclusive).toEqual([])
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: "core/hydration-proof", subject: "Widget.tsx:Widget", level: "static-ir-proved" }))
    const mismatch = await check("")
    expect(mismatch.findings).toContainEqual(
      expect.objectContaining({ subject: "Widget.tsx:Widget", level: "static-ir-proved", code: "hydration-env-branch", message: expect.stringContaining(id) })
    )
  }
})

test("a replacement can cancel an update even when React bails out of rendering", async () => {
  const report = await verifyReactComponent("export function Reset(){const [n,set]=useState(0);return <button onClick={()=>{set(n+1);set(n)}}/>}", { fileName: "Reset.tsx" })
  expect(report.findings.find((f) => f.code === "batched-lost-update")).toMatchObject({
    component: "Reset",
    counterexample: expect.stringContaining("replacement queue yields 0; functional queue yields 1"),
  })
  const ok = await verifyReactComponent("export function Reset(){const [n,set]=useState(0);return <button onClick={()=>{set(n+1);set(current=>current)}}/>}", {
    fileName: "Reset.tsx",
  })
  expect(ok.checked.find((c) => c.ruleId === "react/lost-updates")?.count).toBeGreaterThan(0)
  expect(ok.findings.filter((f) => f.code === "batched-lost-update")).toEqual([])
})
