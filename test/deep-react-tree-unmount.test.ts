import { test, expect } from "bun:test"
import { verifyEngineReceipt } from "../src/receipt"
import { verifyRefsLifecycle, verifyCommitOrder } from "../src/verify/deep/react-tree"
const stale = "react-cleanup-stale-ref-read"
const handle = "react-imperative-handle-missing-deps"
const refs = async (body: string) =>
  verifyRefsLifecycle([
    {
      path: "mount.tsx",
      code: `
 import {useImperativeHandle,useLayoutEffect,useRef} from "react"
 ${body}
`,
    },
  ])
test("deletion detaches an outer host before child layout cleanup, and after the parent's", async () => {
  const result = await refs(`
 function Child({slot}){useLayoutEffect(()=>()=>console.log(slot.current),[]);return null}
 export function Parent(){
   const slot=useRef(null)
   useLayoutEffect(()=>()=>console.log(slot.current),[])
   return <section ref={slot}><Child slot={slot}/></section>
 }`)
  expect(result.findings.filter((f) => f.code === stale)).toMatchObject([{ component: "Child", level: "smt-proved", severity: "warning" }])
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + stale, subject: expect.stringContaining("Parent") }))
}, 30000)
test("a factory without dependencies can keep its handle stable", async () => {
  const source = (value: string) => `
  const fixed={value:1}
  export function Panel(){
    const ref=useRef(null)
    const build=()=>${value}
    useImperativeHandle(ref,build)
    return null
  }`
  const good = await refs(source("fixed"))
  expect(good.findings.filter((f) => f.code === handle)).toHaveLength(0)
  expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + handle, level: "smt-proved" }))
  const bad = await refs(source("({...fixed})"))
  expect(bad.findings).toContainEqual(expect.objectContaining({ code: handle, severity: "warning", level: "smt-proved" }))
}, 30000)
test("Map keys use SameValueZero and entry identity in the phase trace", async () => {
  const code = "commit-order-layout-reads-passive"
  const program = async (read: string, write: string) =>
    verifyCommitOrder([
      {
        path: "registry.tsx",
        code: `
  import {useRef,useEffect,useLayoutEffect} from "react"
  export function Parent(){
   const ref=useRef(new Map())
   useLayoutEffect(()=>{console.log(ref.current.get(${read}))},[])
   useEffect(()=>{ref.current.set(${write},42)},[])
   return null
  }
 `,
      },
    ])
  for (const [get, put] of [
    ["NaN", "NaN"],
    ["-0", "+0"],
  ]) {
    const result = await program(get!, put!)
    expect(result.findings).toContainEqual(expect.objectContaining({ code, level: "smt-proved" }))
    expect(result.receipts).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + code, engine: "bayleaf" }))
  }
  expect((await program("1", "2")).findings).toHaveLength(0)
  expect((await program("{}", "{}")).findings).toHaveLength(0)
}, 30000)

test("empty list still reaches passive listener cleanup when nested child choices exhaust the path budget", async () => {
  // The nonempty case has 256 unresolved alternatives. For an empty list
  // none of those calls run, so React reaches the effect unconditionally.
  const alternatives = Array.from({ length: 8 }, (_, i) => `{label${i}(row) ? "yes" : "no"}`).join("")
  const source = (target: string, crowded: boolean) => [
    {
      path: "Toolbar.tsx",
      code: `import {useEffect as after, useRef as box} from "react"
    export function Toolbar({rows}: {rows:string[]}) {
      const slot = box(null)
      after(() => {
        const node = slot.current
        if (!node) return
        const stop = event => event.preventDefault()
        node.addEventListener("wheel", stop)
        return () => ${target}?.removeEventListener("wheel", stop)
      }, [])
      return <section ref={slot}>${crowded ? `{rows.map(row=><span>${alternatives}</span>)}` : ""}</section>
    }`,
    },
  ]
  const ruleId = "deep/react/" + stale
  const bad = await verifyRefsLifecycle(source("slot.current", true))
  const hit = bad.findings.find((f) => f.code === stale && f.severity === "warning")
  expect(hit).toMatchObject({ component: "Toolbar", file: "Toolbar.tsx", line: 9, level: "smt-proved" })
  expect(hit?.counterexample).toMatch(/unmount detaches it -> cleanup reads null.*array length=0/)
  const receipt = bad.receipts.find((r) => r.ruleId === ruleId && r.engine === "bayleaf")
  expect(verifyEngineReceipt(receipt, ruleId, ["bayleaf"])).toMatchObject({ ok: true, meta: { projection: "violated" } })
  expect(bad.findings.filter((f) => f.code === stale)).toHaveLength(1)
  const captured = await verifyRefsLifecycle(source("node", true))
  expect(captured.findings).toHaveLength(0)
  expect(captured.proved).toContainEqual(expect.objectContaining({ ruleId, level: "smt-proved", file: "Toolbar.tsx" }))
  const changed = source("node", true).map((file) => ({
    ...file,
    code: file.code
      .replace("const slot = box(null)", "const slot = box(null); let useCurrent=false")
      .replace("node?.removeEventListener", "(useCurrent ? slot.current : node)?.removeEventListener")
      .replace("row=><span>", "row=>(useCurrent=true,<span>")
      .replace("</span>)}", "</span>))}"),
  }))
  const altered = await verifyRefsLifecycle(changed)
  expect(altered.checked).toContainEqual(expect.objectContaining({ ruleId, incomplete: true }))
  expect(altered.proved.some((p) => p.ruleId === ruleId)).toBe(false)
  const closed = await verifyRefsLifecycle(source("node", false))
  expect(closed.findings).toHaveLength(0)
  expect(closed.proved).toContainEqual(expect.objectContaining({ ruleId, level: "smt-proved", file: "Toolbar.tsx" }))
}, 30000)
