import { expect, test } from "bun:test"
import { verifyRefsLifecycle } from "../src/verify/deep/react-tree"
import { sharedSourceTree } from "../src/verify/deep/react-tree/source-tree"
import { verifyEngineReceipt } from "../src/receipt"

const code = "react-cleanup-stale-ref-read"
const ruleId = "deep/react/" + code
const enabledRuleIds = new Set([ruleId])
const path = "ui/Strip.tsx"
const strip = (target: string, children: string, guard = "") => ({
  path,
  code: `import {useEffect, useRef} from "react"
import {name, badge, visible} from "view-data"
export function Strip({show = true}) {
  const host = useRef(null)
  useEffect(() => {
    const captured = host.current
    if (!captured) return
    const stop = event => event.preventDefault()
    captured.addEventListener("wheel",stop)
    return () => ${target}?.removeEventListener("wheel",stop)
  }, [])
  ${guard}
  return <nav ref={host}>${children}</nav>
}`,
})
const parent = {
  path: "Panel.tsx",
  code: 'import {Strip} from "./ui/Strip"; export function Panel(){return <Strip show={true} />}',
}
const unrelated = {
  path: "independent.tsx",
  code: 'import {createRoot} from "react-dom/client";function Home(){return <main/>} createRoot(mount).render(<Home/>)',
}
const labels = '{name() ? "yes" : badge() ? "details" : "no"}'

test("all label choices in a nested component lead to the same listener cleanup", async () => {
  const check = (target: string) => verifyRefsLifecycle([unrelated, parent, strip(target, labels)], { enabledRuleIds })
  const broken = await check("host.current")
  const stale = broken.findings.filter((f) => f.code === code)
  expect(stale).toHaveLength(1)
  expect(stale[0]).toMatchObject({ component: "Strip", file: path, line: 10, severity: "warning", level: "smt-proved" })
  expect(stale[0]?.counterexample).toContain("unmount detaches it -> cleanup reads null")
  const receipt = broken.receipts.find((r) => r.ruleId === ruleId && r.engine === "bayleaf")
  expect(verifyEngineReceipt(receipt, ruleId, ["bayleaf"])).toMatchObject({ ok: true, meta: { projection: "violated" } })
  const fixed = await check("captured")
  expect(fixed.findings.filter((f) => f.code === code)).toEqual([])
  expect(fixed.proved).toContainEqual(expect.objectContaining({ ruleId, file: path, line: 5, level: "smt-proved" }))
})

test("a file filter retains explicit renderer inputs through a re-export", async () => {
  const mount = (show: boolean) => ({
    path: "main.tsx",
    code: `import {createRoot} from "react-dom/client";import {Strip} from "./barrel";createRoot(mount).render(<Strip show={${show}}/>)`,
  })
  const files = (show: boolean) => [
    unrelated,
    mount(show),
    { path: "barrel.ts", code: 'export {Strip} from "./ui/Strip"' },
    strip("host.current", "label", "if (!show) return null"),
  ]
  const opts = { enabledRuleIds, onlyFiles: new Set([path]) }
  const shown = await verifyRefsLifecycle(files(true), opts)
  expect(shown.findings).toContainEqual(expect.objectContaining({ code, file: path, line: 10, severity: "warning" }))
  const inputs = files(false)
  const hidden = await verifyRefsLifecycle(inputs, opts)
  const tree = await sharedSourceTree(inputs, opts)
  expect(tree?.incomplete).toEqual([])
  expect(tree?.paths.map((p) => [p.root.component.name, p.hosts.length])).toEqual([["Strip", 0]])
  expect(hidden.findings.filter((f) => f.code === code)).toEqual([])
})

test("a choice before the return and writes in the return remain part of the proof", async () => {
  for (const component of [strip("host.current", labels, "if (!visible()) return null"), strip("host.current", '{visible() ? (host.current = null) : "text"}')]) {
    const result = await verifyRefsLifecycle([component], { enabledRuleIds })
    expect(result.findings.filter((f) => f.code === code).map((f) => f.severity)).toEqual(["inconclusive"])
    expect(result.proved.some((p) => p.ruleId === ruleId)).toBe(false)
  }
})

test("a separate entry running out of work during cleanup cannot hide a listener", async () => {
  const heavy = {
    path: "Expensive.tsx",
    code: `import {useEffect} from "react"
    export function Other(){
      useEffect(()=>()=>{let value=0;${Array.from({ length: 8 }, (_, i) => "if(choice" + i + "()) value += 1;").join("")}return value}, [])
      return <div/>
    }`,
  }
  const report = await verifyRefsLifecycle([heavy, strip("host.current", "label")], { enabledRuleIds, maxStateCells: 8000 })
  expect(report.checked).toContainEqual(expect.objectContaining({ ruleId, incomplete: true, reasons: expect.arrayContaining([expect.stringContaining("maxStateCells")]) }))
  expect(report.findings).toContainEqual(expect.objectContaining({ code, file: path, line: 10, severity: "warning", level: "smt-proved" }))
})
