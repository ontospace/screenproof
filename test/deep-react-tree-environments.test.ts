import { test, expect } from "bun:test"
import { verifyReconcileHydration } from "../src/verify/deep/react-tree"

const id = "deep/react/react-hydration-nondeterministic-render"
const run = async (code: string, closed = false) => verifyReconcileHydration([{ path: "App.tsx", code }], closed ? {} : { renderEnvironment: "both" })
test("hydration is a relation across clock values, including equal fixed samples", async () => {
  const result = await run('export function Widget(){return <strong>{Date.now() < 5 ? "earlier" : "later"}</strong>}')
  expect(result.findings.filter((f) => f.severity === "error").some((f) => f.counterexample?.includes("earlier") && f.counterexample?.includes("later"))).toBe(true)
  const synchronized = await run('export function Widget({clock}:{clock:number}){return <strong>{clock < 5 ? "earlier" : "later"}</strong>}')
  expect(synchronized.findings).toEqual([])
  expect(synchronized.proved.some((p) => p.ruleId === id)).toBe(true)
}, 30000)
test("closed hydration uses the exact props passed by the renderer", async () => {
  const app = (show: boolean) => `import {hydrateRoot} from "react-dom/client"
 function Widget({show}:{show:boolean}){return <strong>{show ? Date.now() : "fixed"}</strong>}
 hydrateRoot(root,<Widget show={${show}}/>)`
  const bad = await run(app(true), true)
  expect(bad.findings.some((f) => f.severity === "error")).toBe(true)
  const good = await run(app(false), true)
  expect(good.findings).toEqual([])
  expect(good.proved.some((p) => p.ruleId === id)).toBe(true)
}, 30000)
test("repeated reads of one browser storage key are related", async () => {
  const safe = await run(`export function Widget(){
   const same=typeof window==="undefined" || window.localStorage.getItem("k")===localStorage.getItem("k")
   return <div>{same?"yes":"no"}</div>
 }`)
  expect(safe.findings).toEqual([])
  expect(safe.proved.some((p) => p.ruleId === id)).toBe(true)
}, 30000)
test("tree budget exhaustion is reported per dependent rule without a proof", async () => {
  const result = await verifyReconcileHydration(
    [{ path: "App.tsx", code: `export function List(){const rows=["a","b","c"];return <div>{rows.map(x=><span key={x}>{x}</span>)}</div>}` }],
    { maxStateCells: 1 }
  )
  expect(result.checked?.some((r) => r.incomplete && r.reasons?.some((reason) => reason.includes("maxStateCells")))).toBe(true)
  expect(result.proved).toEqual([])
})

test("paired host entries compare the actual server and first client props across modules", async () => {
  const pair = async (message: string) =>
    verifyReconcileHydration([
      { path: "Card.tsx", code: "export function Card({text}:{text:string}){return <b>{text}</b>}" },
      { path: "server.tsx", code: 'import {renderToString} from "react-dom/server";import {Card} from "./Card";export const html=renderToString(<Card text="server"/>)' },
      {
        path: "client.tsx",
        code: `import {hydrateRoot} from "react-dom/client";import {Card} from "./Card";hydrateRoot(document.getElementById("app"),<Card text="${message}"/>)`,
      },
    ])
  const bad = await pair("client")
  expect(bad.findings.filter((f) => f.code === "react-hydration-nondeterministic-render")).toContainEqual(
    expect.objectContaining({ severity: "error", counterexample: expect.stringContaining("server") })
  )
  const good = await pair("server")
  expect(good.findings).toEqual([])
  expect(good.proved.some((p) => p.ruleId === id)).toBe(true)
}, 30000)
