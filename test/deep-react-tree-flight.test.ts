import { test, expect } from "bun:test"
import { verifyReconcileHydration } from "../src/verify/deep/react-tree/reconcile-hydration"

const code = "react-flight-non-serializable-prop"
const render = async (attrs: string, setup = "", children = "") =>
  verifyReconcileHydration([
    { path: "Widget.tsx", code: '"use client";export function Widget(props:Record<string,unknown>){return <div/>}' },
    { path: "Server.tsx", code: `import {Widget} from "./Widget";export function Server(){${setup}return <Widget ${attrs}>${children}</Widget>}` },
  ])
// Exercised against renderToReadableStream({payload}, {}) with the React 19
// server encoder. Bad entries must be rejected even through nested containers.
test("Flight rejects local symbols, weak collections, functions in Map keys, Set members, and promises", async () => {
  const result = await render(`
   m={new Map([[()=>false,1]])}
   s={new Set([() => 1])}
   weak={new WeakSet()}
   local={Symbol("name")}
   regex={/test/g}
   p={Promise.resolve(()=>1)}
  `)
  const errors = result.findings.filter((f) => f.code === code && f.severity === "error")
  expect(errors.map((f) => f.message.split(" as ")[1]?.split(" ")[0]).sort()).toEqual(["local", "m", "p", "regex", "s", "weak"])
  expect(errors.every((e) => e.level === "smt-proved")).toBe(true)
  expect(result.proved.some((p) => p.ruleId === "deep/react/" + code)).toBe(false)
}, 60000)

test("Flight replays SameValueZero overwrites, mutating Maps, reference graphs, registered symbols and typed data", async () => {
  const result = await render(
    `
  overwritten={new Map([[-0,()=>1],[+0,123]])}
  deleted={rows}
  cyclic={node}
  complex={new Map([[{id:1},new Set([new Date(0),Symbol.for("token")])]])}
  bits={new Uint8Array([65])}
  numbers={[undefined,987n,Infinity,NaN]}
  task={Promise.resolve([1])}
 `,
    `const rows=new Map([["row",()=>false]]);rows.delete("row");rows.set("row",true);const node:any={};node.self=node;`,
    "<span>hello</span>"
  )
  expect(result.findings.filter((f) => f.code === code)).toEqual([])
  expect(result.proved.filter((p) => p.ruleId === "deep/react/" + code)).toHaveLength(8)
}, 60000)

test("a function in a host child crosses the Flight boundary, an opaque iterator is inconclusive", async () => {
  const result = await render("opaque={new Set(unknownItems())}", "", "<button onClick={()=>{}}>click</button>")
  expect(
    result.findings
      .filter((f) => f.code === code)
      .map((f) => f.severity)
      .sort()
  ).toEqual(["error", "inconclusive"])
  expect(result.proved.filter((p) => p.ruleId === "deep/react/" + code)).toEqual([])
}, 30000)

test("a module directive does not export private functions as actions", async () => {
  const result = await verifyReconcileHydration([
    { path: "Widget.tsx", code: '"use client";export function Widget(props:any){return <div/>}' },
    {
      path: "Server.tsx",
      code: `"use server";import {Widget} from "./Widget"; async function local(){} export async function api(){}
  export async function Server(){return <Widget op={api} helper={local}/>} `,
    },
  ])
  expect(result.findings.filter((f) => f.code === code).map((f) => f.message)).toEqual([expect.stringContaining("as helper")])
  expect(result.proved.filter((p) => p.ruleId === "deep/react/" + code)).toHaveLength(1)
}, 30000)
