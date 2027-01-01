import { test, expect } from "bun:test"
import { verifyIdentityLeak, verifyReconcileHydration } from "../src/verify/deep/react-tree"

const identity = "identity-leak-missing-key"
const control = "controlled-uncontrolled-transition"
const keys = "react-unstable-or-duplicate-key"
const position = "react-index-key-stateful-list"
const source = (body: string) => [{ path: "surface.tsx", code: `import {useState} from "react";${body}` }]
test("state retention follows arbitrary prop names, direct keys and host keys", async () => {
  const probe = async (key: string) =>
    verifyIdentityLeak(
      source(`
 function Draft({text}:{text:number}){const [label]=useState(text);return <span>{label}</span>}
 export function Page({volume}:{volume:number}){return <main ${key}><Draft text={volume}/></main>}
 `)
    )
  const lost = await probe("")
  expect(lost.findings).toContainEqual(expect.objectContaining({ code: identity, level: "smt-proved", counterexample: expect.stringContaining("fresh mount") }))
  const keyed = await probe("key={volume}")
  expect(keyed.findings).toHaveLength(0)
  expect(keyed.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + identity, level: "smt-proved" }))
  const collision = await probe("key={volume%17}")
  expect(collision.findings).toContainEqual(expect.objectContaining({ code: identity, level: "smt-proved" }))
}, 30000)
test("mode changes require a retained host and a reachable second commit", async () => {
  for (const [body, bug] of [
    ["export function P({text}:{text?:string}){return <input value={text}/>}", true],
    ["export function P({text}:{text?:string}){return <input key={text===undefined?'empty':'live'} value={text}/>}", false],
    ["export function P({text}:{text?:string}){const [v]=useState(text);return <input value={v}/>}", false],
    ["export function P(){const [v,set]=useState(undefined);return <input value={v} onChange={e=>set(e.target.value)}/>}", true],
    ["export function P(){const [v,set]=useState('');return <input value={v} onChange={e=>set(e.target.value)}/>}", false],
    ["export function P({active}:{active?:boolean}){return <input type='checkbox' checked={active}/>}", true],
    ["export function P({text}:{text?:string}){return <input type='checkbox' checked={false} value={text}/>}", false],
  ] as const) {
    const result = await verifyIdentityLeak(source(body))
    expect(result.findings.filter((f) => f.code === control && f.severity === "error").length > 0, body).toBe(bug)
    expect(
      result.findings.some((f) => f.severity === "inconclusive"),
      body
    ).toBe(false)
  }
}, 30000)
test("a fixed literal and a guarded singleton cannot witness an invented reorder or duplicate", async () => {
  for (const code of [
    "export function Panel(){return [1,2].map((item,i)=><input key={i} value={item}/>)}",
    "export function Panel({rows}:{rows:string[]}){if(rows.length!==1)return null;return rows.map((s,i)=><input key='fixed' value={s}/>)}",
    "export function Panel({rows}:{rows:[string]}){return rows.map((s,i)=><input key={i} value={s}/>)}",
  ]) {
    const report = await verifyReconcileHydration(source(code))
    expect(
      report.findings.filter((f) => f.code === keys || f.code === position),
      code
    ).toHaveLength(0)
  }
}, 30000)
test("an unrestricted mapping can collide beyond the first adjacent positions", async () => {
  const probe = async (expr: string) =>
    verifyReconcileHydration(
      source(`
 export function Options({rows}:{rows:{sku:number}[]}){
   return <ol>{rows.map((row,index)=><li key={${expr}}>{row.sku}</li>)}</ol>
 }`)
    )
  for (const key of ["index % 4", "row.sku % 2", "42"]) {
    const bad = await probe(key)
    expect(bad.findings, key).toContainEqual(expect.objectContaining({ code: keys, severity: "error", level: "smt-proved" }))
  }
  const good = await probe("row.sku")
  expect(good.findings.filter((f) => f.code === keys)).toEqual([])
  expect(good.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + keys, detail: expect.stringContaining("SameValueZero") }))
  const literal = await verifyReconcileHydration(source(`export function Options(){return <ol>{[0,-0].map(v=><li key={v}>{v}</li>)}</ol>}`))
  expect(literal.findings).toContainEqual(expect.objectContaining({ code: keys, severity: "error" }))
}, 30000)
