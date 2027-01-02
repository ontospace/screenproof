import { expect, test } from "bun:test"
import { verifyReactTreeDeep, verifyRefsLifecycle } from "../src/verify/deep/react-tree"
import { getFrameworkPlugin } from "../src/frameworks"

const rule = "deep/react/react-cleanup-stale-ref-read"
const slot = {
  path: "Slot.tsx",
  code: `import {useEffect,useRef} from "react"
export function Slot(){
  const element=useRef(null)
  useEffect(()=>{ const captured=element.current; return ()=>{console.log(captured)} },[])
  return <div ref={element} />
}`,
}
const crash = {
  path: "Broken.tsx",
  code: `import React from "react"
export function Broken(){throw new Error("no render");return <div/>}`,
}

test("a failed sibling root preserves the exact independent proof and an incomplete rule summary", async () => {
  const report = await verifyRefsLifecycle([slot, crash])
  expect(report.proved).toContainEqual(expect.objectContaining({ file: slot.path, ruleId: rule, level: "smt-proved" }))
  expect(report.checked).toContainEqual(expect.objectContaining({ ruleId: rule, incomplete: true, level: "unverified" }))
})

test("a failed root can still reference a proved subject through a barrel", async () => {
  const related = { ...crash, code: 'import {Slot} from "./ui";\n' + crash.code.replace("<div/>", "<Slot/>") }
  const report = await verifyRefsLifecycle([slot, { path: "ui.ts", code: 'export {Slot} from "./Slot"' }, related])
  expect(report.proved.filter((p) => p.ruleId === rule)).toEqual([])
  expect(report.checked).toContainEqual(expect.objectContaining({ ruleId: rule, incomplete: true }))
  expect(report.findings).toContainEqual(expect.objectContaining({ file: slot.path, code: rule.slice("deep/react/".length), severity: "inconclusive" }))
})

test("the React plugin carries the check coverage and the proof independently", async () => {
  const files = [slot, crash]
  const paths = files.map((f) => f.path)
  const result = await getFrameworkPlugin("react")!.verify!({
    codeFiles: files,
    tsxFiles: files,
    allProjectPaths: paths,
    project: { rootDir: "/", files: paths, readFile: (p) => files.find((f) => f.path === p)?.code },
    enabledRuleIds: new Set([rule]),
    skipSmt: false,
  })
  expect(result.proved).toContainEqual(expect.objectContaining({ file: slot.path, ruleId: rule }))
  expect(result.trustBoundary).toContainEqual(expect.objectContaining({ surface: rule + " render coverage" }))
})

test("selecting a React proof keeps imported components and excludes unrelated obligations", async () => {
  const bad = {
    path: "App.tsx",
    code: 'import {Editor} from "./Editor";export const App=({userId}:{userId:number})=><Editor userId={userId}/>',
  }
  const editor = {
    path: "Editor.tsx",
    code: 'import {useState} from "react";export const Editor=({userId}:{userId:number})=>{const [draft]=useState(userId);return <input value={String(draft)}/>}',
  }
  const identity = "deep/react/identity-leak-missing-key"
  const files = [slot, bad, editor]
  const selected = await verifyReactTreeDeep(files, { enabledRuleIds: new Set([identity]) })
  expect(selected.findings).toContainEqual(expect.objectContaining({ code: "identity-leak-missing-key", level: "smt-proved", file: bad.path }))
  expect(selected.checked.map((c) => c.ruleId)).toEqual([identity])
  expect(selected.receipts.length).toBeGreaterThan(0)
  expect(selected.receipts.every((r) => r.ruleId === identity)).toBe(true)
  const filtered = await verifyReactTreeDeep(files, { enabledRuleIds: new Set([rule]) })
  expect(filtered.checked.map((c) => c.ruleId)).toEqual([rule])
  expect(filtered.proved).toContainEqual(expect.objectContaining({ file: slot.path, ruleId: rule, level: "smt-proved" }))
  expect(filtered.receipts.some((r) => r.ruleId === identity)).toBe(false)
  const group = await verifyReactTreeDeep(files, { enabledRuleIds: new Set(["deep/react/*"]) })
  expect(group.checked.map((c) => c.ruleId)).toEqual(expect.arrayContaining([rule, identity]))
  expect(group.findings.filter((f) => f.code === "identity-leak-missing-key")).toEqual([...selected.findings])
})
