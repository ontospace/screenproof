import { expect, test } from "bun:test"
import { verifyRefsLifecycle } from "../src/verify/deep/react-tree"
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
