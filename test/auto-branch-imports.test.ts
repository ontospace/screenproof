import { expect, test } from "bun:test"
import { runAutoProofs, replayBranchInputs } from "../src/verify"
const rule = "ts/unreachable-or-assertion-fail"
const options = { enabledRuleIds: new Set([rule]), explainBranches: true as const, onlyFiles: new Set(["x.ts"]) }
const path = "x.ts"
const check = (code: string, files: { path: string; code: string }[] = []) => runAutoProofs([{ path, code }, ...files], options)

test("an actual runtime import read explains a missing iterator and prevents invented executions", async () => {
  const code = 'import {values as entries} from "./list"\nexport function test(){const rows=[...entries]; if(rows.length>0)return true;return false}'
  const unbound = await check(code)
  const reason = 'unresolved runtime import "./list" bound as entries at /x.ts:1'
  expect(unbound.findings).toEqual([expect.objectContaining({ location: "x.ts:2", severity: "inconclusive", message: expect.stringContaining(reason) })])
  expect(unbound.trustBoundary).toContainEqual(expect.objectContaining({ surface: "auto-proof:branch-import", reason }))
  expect(unbound.branches?.map((b) => b.status)).toEqual(["inconclusive", "inconclusive"])
  expect(unbound.proved).toEqual([])
  const yes = await check(code, [{ path: "list.ts", code: "export const values=[1]" }])
  expect(yes.branches?.map((b) => b.status)).toEqual(["reachable", "unreachable"])
  const no = await check(code, [{ path: "list.ts", code: "export const values=[]" }])
  expect(no.findings).toContainEqual(expect.objectContaining({ location: "x.ts:2", severity: "error", level: "static-ir-proved" }))
  expect(no.branches?.map((b) => b.status)).toEqual(["unreachable", "reachable"])
})

test("namespace, callback, and indirect imports require actual bindings even when the return value is unused", async () => {
  for (const [declaration, call] of [
    ['import * as api from "./api"', "const fn=api.touch;fn(()=>n++)"],
    ['import {touch} from "./api"', "touch(()=>n++)"],
    ['import board from "./api"', "board.on(()=>n++)"],
  ] as const) {
    const code = declaration + "; export function f(){let n=0;" + call + ";if(n>0)return 1;return 0}"
    const report = await check(code)
    expect(report.findings.some((f) => f.severity === "error")).toBeFalse()
    expect(report.branches?.every((b) => b.status === "inconclusive" && b.reason.includes('unresolved runtime import "./api"'))).toBeTrue()
    const [trace] = await replayBranchInputs([{ path, code }], [{ file: path, exportName: "f", args: [] }])
    expect(trace?.completion).toBe("inconclusive")
    expect(trace?.reached).toEqual([])
    expect(trace?.incomplete.some((b) => b.reason.includes('unresolved runtime import "./api"'))).toBeTrue()
  }
})

test("shadowed and short-circuited imports leave an independent contradiction intact", async () => {
  const code = 'import {ping} from "unbound";export function f(ping:number){if(ping===4 && ping===5)return 1;return 0}export function g(){false && ping(); if(false)return 0}'
  const result = await check(code)
  expect(result.trustBoundary.some((b) => b.surface === "auto-proof:branch-import")).toBeFalse()
  expect(result.findings.filter((f) => f.severity === "error")).toHaveLength(2)
  expect(result.branches?.map((b) => b.status)).toEqual(["unreachable", "reachable", "unreachable", "reachable"])
})

test("a replay stops at a missing primitive read, preserving already observed control flow", async () => {
  const code = 'import {limit} from "config";export function f(x:boolean){ if(x)return;const n=limit;if(true)return n }'
  const traces = await replayBranchInputs(
    [{ path, code }],
    [true, false].map((x) => ({ file: path, exportName: "f", args: [x] }))
  )
  expect(traces.map((t) => t.completion)).toEqual(["returned", "inconclusive"])
  expect(traces.map((t) => t.reached.map((b) => b.condition))).toEqual([["x"], ["x"]])
  expect(traces[1]?.incomplete.map((b) => b.reason)).toEqual(Array(2).fill('unresolved runtime import "config" bound as limit at /x.ts:1'))
})

test("repeated import gaps group exact arms without hiding independent failures", async () => {
  const code = [
    'import {read} from "missing"',
    "export function a(){ if(false)return 0; const data=[...read()]; if(data.length)return 1; if(data.includes(1))return 2; return 0 }",
    "export function b(){ const rows=[...read()]; if(rows.length>3)return 4;return 5 }",
    "export function c(ok:boolean){if(ok)return 6;return 7}",
  ].join("\n")
  const report = await check(code)
  const independent = report.findings.filter((f) => f.severity === "error")
  expect(independent).toEqual([expect.objectContaining({ location: "x.ts:2", level: "static-ir-proved" })])
  const reduced = report.findings.filter((f) => f.severity === "inconclusive")
  expect(reduced).toHaveLength(1)
  const lines = code.split("\n")
  expect(reduced[0]?.meta?.branchSites).toEqual(
    ["data.length", "data.includes(1)", "rows.length>3"].map((condition, i) => {
      const line = i === 2 ? 3 : 2
      return { location: "x.ts:" + line, column: lines[line - 1]!.indexOf(condition) + 1, condition, arms: ["then"] }
    })
  )
  expect(report.branches?.filter((b) => b.location === "x.ts:4").map((b) => b.status)).toEqual(["reachable", "reachable"])
  const baseline = await runAutoProofs([{ path, code }], { enabledRuleIds: options.enabledRuleIds })
  expect(baseline.findings).toEqual(report.findings)
})
