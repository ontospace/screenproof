import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const div = "ts/div-by-zero"
const bounds = "ts/bounds-out-of-range"
const dead = "ts/unreachable-or-assertion-fail"
const inspect = async (...lines: string[]) => runAutoProofs([{ path: "calls.ts", code: lines.join("\n") }], { enabledRuleIds: new Set([div, bounds, dead]) })

test("exclusively local helpers receive their callers' arguments and path conditions", async () => {
  const safe = await inspect(
    "const divide=(a:number,b:number)=>a/b",
    "function inner(x:number){return divide(1,x)}",
    "export function start(n:number){if(n===0)return 1;return inner(n)}",
    "export function other(){return inner(3)}"
  )
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: div, subject: "calls.ts:1" }))
  const mixed = await inspect(
    "const divide=(a:number,b:number)=>a/b",
    "function inner(x:number){return divide(1,x)}",
    "export function first(){return inner(2)}",
    "export function second(){return inner(0)}"
  )
  expect(mixed.findings).toContainEqual(expect.objectContaining({ code: div, location: "calls.ts:1", severity: "error" }))
  expect(mixed.proved.filter((p) => p.ruleId === div)).toEqual([])
})

test("guarded index reads use the caller's heap and preserve failing call paths", async () => {
  for (const step of [0, 1]) {
    const result = await inspect(
      "function read(xs:number[],i:number){return xs[i]}",
      "export function first(){const xs=[4];return read(xs,0)}",
      "export function last(){const xs=[8,5];return read(xs,1+" + step + ")}"
    )
    if (step) expect(result.findings).toContainEqual(expect.objectContaining({ code: bounds, location: "calls.ts:1", severity: "error" }))
    else {
      expect(result.findings).toEqual([])
      expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: bounds, subject: "calls.ts:1" }))
    }
  }
})

test("aliases, re-exports and escaped functions keep an open entry", async () => {
  for (const expose of [
    "export { divide as external }",
    "export default divide",
    "export const api={divide}",
    "export const alias=divide",
    "export function get(){return divide}",
  ]) {
    const result = await inspect("function divide(n:number){return 1/n}", "export function local(){return divide(2)}", expose)
    expect(result.findings).toContainEqual(expect.objectContaining({ code: div, location: "calls.ts:1", severity: "error" }))
  }
})

test("helper guards and sibling uses are combined across calls without merging shadow declarations", async () => {
  const r = await inspect(
    "function branch(n:number){if(n===0)return 5;else return 1/n}",
    "export function positive(){return branch(1)}",
    "export function zero(){return branch(0)}",
    "export function scoped(){const branch=(n:number)=>1/n;return branch(0)}"
  )
  expect(r.findings.map((f) => [f.location, f.code, f.severity])).toEqual([["calls.ts:4", div, "error"]])
  expect(r.proved).toContainEqual(expect.objectContaining({ ruleId: div, subject: "calls.ts:1" }))
})
