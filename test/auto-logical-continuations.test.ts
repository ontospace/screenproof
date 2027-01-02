import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { lowerProgram } from "../src/verify/auto-proof/float-program"
import { createDataflowProgram } from "../src/verify/ts-dataflow"
import * as ts from "../src/lang/ts"

const path = "src/input.ts"
const rule = "ts/div-by-zero"
const lower = async (code: string) => {
  const p = await createDataflowProgram(ts, [{ code, path }])
  const f = p.getSourceFile(path)!
  return (await lowerProgram(p, [f], new Set([f]), { enabledRuleIds: new Set([rule]) })).model
}

test("a long chain of conjunctions joins the continuing edge before evaluating the next operand", async () => {
  const pairs = Array.from({ length: 18 }, (_, i) => ["x" + i, "y" + i])
  const args = pairs
    .flat()
    .map((x) => x + ":boolean")
    .join(",")
  const guard = pairs.map(([a, b]) => "(" + a + " && " + b + ")").join(" || ")
  const code = `export function check(${args}){
  const ok = ${guard}
  return 3 / (ok ? 1 : 2)
 }`
  const m = await lower(code)
  expect(m.exhausted).toBe(false)
  expect(m.obligations.some((o) => o.code === rule)).toBe(true)
  expect(m.obligations.every((o) => !o.state.gaps.size)).toBe(true)
})

test("short circuit keeps left identities, actual writes, signed zero and throw paths", async () => {
  const sources = {
    safe: `export function check(a:boolean,b:boolean,c:boolean,d:boolean,e:boolean){
    let writes=0
    const box={n:3}
    const kept = (a&&b || c&&d || e) ? box : null
    const result = kept ?? (writes++,box)
    return 9 / ((result===box && writes===(kept?0:1)) ? 1 : 0)
  }`,
    unsafe: `export function check(a:boolean,b:boolean,c:boolean,d:boolean,e:boolean){
    let writes=0
    const kept = (a&&b || c&&d || e) ? -0 : null
    const zero=kept ?? (writes++,1)
    return 9 / (Object.is(zero,-0) && !writes ? 0 : 1)
  }`,
    caught: `export function check(a:boolean,b:boolean,c:boolean,d:boolean,e:boolean){
    function stop(){throw new Error()}
    try { (a&&b || c&&d || e) && stop() } catch { return 1/0 }
    return 2
  }`,
  }
  const res = await runAutoProofs(
    Object.entries(sources).map(([key, code]) => ({ path: "src/" + key + ".ts", code })),
    { enabledRuleIds: new Set([rule]) }
  )
  expect(res.proved).toContainEqual(expect.objectContaining({ ruleId: rule, subject: "src/safe.ts:6" }))
  for (const location of ["src/unsafe.ts:5", "src/caught.ts:3"]) expect(res.findings).toContainEqual(expect.objectContaining({ code: rule, location, severity: "error" }))
})
