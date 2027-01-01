import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const unreachable = "ts/unreachable-or-assertion-fail"
const division = "ts/div-by-zero"
const inspect = async (code: string) =>
  runAutoProofs([{ path: "entry.ts", code }], {
    enabledRuleIds: new Set([unreachable, division]),
    smtTimeoutMs: 4000,
  })

describe("strict numeric comparisons with opaque operands", () => {
  test("a stable binding cannot equal two distinct numbers, and either sign of zero matches zero", async () => {
    const result = await inspect(`export function classify(token: unknown) {
  if (token !== 0) return "other"
  if (token === 1) return "one"
  if (-0 === token) return "zero"
  return "fallback"
}`)
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        code: unreachable,
        location: "entry.ts:3",
        severity: "error",
        level: "smt-proved",
      })
    )
    expect(result.findings.some((f) => f.location === "entry.ts:4")).toBe(false)
  })
  test("a new write and loose equality do not inherit strict numeric exclusions", async () => {
    const code = `export function read(value: unknown, changed: unknown) {
  if (value != 0) return 0
  if (value !== 0) return 1
  value = changed
  if (1 === value) return 2
  return 3
}`
    const read = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + "\nreturn read")()
    expect(read("0", 1)).toBe(1)
    expect(read(-0, 1)).toBe(2)
    expect(read(0, NaN)).toBe(3)
    const result = await inspect(code)
    expect(result.findings).toEqual([])
    expect(result.proved).toEqual([])
  })
})

test("large sibling partitions retain later writes and prove the final guard", async () => {
  // The four independent allocations create 16 stores with different
  // object identities. The straight-line updates used to starve the tail.
  const code = `export function route(a:boolean,b:boolean,c:boolean,d:boolean,x:number,y:number) {
  const aa=a?{}:[], bb=b?{}:[], cc=c?{}:[], dd=d?{}:[]
  let offset=0; ${"offset += 1;".repeat(550)}
  if (x > 12) return 0
  if (x > 999) return 1
  if (y > 999) return offset
  if (y === 0) return 0
  return 1 / y
}`
  const result = await inspect(code)
  expect(result.findings).toHaveLength(1)
  expect(result.findings[0]).toMatchObject({ code: unreachable, severity: "error", level: "smt-proved", location: "entry.ts:5" })
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: division, subject: "entry.ts:8", level: "smt-proved" }))
}, 15000)

test("a successful sibling cannot discharge an opaque divisor or a cancelled analysis", async () => {
  const code = `export function guarded(weight:number) {
  if (weight === 0) return 0
  return 1 / weight
}
export function external(getWeight:()=>number) {
  return 1 / getWeight()
}`
  const result = await inspect(code)
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: division, subject: "entry.ts:3", level: "smt-proved" }))
  expect(result.findings).toContainEqual(expect.objectContaining({ code: division, location: "entry.ts:6", severity: "inconclusive" }))
  expect(result.proved.some((p) => p.subject === "entry.ts:6")).toBe(false)
  const cancelled = await runAutoProofs([{ path: "entry.ts", code }], { signal: AbortSignal.abort() })
  expect(cancelled.proved).toEqual([])
  expect(cancelled.trustBoundary[0]?.surface).toBe("auto-proof:cancelled")
})
