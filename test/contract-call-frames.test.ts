import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/frames.ts"
const verify = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath, backend: "native", resolveImports: false })
const chain = String.raw`type Mark = "done" | "unknown"
type Page = { offset:number, seen:Map<number,Mark> }
function write(p:Page,at:number):Page {
  //@ ensures Object.is(\result.offset,at)
  //@ ensures \result.seen.get(at) === "done"
  let next:Page={...p,offset:at}
  next.seen.set(at,"done")
  return next
}
function inner(p:Page,at:number):Page {
  //@ ensures Object.is(\result.offset,at)
  //@ ensures \result.seen.get(at) === "done"
  return write(p,at)
}
function outer(p:Page,at:number):Page {
  //@ ensures Object.is(\result.offset,at)
  //@ ensures \result.seen.get(at) === "done"
  return inner(p,at)
}
export function latest(p:Page,first:number,last:number):Page {
  //@ ensures Object.is(\result.offset,last)
  //@ ensures \result.seen.get(last) === "done"
  const row=outer(p,first)
  return outer(row,last)
}`

it("proves one checked frame under arbitrary allocation IDs and applies it at two call sites", async () => {
  const ok = await verify(chain)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions?.toSorted()).toEqual(["inner", "latest", "outer", "write"])
  expect(ok.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  expect(ok.dfySource.match(/method SpCheckedFrame\d+\(/g)).toHaveLength(1)
  expect(ok.dfySource.match(/:= SpCheckedFrame1\(/g)).toHaveLength(2)
  expect(ok.members).toContainEqual(expect.objectContaining({ name: "SP_Frames_Order.SpCheckedFrame1", kind: "correctness", outcome: "Correct" }))
  expect(ok.members).toContainEqual(expect.objectContaining({ name: "SP_Frames_Order.latest", kind: "correctness", outcome: "Correct" }))
})

it("refutes a different final argument and attributes the witness to its caller", async () => {
  const wrong = await verify(chain.replace("outer(row,last)", "outer(row,first)"))
  expect(wrong.status, JSON.stringify(wrong.findings)).toBe("sat")
  expect(wrong.verifiedFunctions?.toSorted()).toEqual(["inner", "outer", "write"])
  expect(wrong.receipt).toBeUndefined()
  expect(wrong.findings[0]).toMatchObject({
    filePath,
    line: 20,
    functionName: "latest",
    ruleId: "ts/contract-violation",
    level: "property-checked",
    counterexample: expect.stringMatching(/first = 0, last = -0,/),
  })
  expect(wrong.counterexamples[0]).toMatchObject({ functionName: "latest", confirmedObligation: true, replayed: true })
  const write = (p: { offset: number; seen: Map<number, string> }, at: number) => {
    const next = { ...p, offset: at }
    next.seen.set(at, "done")
    return next
  }
  const initial = { offset: -0, seen: new Map<number, string>() }
  const changed = write(write(initial, 0), 0)
  expect(changed.seen).toBe(initial.seen)
  expect(changed.seen.get(-0)).toBe("done")
  expect(Object.is(changed.offset, -0)).toBe(false)
})

const withAlias = chain.replace("const row=outer(p,first)", 'const alias=p.seen; const row=outer(p,first);\n  //@ assert alias.get(first) === "done"')

it("proves a later read through a live map alias after an earlier frame", async () => {
  const ok = await verify(withAlias)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions?.toSorted()).toEqual(["inner", "latest", "outer", "write"])
  expect(ok.receipt?.status).toBe("verified")
})

it("rejects a broken nested write even when its enclosing result is unchanged", async () => {
  const bad = await verify(withAlias.replace('next.seen.set(at,"done")', 'next.seen.set(at,"unknown")'))
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions).not.toContain("latest")
  expect(bad.findings).toContainEqual(expect.objectContaining({ filePath, line: 3, functionName: "write", ruleId: "ts/contract-violation", level: "property-checked" }))
  expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "write", confirmedObligation: true, replayed: true }))
  expect(bad.receipt).toBeUndefined()
})
