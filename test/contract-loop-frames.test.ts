import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/path.ts"
const check = (code: string) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false })
const source = String.raw`type Counter = { i:number; used:Map<number,string>; trail:number[] }
function tag(s:Counter):Counter {
  let out:Counter={...s}
  out.used.set(s.i,"set")
  return out
}
function forward(s:Counter):Counter {
  return tag(s)
}
function mark(s:Counter):Counter {
  //@ ensures Object.is(\result.i,s.i)
  return forward(s)
}
function scan(s:Counter):Counter {
  //@ ensures Object.is(\result.i,s.i)
  let p=s
  let pending=1
  while(pending > 0) {
    //@ invariant Object.is(p.i,s.i)
    //@ decreases pending
    if(p.trail.length === 0 || p.trail[0] === undefined) return p
    p=tag(p)
    pending=0
  }
  return p
}
export function complete(s:Counter):Counter {
  //@ ensures Object.is(\result.i,s.i)
  const a=scan(s)
  const b=mark(a)
  if(b.trail.length===0) return {...b,i:s.i}
  return b
}
`

const helpers = ["mark", "scan"]
it("checks a method after an early-return loop with live map aliases", async () => {
  const ok = await check(source)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions?.toSorted()).toEqual(["complete", ...helpers])
  expect(ok.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  for (const name of ["SpCheckedFrame1", "complete"]) {
    expect(ok.members).toContainEqual(expect.objectContaining({ name: "SP_Path_Order." + name, kind: "correctness", outcome: "Correct" }))
  }
  expect(ok.dfySource).toContain(":= SpCheckedFrame1(")
  expect(ok.dfySource).toMatch(/invariant \(\|spCallLocal_\d+\.trail\| <= 4294967295\)/)
  expect(ok.dfySource).toMatch(/invariant !\(spCallReady_\d+\)/)
})

it("rejects a wrong cursor after the call and replays the empty path", async () => {
  const bad = await check(source.replace("...b,i:s.i", "...b,i:1"))
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions?.toSorted()).toEqual(helpers)
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ filePath, line: 27, functionName: "complete", ruleId: "ts/contract-violation", level: "smt-proved" })
  expect(bad.counterexamples[0]).toMatchObject({ functionName: "complete", line: 27, replayed: true, confirmedObligation: true })
  expect(bad.counterexamples[0]?.bindings).toBe('s = {"i": 0, "used": new Map([]), "trail": []}, result = {"i": 1, "used": new Map([[0, "set"]]), "trail": []}')
  const s = { i: 0, used: new Map<number, string>(), trail: [] as number[] }
  const b = { ...s }
  b.used.set(s.i, "set")
  const changed = b.trail.length === 0 ? { ...b, i: 1 } : b
  expect(s.used.get(0)).toBe("set")
  expect(Object.is(changed.i, s.i)).toBe(false)
})
