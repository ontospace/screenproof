import { expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/tagger.ts"
const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { filePath, resolveImports: false, backend: "native" })
const source = String.raw`type Label = "seen" | "unused"
type Row = { cursor:number, tags: Map<number,Label>, colors: Label[] }
function change(s: Row, label:Label):Row {
  //@ ensures Object.is(\result.cursor,s.cursor)
  //@ ensures \result.tags.get(s.cursor) === label
  let next:Row={...s}
  next.tags.set(s.cursor,label)
  return next
}
export function tag(s:Row):Row {
  //@ ensures Object.is(\result.cursor,s.cursor)
  //@ ensures s.tags.get(s.cursor)==="seen"
  const previous=change(s,"unused")
  return change(previous,"seen")
}`

it("checks repeated collection predicates at each actual argument and verifies all frame splits", async () => {
  const ok = await verify(source)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions?.toSorted()).toEqual(["change", "tag"])
  expect(ok.receipt).toMatchObject({ status: "verified", engine: "bayleaf", ruleId: "ts-dafny/contract" })
  expect(ok.dfySource).toContain("ghost predicate SpCollectionRefinement")
  expect(ok.dfySource).toContain("forall spItem: int")
  expect(ok.dfySource).toMatch(/assert SpCollectionRefinement\d+\(spCallArg_\d+\.colors\);/)
  expect(ok.dfySource.match(/assert \{:split_here\} spCallReady_/g)?.length).toBe(2)
  expect(ok.members.filter((m) => m.name === "SP_Tagger_Order.tag" && m.kind === "correctness").every((m) => m.outcome === "Correct")).toBe(true)
})

it("reports the exact caller and changed heap entry after a later frame", async () => {
  const bad = await verify(source.replace('change(previous,"seen")', 'change(previous,"unused")'))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.verifiedFunctions).toEqual(["change"])
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ filePath, line: 10, functionName: "tag", ruleId: "ts/contract-violation" })
  expect(bad.counterexamples[0]).toMatchObject({ functionName: "tag", replayed: true, confirmedObligation: true })
  const s = { cursor: 0, tags: new Map<number, string>() }
  const change = (r: typeof s, label: string) => {
    const next = { ...r }
    next.tags.set(r.cursor, label)
    return next
  }
  change(change(s, "unused"), "unused")
  expect(s.tags.get(0)).toBe("unused")
})
