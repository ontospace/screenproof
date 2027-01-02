import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { parseSource } from "../src/lang/ts/client"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { checkSignedRefutation } from "../src/verify/ts-dafny/checked-refutation"
import { createOrderCompiler } from "../src/verify/ts-dafny/order-module"
import { referenceWitness } from "../src/verify/ts-dafny/reference-witness"

const filePath = "src/slots.ts"
const verify = (source: string) => verifyTsModuleWithBayleaf(source, { filePath, backend: "native", resolveImports: false })
const scan = String.raw`type State = { i:number; far:number; marks: Map<number,string> }
function mark(s:State,next:number):State {
  let update:State={...s,i:next}
  update.marks.set(s.i,"read")
  return update
}
function walk(xs:string[],s:State):State {
  //@ requires Number.isSafeInteger(s.i) && 0 <= s.i && s.i <= xs.length
  let p=s
  while (p.i < xs.length && xs[p.i] !== undefined) {
    //@ invariant Number.isSafeInteger(p.i) && s.i <= p.i && p.i <= xs.length
    //@ invariant Object.is(p.far,s.far)
    //@ decreases xs.length - p.i
    p=mark(p,p.i+1)
  }
  return p
}
export function outer(xs:string[],s:State):State {
  //@ requires Number.isSafeInteger(s.i) && 0 <= s.i && s.i <= xs.length
  //@ ensures s.i <= \result.i && \result.i <= xs.length && Object.is(\result.far,s.far)
  return walk(xs,s)
}`

it("proves nested loop frames for the caller and the copied map aliases", async () => {
  const ok = await verify(scan)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.verifiedFunctions?.toSorted()).toEqual(["outer", "walk"])
  expect(ok.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  expect(ok.members).toContainEqual(expect.objectContaining({ name: "SP_Slots_Order.walk", kind: "correctness", outcome: "Correct" }))
  expect(ok.members).toContainEqual(expect.objectContaining({ name: "SP_Slots_Order.outer", kind: "correctness", outcome: "Correct" }))
  expect(ok.dfySource).toMatch(/invariant \((\w+) == spRef_\d+\.\(marks := \1\.marks\)\)/)
})

it("rejects an incorrect exit in the caller and replays its cursor", async () => {
  const bad = await verify(scan.replace("return walk(xs,s)", "if (xs.length===0) return {...s,i:1}; return walk(xs,s)"))
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions).toEqual(["walk"])
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings[0]).toMatchObject({ functionName: "outer", line: 18, filePath, ruleId: "ts/contract-violation", level: "smt-proved" })
  expect(bad.counterexamples[0]).toMatchObject({ functionName: "outer", line: 18, replayed: true, confirmedObligation: true })
  expect(bad.counterexamples[0]?.bindings).toContain('xs = [], s = {"i": 0, "far": 0, "marks": new Map([])}')
  expect(bad.members).toContainEqual(expect.objectContaining({ name: "SP_Slots_Order.SpRefutation_outer", kind: "correctness", outcome: "Correct" }))
  expect(bad.dfySource).toContain("method SpRefutation_outer()")
  expect(bad.dfySource).toContain("var s: State := State(0, 0, map[])")
  expect(bad.dfySource).toContain("assert (|xs| <= 4294967295)")
  const xs: string[] = []
  const s = { i: 0, far: 0, marks: new Map<number, string>() }
  const wrong = xs.length === 0 ? { ...s, i: 1 } : s
  expect(wrong.i <= xs.length).toBe(false)
})

it("checks the exact middle clause and preserves signed zero and NaN in a concrete heap", async () => {
  const input = scan
    .replaceAll("outer", "advance")
    .replace(
      String.raw`s.i <= \result.i && \result.i <= xs.length && Object.is(\result.far,s.far)`,
      String.raw`Object.is(\result.far,s.far)
  //@ ensures \result.i <= xs.length
  //@ ensures s.i <= \result.i`
    )
    .replace("return walk(xs,s)", "if (!xs.length) return {...s,i:2}; return walk(xs,s)")
  const mod = await lowerTsModule(ts, await parseSource(filePath, input), [], undefined, true)
  const compiler = createOrderCompiler(mod, false, false, true)
  const advance = (await compiler.lower(mod.functions.find((f) => f.name === "advance")!))!
  const signed = compiler.compiledModule()
  const args = [[], { i: -0, far: Number.NaN, marks: new Map([[-0, "read"]]) }]
  const encoded = (await referenceWitness(signed, advance, "snapshot", args))!.functions.at(-1)!
  const state = encoded.body[1]
  if (state?.kind !== "varDecl" || state.init?.kind !== "record") throw new Error("missing heap")
  expect(state.init.fields.map((f) => f.value)).toMatchObject([
    { kind: "int", raw: "-1" },
    { kind: "int", raw: "1" },
    { kind: "map", entries: [{ key: { kind: "int", raw: "0" } }] },
  ])
  const controller = new AbortController()
  controller.abort()
  expect(await checkSignedRefutation(signed, advance, { signal: controller.signal })).toBeUndefined()
  const result = await checkSignedRefutation(signed, advance, { backend: "native" })
  expect(result?.status).toBe("sat")
  expect(result?.receipt).toBeUndefined()
  expect(result?.verifiedRootIds).toEqual([])
  expect(result?.findings[0]).toMatchObject({
    functionName: "advance",
    line: 18,
    filePath,
    level: "smt-proved",
    message: "Contract violated in advance: ensures result.i <= xs.length",
  })
})
