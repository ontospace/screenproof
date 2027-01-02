import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { mapAsync } from "../src/lang/ts/async"
import { parseSource } from "../src/lang/ts/client"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { rootId, verifyNativeBatches } from "../src/verify/ts-dafny/native-batch"
import { createOrderCompiler } from "../src/verify/ts-dafny/order-module"
import { verifyScheduled } from "../src/verify/ts-dafny/proof-schedule"

const filePath = "src/traversal.ts"
const opts = { ts, filePath, backend: "native" as const, resolveImports: false }
const traversal = String.raw`type Page = { cursor:number, roles:Map<number,string> }
function mark(s:Page, at:number):Page {
  //@ ensures Object.is(\result.cursor, at)
  //@ ensures \result.roles.get(at) === "checked"
  const t:Page={...s, cursor:at}
  t.roles.set(at,"checked")
  return t
}
function change(s:Page, at:number):Page {
  //@ ensures Object.is(\result.cursor, at)
  //@ ensures \result.roles.get(at) === "checked"
  return mark(s,at)
}
function move(s:Page, at:number):Page {
  //@ ensures Object.is(\result.cursor, at)
  //@ ensures \result.roles.get(at) === "checked"
  return change(s,at)
}
function visit(words:string[], page:Page):Page {
  //@ requires 0 <= page.cursor && page.cursor <= words.length
  //@ ensures page.cursor <= \result.cursor && \result.cursor <= words.length
  //@ decreases words.length - page.cursor
  if(!Number.isSafeInteger(page.cursor) || page.cursor >= words.length) return page
  const current=move(page,page.cursor)
  const next=move(current,current.cursor+1)
  return visit(words,next)
}
`
const read = String.raw`export function read(words:string[], page:Page):number {
  //@ requires 0 <= page.cursor && page.cursor <= words.length
  //@ ensures page.cursor <= \result && \result <= words.length
  const updated=visit(words,page)
  //@ assert updated.roles === page.roles
  return updated.cursor
}
`
const wrong = read.replace("function read(", "function wrong(").replace("return updated.cursor", "return words.length + 1")
const safe = traversal + read
const mixed = traversal + wrong + read

it("checks the recursive closure once with distinct frame bindings for rank and exact integer inputs", async () => {
  const proof = await verifyTsModuleWithBayleaf(safe, opts)
  expect(proof.status, proof.reason).toBe("verified")
  expect(proof.verifiedFunctions?.toSorted()).toEqual(["change", "mark", "move", "read", "visit"])
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  expect(proof.trustBoundary).toEqual([])
  for (const name of ["visit", "read", "SpCheckedFrame1", "SpCheckedFrame2"]) {
    expect(proof.dfySource.match(new RegExp(`method ${name}\\(`, "g"))).toHaveLength(1)
    expect(proof.members).toContainEqual(expect.objectContaining({ name: "SP_Traversal_Order." + name, kind: "correctness", outcome: "Correct" }))
  }
  expect(proof.members.filter((m) => m.name === "SP_Traversal_Order.visit" && m.kind === "well-formedness")).toHaveLength(1)
  expect(proof.dfySource).toMatch(/ensures \(spFrameLocal\d+\.cursor == spFrameLocal\d+\)/)
  expect(proof.dfySource).toMatch(/ensures \(spFrameLocal\d+\.cursor == \(spFrameLocal\d+ \* 18446744073709551616\)\)/)
})

it("continues checking later roots after a wrong consumer without granting a combined certificate", async () => {
  const mod = await lowerTsModule(ts, await parseSource(filePath, mixed))
  const compiler = createOrderCompiler(mod, false, false, true)
  const roots = await mapAsync(
    mod.functions.filter((fn) => ["visit", "wrong", "read"].includes(fn.name)),
    async (fn) => (await compiler.lower(fn))!
  )
  expect(roots.map((fn) => fn.name)).toEqual(["visit", "wrong", "read"])
  const batches = await verifyScheduled(compiler.compiledModule(), roots, opts, verifyNativeBatches, true)
  expect(batches).toHaveLength(1)
  const batch = batches[0]!
  expect(batch).toMatchObject({ status: "sat", usedFrames: true, verifiedRootIds: [rootId(roots[0]!), rootId(roots[2]!)], failedCount: 1 })
  expect(batch.receipt).toBeUndefined()
  expect(batch.findings[0]).toMatchObject({ filePath, functionName: "wrong", ruleId: "ts/contract-violation", level: "smt-proved" })
  expect(batch.counterexamples[0]).toMatchObject({ functionName: "wrong", replayed: true, confirmedObligation: true })
  expect(batch.members).toContainEqual(expect.objectContaining({ name: "SP_Traversal_Order.read", kind: "correctness", outcome: "Correct" }))
})

it("replays the consumer witness and retains the verified recursive method and its valid consumer", async () => {
  const result = await verifyTsModuleWithBayleaf(mixed, opts)
  expect(result.status, result.reason).toBe("sat")
  expect(result.verifiedFunctions?.toSorted()).toEqual(["change", "mark", "move", "read", "visit"])
  expect(result.receipt).toBeUndefined()
  expect(result.findings).toHaveLength(1)
  expect(result.findings[0]).toMatchObject({ filePath, functionName: "wrong", ruleId: "ts/contract-violation", level: "smt-proved" })
  expect(result.counterexamples[0]).toMatchObject({ functionName: "wrong", replayed: true, confirmedObligation: true, bindings: 'words = [""], page.cursor = 0, result = 2' })
  const js = await ts.transpileModule(mixed.replaceAll("export function", "function"), filePath, { target: ts.ScriptTarget.ESNext })
  const page = { cursor: 0, roles: new Map<number, string>() }
  const replay: unknown = new Function("page", `${js}\nreturn [wrong([""], page), read([""], page)]`)(page)
  expect(replay).toEqual([2, 1])
  expect([...page.roles]).toEqual([
    [0, "checked"],
    [1, "checked"],
  ])
  const cancelled = await verifyTsModuleWithBayleaf(mixed, { ...opts, signal: AbortSignal.abort() })
  expect(cancelled.status).toBe("timeout")
  expect(cancelled.verifiedFunctions).toEqual([])
  expect(cancelled.receipt).toBeUndefined()
})
