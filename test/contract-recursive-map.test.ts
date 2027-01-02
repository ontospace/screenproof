import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/traverse.ts"
const check = (code: string, signal?: AbortSignal) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false, ...(signal ? { signal } : {}) })
const source = String.raw`type Cursor = { index:number, tags:Map<number,string> }
function walk(data:string[], state:Cursor):Cursor {
  //@ requires 0 <= state.index && state.index <= data.length
  //@ ensures state.index <= \result.index && \result.index <= data.length
  //@ ensures state.tags.get(state.index) === "visited"
  //@ decreases data.length - state.index
  let end = state
  if (Number.isSafeInteger(state.index) && state.index < data.length) {
    const next:Cursor = {...state, index:state.index + 1}
    end = walk(data, next)
  }
  state.tags.set(state.index,"visited")
  return end
}
export function observe(data:string[], state:Cursor):number {
  //@ requires 0 <= state.index && state.index <= data.length
  //@ ensures state.index <= \result && \result <= data.length
  //@ ensures state.tags.get(state.index) === "visited"
  const before = state.tags
  const result = walk(data, state)
  //@ assert before.get(state.index) === "visited"
  return result.index
}`

// Execute only the closed local fixture, with the same Map and cyclic payload
// that the consumer observes on return.
const replay = async (program: string, index: number) => {
  const capture: { parts: unknown[] } = { parts: [] }
  capture.parts.push(capture)
  const before = new Map<number, string>()
  const state = { index, tags: before, capture }
  const js = await ts.transpileModule(program.replace("export function observe", "function observe"), filePath, { target: ts.ScriptTarget.ESNext })
  const result: unknown = new Function("state", `${js}\nreturn observe([""], state)`)(state)
  expect(state.tags).toBe(before)
  expect(state.capture.parts[0]).toBe(capture)
  return { result, before }
}

it("checks the numeric decrease and the Map after a recursive call with a cyclic payload", async () => {
  const cyclic = source.replace("type Cursor = {", "interface Capture { parts: Capture[] }\ntype Cursor = { capture:Capture,")
  const proof = await check(cyclic)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.verifiedFunctions?.toSorted()).toEqual(["observe", "walk"])
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified", ruleId: "ts-dafny/contract" })
  for (const name of ["walk", "observe"])
    expect(proof.members).toContainEqual(expect.objectContaining({ name: "SP_Traverse_Order." + name, kind: "correctness", outcome: "Correct" }))
  expect(proof.dfySource).toMatch(/decreases \(if .*SpBigIntOfRank/)
  expect(proof.dfySource.match(/:= walk\(/g)).toHaveLength(2)
  expect(proof.dfySource).toMatch(/:= spAfter_\d+\.tags/)
  expect(proof.dfySource).toContain("MapGet(before")
  for (const index of [-0, 0.5]) {
    const { result, before } = await replay(cyclic, index)
    expect(result).toBe(index === 0 ? 1 : 0.5)
    expect(before.get(index)).toBe("visited")
  }
})

it("replays an incorrect write through the caller's old Map alias", async () => {
  const changed = source.replace('set(state.index,"visited")', 'set(state.index,"wrong")')
  const bad = await check(changed)
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions).toEqual([])
  expect(bad.receipt).toBeUndefined()
  for (const [name, line, level] of [
    ["walk", 2, "property-checked"],
    ["observe", 15, "smt-proved"],
  ] as const) {
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        functionName: name,
        filePath,
        line,
        ruleId: "ts/contract-violation",
        level,
        counterexample: expect.stringContaining('data = [""], state.index = 0'),
      })
    )
    expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: name, line, replayed: true, confirmedObligation: true }))
  }
  const { before } = await replay(changed, 0)
  expect(before.get(1)).toBe("wrong")
  expect(before.get(0)).toBe("wrong")
})

it("keeps the recursive helper proved when only its caller misreads the returned Map", async () => {
  const changed = source.replace('assert before.get(state.index) === "visited"', 'assert before.get(state.index) === "wrong"')
  const bad = await check(changed)
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions).toEqual(["walk"])
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings).toContainEqual(
    expect.objectContaining({
      functionName: "observe",
      filePath,
      line: 15,
      ruleId: "ts/contract-violation",
      level: "smt-proved",
      counterexample: expect.stringContaining('data = [""], state.index = 0'),
    })
  )
  expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "observe", line: 15, replayed: true, confirmedObligation: true }))
  const { before } = await replay(changed, 0)
  expect(before.get(0)).toBe("visited")
})

it("rejects an unchanged rank on the first recursive edge and reports each affected subject", async () => {
  const bad = await check(source.replace("index:state.index + 1", "index:state.index"))
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions).toEqual([])
  expect(bad.receipt).toBeUndefined()
  for (const [name, line] of [
    ["walk", 2],
    ["observe", 15],
  ] as const) {
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        functionName: name,
        filePath,
        line,
        ruleId: "ts/contract-violation",
        level: "property-checked",
        message: expect.stringContaining("decreases clause in walk"),
        counterexample: expect.stringContaining("declared rank 1 -> 1 at recursive call"),
      })
    )
    expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: name, line, replayed: true, confirmedObligation: true }))
  }
})

it("does not grant a recursive Map proof to an interrupted query or a method with an extra write", async () => {
  const aborted = await check(source, AbortSignal.abort())
  expect(aborted.status).toBe("timeout")
  expect(aborted.verifiedCount).toBe(0)
  expect(aborted.receipt).toBeUndefined()
  const extra = await check(source.replace("state.tags.set", "state.index = 0; state.tags.set"))
  expect(extra.status, JSON.stringify(extra.findings)).toBe("unknown")
  expect(extra.verifiedCount).toBe(0)
  expect(extra.receipt).toBeUndefined()
  expect(extra.findings).toContainEqual(expect.objectContaining({ functionName: "walk", filePath, severity: "inconclusive", message: expect.stringContaining("recursive frame") }))
})

const viaReturn = source.replace('assert before.get(state.index) === "visited"', 'assert result.tags.get(state.index) === "visited"')

it("proves the returned Map retains the post-state through renamed cursor and helper bindings", async () => {
  const renamed = viaReturn.replaceAll("walk", "advance").replaceAll("observe", "probe").replaceAll("index", "position").replaceAll("tags", "colors")
  const proof = await check(renamed)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.verifiedFunctions?.toSorted()).toEqual(["advance", "probe"])
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect(proof.dfySource).toMatch(/ensures \(result\.colors == spRef_\d+\.colors\)/)
  expect(proof.dfySource).toMatch(/if \(spResultShadow_\d+\.1 == spShadow_\d+\.1\) then spRef_\d+\.1/)
})

const callerFailure = async (code: string, message: string, level: string) => {
  const bad = await check(code)
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions).toEqual(["walk"])
  expect(bad.receipt).toBeUndefined()
  expect(bad.findings).toEqual([
    expect.objectContaining({
      functionName: "observe",
      filePath,
      line: 15,
      ruleId: "ts/contract-violation",
      level,
      message: expect.stringContaining(message),
      counterexample: 'data = [""], state.index = 0',
    }),
  ])
  expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "observe", line: 15, replayed: true, confirmedObligation: true }))
}

it("rejects a false read via the returned Map while retaining the recursive proof", async () => {
  const changed = viaReturn.replace('assert result.tags.get(state.index) === "visited"', 'assert result.tags.get(state.index) === "wrong"')
  await callerFailure(changed, "source assertion", "smt-proved")
  const { before } = await replay(changed, 0)
  expect(before.get(0)).toBe("visited")
})

const viaWrite = source
  .replace('  //@ assert before.get(state.index) === "visited"', '  result.tags.set(state.index, "updated")\n  //@ assert before.get(state.index) === "updated"')
  .replace('  //@ ensures state.tags.get(state.index) === "visited"\n  const before', "  const before")

it("propagates a write on the returned Map back to the input alias", async () => {
  const proof = await check(viaWrite)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.verifiedFunctions?.toSorted()).toEqual(["observe", "walk"])
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  const { before } = await replay(viaWrite, 0)
  expect(before.get(0)).toBe("updated")
})

it("refutes a stale input read after a write on the returned Map", async () => {
  const changed = viaWrite.replace('assert before.get(state.index) === "updated"', 'assert before.get(state.index) === "visited"')
  await callerFailure(changed, "source assertion", "property-checked")
  const { before } = await replay(changed, 0)
  expect(before.get(0)).toBe("updated")
})

const byIdentity = source.replace('assert before.get(state.index) === "visited"', "assert result.tags === before")

it("certifies the returned Map identity independently of its contents", async () => {
  const proof = await check(byIdentity)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.verifiedFunctions?.toSorted()).toEqual(["observe", "walk"])
  expect(proof.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
})

it("a fresh Map with the same entries cannot meet a returned alias claim", async () => {
  const distinct = byIdentity.replace("return end", "return {...end, tags:new Map(state.tags)}")
  await callerFailure(distinct, "source assertion", "smt-proved")
  const js = await ts.transpileModule(distinct.replace("export function observe", "function observe"), filePath, { target: ts.ScriptTarget.ESNext })
  const tags = new Map<number, string>()
  const returned: unknown = new Function("tags", `${js}\nreturn walk([""],{index:0,tags}).tags`)(tags)
  expect(returned).toEqual(tags)
  expect(returned).not.toBe(tags)
})

it("checks the recursive precondition on a consumer call even when the result is discarded", async () => {
  const changed =
    source.slice(0, source.indexOf("  //@ ensures state.tags.get", source.indexOf("export function observe"))) +
    `  const result = walk(data,{...state, index:data.length+1})
  return state.index
}`
  await callerFailure(changed, "precondition of walk", "smt-proved")
  const { result, before } = await replay(changed, 0)
  expect(result).toBe(0)
  expect([...before]).toEqual([[2, "visited"]])
})

it("rejects hidden maps, an observed reference identity, and owner rebinding for both roots", async () => {
  for (const [code, reason] of [
    [source.replace("type Cursor = {", "interface Nested { hidden:Map<number,string> }\ntype Cursor = { nested:Nested,"), "recursive call cycle"],
    [source.replace("let end = state", "let end = state\n  if (state.tags === state.tags) end = state"), "observing reference identity"],
    [source.replace("state.tags.set", "state = {...state, tags:new Map<number,string>()}; state.tags.set"), "unresolved identity"],
  ] as const) {
    const attempt = await check(code)
    expect(attempt.status, JSON.stringify(attempt.findings)).toBe("unknown")
    expect(attempt.verifiedCount).toBe(0)
    expect(attempt.receipt).toBeUndefined()
    for (const name of ["walk", "observe"])
      expect(attempt.findings).toContainEqual(expect.objectContaining({ functionName: name, filePath, severity: "inconclusive", message: expect.stringContaining(reason) }))
  }
})
