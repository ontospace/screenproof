import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { loadTypeScript } from "../src/verify/ast-utils"
import { getOrCreateDataflowProgram } from "../src/verify/ts-dataflow"
import { FloatModel, cloneFlow, emptyFlow, lengthDomain, num, value, type Flow } from "../src/verify/auto-proof/float-model"
import { snapshotCondition } from "../src/verify/auto-proof/float-values"
import { compress } from "../src/verify/auto-proof/float-summary"
import { DomainHistory } from "../src/verify/auto-proof/float-domain-history"
import { connectedTerms } from "../src/verify/auto-proof/float-loop-terms"
import { literal, term } from "../src/verify/auto-proof/float-terms"

const makeModel = async () => new FloatModel(await getOrCreateDataflowProgram((await loadTypeScript())!, [{ path: "empty.ts", code: "export {}" }]), {})

test("reentrant call paths preserve an early copy, a late write and an unresolved writer as separate results", async () => {
  const code = (resolve: string, output: string, slot = "weight") =>
    [
      resolve,
      "export function run(take:boolean) {",
      "  let " + slot + "=4",
      "  const before=" + slot,
      "  if (take) invoke(()=>{" + slot + "=0})",
      "  return 12 / " + output,
      "}",
    ].join("\n")
  const unknown = "declare function invoke(change:()=>void):void"
  const inline = "function invoke(change:()=>void){change()}"
  const unsafe = code(inline, "weight")
  const files = [
    { path: "early.ts", code: code(unknown, "before") },
    { path: "changed.ts", code: unsafe },
    { path: "renamed.ts", code: code(inline, "amount", "amount") },
    { path: "missing.ts", code: code(unknown, "weight") },
  ]
  const rule = "ts/div-by-zero"
  const result = await runAutoProofs(files, { enabledRuleIds: new Set([rule]) })
  expect(result.proved).toEqual([expect.objectContaining({ subject: "early.ts:6", ruleId: rule, level: "static-ir-proved" })])
  expect(result.findings.map((f) => [f.location, f.severity, f.level])).toEqual([
    ["changed.ts:6", "error", "smt-proved"],
    ["renamed.ts:6", "error", "smt-proved"],
    ["missing.ts:6", "inconclusive", undefined],
  ])
  for (const file of files.slice(1, 3)) {
    const witness = result.findings.find((f) => f.location === file.path + ":6")!.counterexample!
    expect(witness).toContain("take = true")
    const js = new Bun.Transpiler({ loader: "ts" }).transformSync(file.code)
    const { run } = await import(`data:text/javascript;base64,${Buffer.from(js).toString("base64")}`)
    expect(run(witness.includes("take = true"))).toBe(Infinity)
    expect(run(false)).toBe(3)
  }
})

test("delayed invalidations preserve symbol order, fork identity and the eager widening transfer", async () => {
  const eager = await makeModel(),
    lazy = await makeModel()
  const run = (m: FloatModel, delay: boolean) => {
    const root = emptyFlow()
    if (delay) root.cells.invalidate(m, "root:x", "shared")
    else root.cells.set("root:x", m.unknown("live module binding after reentry: x"))
    root.cells.set("same", num(9)).set("removed", num(5))
    const paths: Flow[] = []
    for (const i of [0, 1]) {
      const state = cloneFlow(root)
      if (delay) state.cells.invalidate(m, "y", "captured", "external")
      else state.cells.set("y", m.unknown("captured variable y after external"))
      if (i === 0) state.cells.delete("removed")
      paths.push({ state, completion: "next" })
    }
    const joined = compress(m, paths, 1)[0]!.state
    expect(joined.cells.get("root:x")).toBe(root.cells.get("root:x"))
    expect(joined.cells.get("same")).toBe(root.cells.get("same"))
    expect(joined.cells.get("y")).not.toBe(paths[0]!.state.cells.get("y"))
    expect(joined.cells.get("y")).toBe(cloneFlow(joined).cells.get("y"))
    expect(joined.cells.get("removed")).toMatchObject({ kind: "opaque", reason: "conditional binding removed" })
    return [...joined.cells]
  }
  const before = run(eager, false),
    after = run(lazy, true)
  expect(after).toEqual(before)
  expect(lazy.nextValue).toBe(eager.nextValue)
  expect(lazy.nextValue).toBe(17)
})

test("array invalidation shares only empty content and protects old, sibling and edited versions", async () => {
  const m = await makeModel()
  const start = emptyFlow()
  const first = m.allocate(start, "array", "first", { external: true, fields: new Map([["0", num(7)]]) })
  const second = m.allocate(start, "array", "second", { external: true, fields: new Map([["0", num(9)]]) })
  if (first.kind !== "ref" || second.kind !== "ref") throw Error("missing refs")
  const left = cloneFlow(start),
    right = cloneFlow(start)
  await m.opaqueEffects(left, "pass", [], false)
  await m.opaqueEffects(right, "pass", [], false)
  expect(left.heap.get(first.id)!.epoch).toBe(1)
  expect(left.heap.get(first.id)!.length).not.toBe(right.heap.get(first.id)!.length)
  const writable = left.heap.edit(first.id)
  writable.fields.set("0", num(4))
  writable.indexes.push({ index: literal(0), datum: num(3) })
  expect(left.heap.get(second.id)!.fields.size).toBe(0)
  expect(right.heap.get(first.id)!.fields.size).toBe(0)
  expect(right.heap.get(first.id)!.indexes.length).toBe(0)
  expect(start.heap.get(first.id)!.fields.get("0")).toEqual(num(7))
  expect(start.heap.get(second.id)!.fields.get("0")).toEqual(num(9))
  await m.opaqueEffects(left, "next", [], false)
  expect(left.heap.get(first.id)!.epoch).toBe(2)
  expect(left.heap.get(first.id)!.indexes.length).toBe(0)
})

test("deferred typed length bounds become connected through later equalities in their original order", async () => {
  const m = await makeModel()
  const [a, b, c, unused] = ["a", "b", "c", "other"].map((k) => m.fresh(k, "Float64", false))
  if (!a || !b || !c || !unused || c.kind !== "symbol") throw Error("missing symbols")
  const bounds = new DomainHistory()
  const dependencies = [term("eq", c, b), term("eq", b, a)]
  bounds.pushLength(a, 7)
  bounds.pushLength(unused)
  bounds.pushLength(b)
  bounds.push(...dependencies)
  const branch = bounds.fork()
  bounds.pushLength(c, 4)
  const eager = [lengthDomain(a, 7), lengthDomain(unused), lengthDomain(b), ...dependencies]
  const active = connectedTerms(branch, new Set([c.id]))
  expect(active).toEqual(connectedTerms(eager, new Set([c.id])))
  expect(active).toHaveLength(4)
  expect([...branch]).toEqual(eager)
  expect([...DomainHistory.common([branch, bounds])]).toEqual(eager)
  expect(bounds.sameAs(branch)).toBeFalse()
})

test("an escaped function reads this fork's bindings, including bound arguments and class scopes", async () => {
  const names = Array.from({ length: 12 }, (_, i) => "v" + i)
  const code = "let " + names.join(",") + ";function target(){} function retained(){return [" + names.join(",") + "]}"
  const path = "retained.ts"
  const ts = (await loadTypeScript())!
  const program = await getOrCreateDataflowProgram(ts, [{ path, code }])
  const m = new FloatModel(program, {})
  const [stmt, fn, callback] = program.getSourceFile(path)!.statements
  if (!stmt || !fn || !callback || !ts.isVariableStatement(stmt) || !ts.isFunctionDeclaration(fn) || !ts.isFunctionDeclaration(callback)) throw Error("fixture shape")
  const root = emptyFlow()
  const keys: string[] = []
  for (const declaration of stmt.declarationList.declarations) {
    if (!ts.isIdentifier(declaration.name)) throw Error("missing binding")
    const key = await program.symbolId(declaration.name)
    if (!key) throw Error("missing symbol")
    keys.push(key)
    root.cells.set(key, value({ kind: "fn", fn }))
  }
  await m.opaqueEffects(root, "retain", [value({ kind: "fn", fn: callback })], false)
  expect(root.escapedFns.has(fn)).toBeTrue()
  const a = m.allocate(root, "record", "partial"),
    b = m.allocate(root, "record", "receiver"),
    c = m.allocate(root, "record", "scope")
  if (a.kind !== "ref" || b.kind !== "ref" || c.kind !== "ref") throw Error("missing refs")
  const x = keys[0]!,
    y = keys[8]!
  const base = cloneFlow(root)
  base.cells.set(y, value({ kind: "fn", fn, scope: { brand: 1, privateBrands: new Map(), bindings: new Map([["captured", c]]) } }))
  base.cells.set(x, value({ kind: "fn", fn, binding: { receiver: b, head: [a] } }))
  const right = cloneFlow(base)
  const left = cloneFlow(base)
  await m.opaqueEffects(left, "retain bound", [], false)
  expect([...left.escapedRefs]).toEqual([b.id, a.id, c.id])
  right.cells.delete(y)
  right.cells.invalidate(m, x, "shared")
  await m.opaqueEffects(right, "erase", [], false)
  expect([...right.escapedRefs]).toEqual([])
  right.cells.set(y, c)
  await m.opaqueEffects(right, "reinsert", [], false)
  expect([...right.escapedRefs]).toEqual([c.id])
  for (const item of [a, b, c]) {
    expect(root.heap.get(item.id)!.epoch).toBe(0)
    expect(left.heap.get(item.id)!.epoch).toBe(1)
    expect(right.heap.get(item.id)!.epoch).toBe(item === c ? 1 : 0)
  }
})

test("a demand crossing a call retains both domain prefixes and a prior unresolved import", async () => {
  const m = await makeModel()
  const before = { ...emptyFlow(), startupProjection: new Set(["dependency file"]) }
  before.unresolvedImports = new Set(["unknown dependency"])
  before.notes.push("requires library A")
  before.gaps.add("unresolved runtime effect")
  before.domains.pushLength(m.fresh("length", "Float64", false))
  const state = snapshotCondition(before)
  const [first] = [...before.domains]
  if (!first) throw Error("missing length")
  const second = term("eq", m.fresh("nested", "Float64", false), literal(7))
  before.domains.push(second, second)
  const after = cloneFlow(before)
  after.notes.push("later call")
  const read = snapshotCondition(after)
  state.domains.includeMissing(read.domains)
  expect([...state.domains]).toEqual([first, second, second])
  expect(after.notes).toHaveLength(2)
  expect(state.notes).toEqual(["requires library A"])
  expect(state.startupProjection).toBe(before.startupProjection)
  expect([...state.unresolvedImports!]).toEqual(["unknown dependency"])
  before.gaps.clear()
  expect([...state.gaps]).toEqual(["unresolved runtime effect"])
  const use = emptyFlow()
  use.domains.push(first)
  use.domains.includeMissing(read.domains)
  expect([...use.domains]).toEqual([first, second, second])
})

test("restoring the same observed payload keeps the original sparse write order", async () => {
  const m = await makeModel()
  const root = emptyFlow()
  root.cells.invalidate(m, "x", "shared")
  root.cells.invalidate(m, "y", "shared")
  const a = cloneFlow(root)
  const x = a.cells.get("x")!
  a.cells.set("x", x)
  expect(a.cells.changesFrom(root.cells)).toEqual(new Set())
  a.cells.set("y", x)
  a.cells.set("x", num(7))
  expect([...a.cells.changesFrom(root.cells)!]).toEqual(["y", "x"])
  expect(root.cells.get("x")).toBe(x)
  expect(root.cells.get("y")).not.toBe(x)
  const sibling = cloneFlow(root)
  for (let index = 0; index < 30; index++) {
    sibling.cells.set("z", num(index))
    sibling.cells.fork()
  }
  expect(sibling.cells.changesFrom(root.cells)).toBeUndefined()
  sibling.cells.set("x", x)
  const joined = compress(
    m,
    [a, sibling].map((state) => ({ state, completion: "next" })),
    1
  )[0]!.state
  expect([...joined.cells.keys()]).toEqual(["x", "y", "z"])
  expect(joined.cells.get("z")).toMatchObject({ kind: "opaque", reason: "conditional binding z" })
  expect(joined.cells.get("x")).toMatchObject({ kind: "opaque", reason: "x" })
  expect(joined.cells.get("y")).toMatchObject({ kind: "opaque", reason: "y" })
  expect(sibling.cells.get("x")).toBe(x)
})

test("the same imported callback follows each resolved writer, including an opaque sibling", async () => {
  const source = (path: string, target: string) => ({
    path,
    imports: new Map([["action", target]]),
    code: ['import {send as effect} from "action"', "export function run(take:boolean){", "  let weight=4", "  if(take) effect(()=>{weight=0})", "  return 12/weight", "}"].join(
      "\n"
    ),
  })
  const entries = [source("resumed.ts", "deliver.ts"), source("unchanged.ts", "discard.ts"), source("open.ts", "unspecified.ts")]
  const rule = "ts/div-by-zero"
  const result = await runAutoProofs(
    [
      ...entries,
      { path: "deliver.ts", code: "export function send(handler:()=>void){handler()}" },
      { path: "discard.ts", code: "export function send(handler:()=>void){}" },
      { path: "unspecified.ts", code: "export declare function send(handler:()=>void):void" },
    ],
    { enabledRuleIds: new Set([rule]), onlyFiles: new Set(entries.map((x) => x.path)) }
  )
  expect(result.proved.map((c) => [c.subject, c.level, c.ruleId])).toEqual([["unchanged.ts:5", "static-ir-proved", rule]])
  expect(result.findings.map((f) => [f.location, f.severity, f.level])).toEqual([
    ["resumed.ts:5", "error", "smt-proved"],
    ["open.ts:5", "inconclusive", undefined],
  ])
  expect(result.findings[0]?.counterexample).toContain("take = true")
  expect(result.findings[1]?.counterexample).toBeUndefined()
})
