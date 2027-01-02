import { expect, test } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { getOrCreateDataflowProgram } from "../src/verify/ts-dataflow"
import { runAutoProofs } from "../src/verify/auto-proof"
import { FloatModel, emptyFlow, cloneFlow, num, type FlowState, type Value } from "../src/verify/auto-proof/float-model"
import { compress } from "../src/verify/auto-proof/float-summary"
import { evalTerm, literal, term } from "../src/verify/auto-proof/float-terms"

const model = async () => new FloatModel(await getOrCreateDataflowProgram((await loadTypeScript())!, [{ path: "empty.ts", code: "export {}" }]), {})
const widen = (m: FloatModel, ...paths: FlowState[]) =>
  compress(
    m,
    paths.map((state) => ({ state, completion: "next" })),
    1
  )[0]!.state

test("a detached join retains insertion order when a deletion hides a new key at equal size", async () => {
  const m = await model()
  const shared = num(12)
  const branch = (keys: string[], x: number, imports?: string[]) => {
    const state = emptyFlow()
    if (imports) state.unresolvedImports = new Set(imports)
    for (const key of keys) state.cells.set(key, key === "stable" ? shared : num(x))
    return state
  }
  const first = branch(["hold", "amount", "stable"], 2)
  const replacement = branch(["late", "amount", "stable"], 0, ["A", "B"])
  const repeated = branch(["last", "late", "amount", "stable"], -0, ["B", "A", "C"])
  const subset = branch(["amount", "stable"], 3, ["B"])
  repeated.gaps.add("unresolved effect")
  const start = m.nextValue
  const union = widen(m, first, replacement, repeated, subset)
  expect([...union.cells.keys()]).toEqual(["hold", "amount", "stable", "late", "last"])
  expect(union.cells.get("stable")).toBe(shared)
  const opaque = (key: string, i: number) =>
    expect(union.cells.get(key)).toMatchObject({ kind: "opaque", reason: "conditional binding " + key, truth: { kind: "symbol", id: "spv_" + (start + i) } })
  opaque("hold", 0)
  opaque("late", 4)
  opaque("last", 7)
  expect(m.nextValue).toBe(start + 10)
  const amount = union.cells.get("amount")
  if (amount?.kind !== "number" || amount.scalar.kind !== "symbol") throw Error("missing joined scalar")
  const id = amount.scalar.id
  expect(id).toBe("spv_" + (start + 3))
  expect([2, 0, -0, 3, 4, NaN].map((n) => [...union.domains].every((t) => evalTerm(t, new Map([[id, n]])) === true))).toEqual([true, true, true, true, false, false])
  expect([...union.unresolvedImports!]).toEqual(["A", "B", "C"])
  union.gaps.add("new gap")
  expect([...repeated.gaps]).toEqual(["unresolved effect"])
  expect([...replacement.unresolvedImports!]).toEqual(["A", "B"])
  expect([...first.cells.keys()]).toEqual(["hold", "amount", "stable"])
})

test("a join keeps the original store version, common domains and distinct field updates", async () => {
  const m = await model()
  const source = emptyFlow()
  const ref = m.allocate(source, "record", "box", { fields: new Map<string, Value>([["owned", num(8)]]) })
  if (ref.kind !== "ref") throw Error("missing box")
  source.unresolvedImports = new Set(["shared"])
  const x = m.fresh("x", "Float64", true)
  const prefix = term("ge", x, literal(0))
  source.domains.push(prefix)
  const second = emptyFlow()
  second.domains.push(prefix)
  second.heap.set(ref.id, { ...source.heap.get(ref.id)!, fields: new Map([["added", num(0)]]), epoch: 3 })
  const left = cloneFlow(source)
  const shared = term("le", x, literal(5))
  left.domains.push(shared, term("eq", x, literal(1)))
  second.domains.push(shared, term("eq", x, literal(2)))
  const out = widen(m, left, second)
  const joined = out.heap.get(ref.id)!
  expect([...joined.fields.keys()]).toEqual(["owned", "added"])
  for (const key of ["owned", "added"]) expect(joined.fields.get(key)?.kind).toBe("opaque")
  expect(joined.epoch).toBe(4)
  expect([...out.domains]).toEqual([prefix, shared])
  out.heap.edit(ref.id).fields.clear()
  expect(source.heap.get(ref.id)!.fields.get("owned")).toEqual(num(8))
  expect(second.heap.get(ref.id)!.fields.get("added")).toEqual(num(0))
  expect(out.unresolvedImports).toBe(source.unresolvedImports)
})

test("a path that overrides the denominator changes only its own division", async () => {
  const sample = (path: string, slot: string, result: string) => ({
    path,
    code: ["export function value(clear:boolean){", "let " + slot + "=2", "const copy=" + slot, "if(clear)" + slot + "=0", "return 10/" + result, "}"].join("\n"),
  })
  const rule = "ts/div-by-zero"
  const result = await runAutoProofs([sample("safe.ts", "weight", "copy"), sample("late.ts", "weight", "weight"), sample("renamed.ts", "size", "size")], {
    enabledRuleIds: new Set([rule]),
  })
  expect(result.proved).toEqual([expect.objectContaining({ subject: "safe.ts:5", ruleId: rule, level: "static-ir-proved" })])
  expect(result.findings).toEqual(
    ["late.ts:5", "renamed.ts:5"].map((location) =>
      expect.objectContaining({ location, level: "smt-proved", severity: "error", code: rule, counterexample: expect.stringContaining("clear = true") })
    )
  )
})
