import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { loadTypeScript } from "../src/verify/ast-utils"
import { getOrCreateDataflowProgram } from "../src/verify/ts-dataflow"
import { lowerProgram } from "../src/verify/auto-proof/float-program"
import { constOf } from "../src/verify/auto-proof/float-terms"

const rule = "ts/non-termination"
const opts = { enabledRuleIds: new Set([rule]) }
const cursor = (path: string, hold: boolean, name = "pos") => ({
  path,
  code: [
    Array.from({ length: 80 }, (_, i) => "const unrelated" + i + "={value:" + i + "}").join(";"),
    "export function run(limit:number, paused:boolean, data:number[]){",
    "let " + name + "=0",
    "while(" + name + "<data.length && " + name + "<limit){",
    "if(paused){" + (hold ? "" : name + "++;") + "continue}",
    "++" + name,
    "}",
    "return " + name,
    "}",
  ].join("\n"),
})

test("a completed loop keeps both continuing edges on each short-circuit predecessor and numeric entry order without retaining unrelated stores", async () => {
  const file = cursor("cursor.ts", true)
  const ts = (await loadTypeScript())!
  const prog = await getOrCreateDataflowProgram(ts, [file])
  const source = prog.getSourceFile(file.path)!
  const { studies } = await lowerProgram(prog, [source], new Set([source]), opts)
  const work = studies[0]!
  expect(work.kind).toBe("ranking")
  if (work.kind !== "ranking" || "gap" in work.study) throw Error("expected complete ranking relation")
  const s = work.study
  expect(s.head.cells.size).toBe(0)
  expect(s.head.heap.size).toBe(0)
  expect(s.initial.heap.size).toBeLessThan(3)
  expect([...s.initial.cells.keys()].some((k) => k.includes("unrelated"))).toBeFalse()
  const inputs = [...s.initial.cells.values()].flatMap((v) => (v.kind === "number" && v.scalar.kind === "symbol" && v.scalar.input ? [v.scalar.label] : []))
  expect(inputs).toEqual(["limit"])
  const counter = s.tracked.find((t) => t.label === "pos")!
  expect(constOf(counter.initial)).toBe(0)
  const updates = s.step.back.map((t) => counter.get(t))
  expect(updates).toEqual([
    counter.head,
    expect.objectContaining({ kind: "op", op: "plus", args: [counter.head, expect.objectContaining({ kind: "literal", value: 1 })] }),
    counter.head,
    updates[1],
  ])
  expect(s.step.back.every((t) => t.cells.size === 0 && t.heap.size === 0 && t.facts.length > 0)).toBeTrue()
  expect(s.rankingEdits).toEqual([undefined, undefined, undefined, undefined])
})

test("a reassigned continue path has a concrete stationary predecessor and a renamed advancing path still ranks", async () => {
  const checked = await runAutoProofs([cursor("advance.ts", false), cursor("hold.ts", true), cursor("renamed.ts", false, "step")], opts)
  expect(checked.proved.map((p) => [p.subject, p.level, p.ruleId])).toEqual([
    ["advance.ts:4", "smt-proved", rule],
    ["renamed.ts:4", "smt-proved", rule],
  ])
  expect(checked.findings.map((f) => [f.location, f.severity, f.level, f.code])).toEqual([["hold.ts:4", "error", "smt-proved", rule]])
  const witness = new Map(checked.findings[0]!.counterexample!.split(", ").map((x) => x.split(" = ") as [string, string]))
  const n = Number(witness.get("limit")),
    length = Number(witness.get("data.length")),
    paused = witness.get("paused") === "true"
  expect(0 < length && 0 < n).toBeTrue()
  expect(paused).toBeTrue()
  expect(paused ? 0 : 1).toBe(0)
  const unavailable = await runAutoProofs([cursor("advance.ts", false)], { ...opts, skipSmt: true })
  expect(unavailable.proved).toEqual([])
  expect(unavailable.findings.map((f) => [f.location, f.severity])).toEqual([["advance.ts:4", "inconclusive"]])
})

test("a record overwritten through a second alias cannot use the structural ranking from a consumed field", async () => {
  const file = {
    path: "records.ts",
    code: [
      "type Entry={tail?:Entry}",
      "export function drain(p:Entry){while(p.tail){const {tail}=p;p.tail=undefined;p=tail}return p}",
      "export function refill(p:Entry,q:Entry){while(p.tail){const tail=p.tail;p.tail=undefined;q.tail=p;p=tail}return p}",
    ].join("\n"),
  }
  const result = await runAutoProofs([file], opts)
  expect(result.proved).toEqual([
    expect.objectContaining({ subject: "records.ts:2", ruleId: rule, level: "static-ir-proved", property: expect.stringContaining("present .tail fields") }),
  ])
  expect(result.findings).toEqual([
    expect.objectContaining({ location: "records.ts:3", code: rule, severity: "error", counterexample: expect.stringContaining("q === p, p.tail === p") }),
  ])
  type Entry = { tail: Entry | undefined }
  const p: Entry = { tail: undefined }
  const q = p
  p.tail = p
  const prior = p.tail
  p.tail = undefined
  q.tail = p
  expect(Object.is(p.tail, prior)).toBeTrue()
})

test("an edited array view must compare the actual occupied position before claiming a repeated store", async () => {
  const file = (path: string, item: number) => ({
    path,
    code: ["export function check(){", "const cells=[1], other=cells", "while(cells[0]) {other[0]=" + item + "}", "}"].join("\n"),
  })
  const result = await runAutoProofs([file("cleared.ts", 0), file("repeated.ts", 1)], opts)
  expect(result.proved).toEqual([expect.objectContaining({ subject: "cleared.ts:3", ruleId: rule, level: "static-ir-proved" })])
  expect(result.findings).toEqual([expect.objectContaining({ location: "repeated.ts:3", code: rule, severity: "error", level: "static-ir-proved" })])
})
