import { expect, test } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { createDataflowProgram } from "../src/verify/ts-dataflow"
import { runAutoProofs } from "../src/verify/auto-proof"
import { FloatModel, emptyFlow, symbolCell } from "../src/verify/auto-proof/float-model"
import { scanWrites } from "../src/verify/auto-proof/float-loop-state"
import { lowerProgram } from "../src/verify/auto-proof/float-program"

const path = "src/entry.ts"
const div = "ts/div-by-zero"
const bounds = "ts/bounds-out-of-range"

test("shared loop helpers contribute all writes without enumerating every call path", async () => {
  const depth = 10
  const helpers = Array.from({ length: depth }, (_, i) => `function f${i + 1}(){f${i}();f${i}()}`)
  const code = ["let left=2,right=3", "function f0(){left--;right+=left}", ...helpers, `while(left>0){f${depth}()}`].join("\n")
  const ts = (await loadTypeScript())!
  const prog = await createDataflowProgram(ts, [{ path, code }])
  const sf = prog.getSourceFile(path)!
  const decl = sf.statements[0]!,
    loop = sf.statements.at(-1)!
  if (!ts.isWhileStatement(loop) || !ts.isVariableStatement(decl)) throw Error("expected loop and captures")
  let edges = 0
  const model = new FloatModel(
    {
      ...prog,
      resolveCalleeDecl: async (call) => {
        edges++
        return await prog.resolveCalleeDecl(call)
      },
    },
    {}
  )
  const store = emptyFlow()
  const writes = await scanWrites(model, loop, store)
  const names = await Promise.all(decl.declarationList.declarations.map(async (d) => (ts.isIdentifier(d.name) ? await symbolCell(model, d.name) : undefined)))
  expect(new Set(names).size).toBe(2)
  expect(writes.cells).toEqual(new Set(names.filter((name) => name !== undefined)))
  expect(edges).toBe(1 + 2 * depth)
  const again = await scanWrites(model, loop, store)
  expect(again.cells).toEqual(writes.cells)
  expect(edges).toBe(2 * (1 + 2 * depth))
})

const inputs = [
  {
    path: "src/leaf.ts",
    code: `export function quotient(n:number){return 12/n}
export function read(v:number[],i:number){return v[i]}
export const elsewhere = [1][0]`,
  },
  {
    path: "src/bridge.ts",
    code: `import {quotient,read} from "./leaf"
export function invoke(n:number){return quotient(n)}
export function second(){return read([2],1)+1}`,
  },
  {
    path,
    code: `import {invoke,second} from "./bridge"
function first(){return invoke(0)}
export function entry(){return first()}
export function another(){return second()}
export function safe(){return 4/invoke(2)}`,
  },
]
const options = { enabledRuleIds: new Set([div, bounds]), onlyFiles: new Set([path]) }
test("the selected caller retains nested callee witnesses without unrelated module snapshots", async () => {
  const ts = (await loadTypeScript())!
  const prog = await createDataflowProgram(ts, inputs)
  const all = inputs.map((input) => prog.getSourceFile(input.path)!)
  const { model } = await lowerProgram(prog, all, new Set([all.at(-1)!]), options)
  const events = model.obligations.map((o) => [o.code, o.node.getSourceFile().fileName, o.node.getText(), o.callerOnly])
  expect(events.length).toBeGreaterThan(2)
  expect(model.obligations.every((o) => o.node.getSourceFile() === all.at(-1))).toBe(true)
  expect(model.obligations.some((o) => o.callerOnly && o.node.getText() === "invoke(0)" && o.code === div)).toBe(true)
  expect(model.obligations.some((o) => o.callerOnly && o.node.getText() === "second()" && o.code === bounds)).toBe(true)
  const result = await runAutoProofs(inputs, options)
  const errors = result.findings.filter((f) => f.severity === "error").map((f) => [f.code, f.location])
  expect(errors).toContainEqual([div, path + ":2"])
  expect(errors).toContainEqual([bounds, path + ":4"])
  expect(errors).not.toContainEqual([div, path + ":5"])
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: div, subject: path + ":5" }))
})

const termination = "ts/non-termination"
const selected = { onlyFiles: new Set([path]), enabledRuleIds: new Set([termination, div]) }
const importedLoop = (shared: string, main: string) => [
  { path: "src/shared.ts", code: "export function count(n:number) {" + shared + "}" },
  { path, code: 'import {count} from "./shared"\nexport function run(n:number){\n ' + main + "\n}" },
]

test("retain a foreign induction relation without keeping the callee heap for ranking", async () => {
  const files = importedLoop("let i = 0; while (i<n) i++; return i", "return 1/count(n)")
  const ts = (await loadTypeScript())!
  const prog = await createDataflowProgram(ts, files)
  const all = files.map((input) => prog.getSourceFile(input.path)!)
  const { studies } = await lowerProgram(prog, all, new Set([all[1]!]), selected)
  expect(studies.length).toBeGreaterThan(0)
  for (const work of studies) {
    expect(work.kind).toBe("safety")
    if (work.kind === "safety") {
      expect(work.study.initial.heap.size).toBe(0)
      expect(work.study.step.back.length).toBeGreaterThan(0)
      expect(work.study.tracked.some((t) => work.study.step.back.some((state) => t.get(state) !== undefined))).toBe(true)
    }
  }
})

test("nested calls in a loop body and guard still require termination, even without an exit", async () => {
  for (const body of ["for(let i=0;i<1;i++) count(n)", "while(count(n)){}"]) {
    const spin = await runAutoProofs(importedLoop("while(true){} return false", body), selected)
    expect(spin.findings).toContainEqual(
      expect.objectContaining({ location: path + ":3", code: termination, severity: "inconclusive", message: expect.stringContaining("nested loop") })
    )
    const finite = await runAutoProofs(importedLoop("for(let j=0;j<3;j++){} return false", body), selected)
    expect(finite.proved).toContainEqual(expect.objectContaining({ subject: path + ":3", ruleId: termination, level: "static-ir-proved" }))
  }
})

test("an imported loop still determines a safe quotient and a reachable zero", async () => {
  const shared = "let i=0; while(i<10)i++; return i"
  const safe = await runAutoProofs(importedLoop(shared, "return 50/count(n)"), selected)
  expect(safe.proved).toContainEqual(expect.objectContaining({ subject: path + ":3", ruleId: div, level: "static-ir-proved" }))
  const bad = await runAutoProofs(importedLoop(shared, "return 50/(count(n)-10)"), selected)
  expect(bad.findings).toContainEqual(expect.objectContaining({ location: path + ":3", code: div, severity: "error" }))
})
