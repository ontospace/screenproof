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
