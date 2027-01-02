import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const path = "src/parser.ts"
const ruleId = "ts/unreachable-or-assertion-fail"
const inspect = async (code: string) => runAutoProofs([{ path, code }], { enabledRuleIds: new Set([ruleId]), explainBranches: new Set([path + ":4"]) })
const replay = async (code: string) => replayBranchInputs([{ path, code }], [{ file: path, exportName: "read", args: ["!"] }])

test("an exported arrow replays its real argument after a fresh decoder was allocated", async () => {
  const source = [
    "const decoder = new TextDecoder()",
    "export const read=(s:string)=>{",
    "  if(decoder === new TextDecoder()) throw new Error()",
    "  if(s.trim()==='!')return 1",
    "  return 0",
    "}",
  ].join("\n")
  const result = await inspect(source)
  const native = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(source.replace("export ", "")) + ";return read")()
  expect(native("!")).toBe(1)
  expect(native("")).toBe(0)
  expect(result.branches).toEqual(
    ["then", "else"].map((arm, i) =>
      expect.objectContaining({
        condition: "s.trim()==='!'",
        location: path + ":4",
        arm,
        status: "reachable",
        level: "static-ir-proved",
        witness: ["read(" + JSON.stringify(i === 0 ? "!" : "") + ")"],
      })
    )
  )
  const [trace] = await replay(source)
  expect(trace?.completion).toBe("returned")
  expect(trace?.reached.map((b) => [b.location, b.arm])).toEqual([
    [path + ":3", "else"],
    [path + ":4", "then"],
  ])
})

test("a replacement binding cannot replay the original function body", async () => {
  const source = "export function read(text:string){\nif(text==='!')return true; return false}"
  for (const suffix of ["read=()=>false", "read=read.bind(undefined,'other')"]) {
    const code = source + "\n" + suffix
    expect(Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return read('!')")()).toBeFalse()
    const [trace] = await replay(code)
    expect(trace?.completion).toBe("inconclusive")
    expect(trace?.reached).toEqual([])
  }
  const [original] = await replay(source)
  expect(original?.reached).toEqual([expect.objectContaining({ arm: "then", location: path + ":2", level: "static-ir-proved" })])
})

test("decoder options and shadowed allocation cannot use the no-argument constructor rule", async () => {
  const body = "export function read(text:string){ if(text==='!')return 1; return 0 }"
  const [invalid] = await replay("const d=new TextDecoder('invalid-label')\n" + body)
  expect(invalid?.completion).toBe("inconclusive")
  expect(invalid?.reached).toEqual([])
  const [local] = await replay("class TextDecoder { constructor(){throw new Error()} }; const d=new TextDecoder();\n" + body)
  expect(local?.reached).toEqual([])
  expect(local?.completion).toBe("inconclusive")
})
