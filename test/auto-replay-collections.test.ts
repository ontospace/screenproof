import { expect, test } from "bun:test"
import { replayBranchInputs, type BranchInput } from "../src/verify/auto-proof/float-replay"

const path = "stateful-decoder.ts"
const replay = async (code: string, inputs: readonly BranchInput[][], line: number) => {
  return replayBranchInputs(
    [{ path, code }],
    inputs.map((args) => ({ file: path, exportName: "entry", args })),
    { explainBranches: new Set([path + ":" + line]) }
  )
}

test("replay retains the cursor modified by a helper and every iteration of a typed lookup table", async () => {
  const code = [
    "const table = new Int8Array(128).fill(-1)",
    "for(let i=0; i<80; i++) table[i+32]=i",
    "let position = 0",
    "function skip(s:string) { while (position < s.length && table[s.charCodeAt(position++)] >= 0) {} }",
    "export function entry(s:string) {",
    "  skip(s)",
    "  if (position === s.length) return true",
    "  return false",
    "}",
  ].join("\n")
  const results = await replay(code, [["o".repeat(96)], ["ooo\no"], ["\n"], ["\nA"]], 7)
  expect(results.map((t) => t.reached.map((x) => [x.condition, x.arm]))).toEqual(["then", "else", "then", "else"].map((arm) => [["position === s.length", arm]]))
  for (const trace of results) {
    expect(trace.completion).toBe("returned")
    expect(trace.truncated).toBe(false)
    expect(trace.incomplete).toEqual([])
  }
})

test("typed fill converts once and returns the same view with half-open relative bounds", async () => {
  const code = [
    "export function entry(n:number) {",
    "  const v = new Uint8Array(4).fill(11)",
    "  const e = v.fill(n,-3,-1)",
    "  if (e === v && e[0] === 11 && e[1] === 255 && v[2] === 255 && v[3] === 11) return 1",
    "  return 0",
    "}",
  ].join("\n")
  const results = await replay(code, [[-1], [511.75], [-2], [NaN]], 4)
  expect(results.map((t) => t.reached.map((x) => x.arm))).toEqual([["then"], ["then"], ["else"], ["else"]])
  expect(results.every((t) => t.completion === "returned" && !t.truncated && !t.incomplete.length)).toBe(true)
})

test("repeat follows UTF-16 length and the exceptional count path", async () => {
  const code = ["export function entry(s:string,n:number){", "  const text=s.repeat(n)", "  if (text.length === 4) return true", "  return false", "}"].join("\n")
  const results = await replay(
    code,
    [
      ["🚢", 2.5],
      ["x", NaN],
      ["", -1],
      ["", Infinity],
      ["x", -0.5],
      ["ok", 1],
      ["x", 2 ** 54],
    ],
    3
  )
  expect(results.map((t) => t.completion)).toEqual(["returned", "returned", "threw", "threw", "returned", "returned", "threw"])
  expect(results.map((t) => t.reached.map((b) => b.arm))).toEqual([["then"], ["else"], [], [], ["else"], ["else"], []])
})

test("an infinite replay cannot manufacture an exit trace from an induction step", async () => {
  const [trace] = await replay("export function entry(){while(true){} \nif (true) return 1}", [[]], 2)
  expect(trace?.truncated).toBe(true)
  expect(trace?.completion).toBe("inconclusive")
  expect(trace?.reached).toEqual([])
})
