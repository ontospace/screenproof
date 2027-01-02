import { expect, test } from "bun:test"
import { concreteMatch } from "../src/verify/auto-proof/float-regexp-match"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"
import { runAutoProofs } from "../src/verify/auto-proof"

const path = "src/parse.ts"

test("stateless capture priority agrees with JavaScript on concrete UTF-16 inputs", () => {
  const patterns = [
    /^(.*)\(([^()]+)\)\s*$/,
    /^(.*?)\(([^()]+)\)/,
    /^[^\s.[\]]+/,
    /^\[([^\]]*)\]/,
    /^(-?\d+(\.\d+)?|true|false|null|undefined)$/,
    /(a)|(ab)/,
    /(ab)|(a)/,
    /([aA]+)(a*)/i,
    /([^a]*?)(a?)/,
    /(.+)(.)/s,
    /\bc\b/,
    /(?:b|a)*x/,
    /(a)+/,
  ]
  const texts = [
    "aaa",
    "aaax",
    "babx",
    "",
    "aaA",
    "ba",
    "c ",
    "A",
    "English (default) ",
    "Alpha (beta) (gamma)",
    "😀\n",
    "a\uD83E\uDC00",
    "[a.b]",
    "-.5",
    "-0.5",
    "1",
    "false",
    "[x]",
    "[]",
  ]
  for (const expression of patterns)
    for (const text of texts) {
      const reference = expression.exec(text)
      expect(concreteMatch(text, expression.source, expression.flags)).toEqual(reference ? { index: reference.index, fields: Array.from(reference) } : null)
    }
  // Preserve uncertainty for stateful expressions, backreferences, and nullable repeated groups.
  for (const re of [/x/g, /x/y, /(a)\1/, /(a?)+/, /(?:b|a?)*x/]) expect(concreteMatch("aaa", re.source, re.flags)).toBeUndefined()
})
test("a segment parser updates the remaining string before it checks exhaustion", async () => {
  const code = String.raw`export function segments(text:string) {
 const keys:string[]=[]
 while (text.length>0) {
   const literal=/^\[([^\]]*)\]/.exec(text)
   const next=literal??/^[^\s.[\]]+/.exec(text)
   if(!next)return undefined
   keys.push(literal?.[1]??next[0])
   text=text.slice(next[0].length)
   if(!text.length)break
   if(!text.startsWith(".")||text.length===1)return undefined
   text=text.slice(1)
 }
 return keys
}`
  const cases = ["[key.with.dot]", "name. ", "[x].[y]"]
  const results = await replayBranchInputs(
    [{ path, code }],
    cases.map((text) => ({ file: path, exportName: "segments", args: [text] }))
  )
  for (const trace of results) expect(trace).toMatchObject({ completion: "returned", truncated: false, incomplete: [] })
  expect(results.map((t) => t.reached.filter((b) => b.location === path + ":9").map((b) => [b.arm, b.level]))).toEqual([
    [["then", "static-ir-proved"]],
    [["else", "static-ir-proved"]],
    [
      ["then", "static-ir-proved"],
      ["else", "static-ir-proved"],
    ],
  ])
  const execute = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return segments")() as (x: string) => string[] | undefined
  expect(cases.map(execute)).toEqual([["key.with.dot"], undefined, ["x", "y"]])
})
test("captured header and a write in a helper determine the minimum number of languages", async () => {
  const code = String.raw`const read=(text:string,state:{lang:string|null})=>{
 const base=text.endsWith("— default")?text.slice(0,-"— default".length).trimEnd():text
 const hit=/^(.*)\(([^()]+)\)\s*$/.exec(base)
 const code=hit?.[2]?.trimStart()
 if(code==="default")state.lang=code
 return code
}
export function columns(headers:string[]){
 const parsed:string[]=[]
 const state={lang:null}
 for (const header of headers) {
   const code=read(header,state)
   if(code)parsed.push(code)
 }
 if(!state.lang)throw new Error("default missing")
 if(parsed.length<2)throw new Error("another language missing")
 return parsed
}`
  const defaultText = "English ( default) — default"
  const samples = [[defaultText], [defaultText, "Chinese (Simplified) (zh-Hans)"], ["Italian (it)"]]
  const results = await replayBranchInputs(
    [{ path, code }],
    samples.map((headers) => ({ file: path, exportName: "columns", args: [headers] }))
  )
  expect(results.map((t) => t.completion)).toEqual(["threw", "returned", "threw"])
  expect(results.map((t) => t.reached.filter((b) => b.location === path + ":16").map((b) => [b.arm, b.level]))).toEqual([
    [["then", "static-ir-proved"]],
    [["else", "static-ir-proved"]],
    [],
  ])
  const execute = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return columns")() as (x: string[]) => string[]
  expect(() => execute(samples[0]!)).toThrow("another language missing")
  expect(execute(samples[1]!)).toEqual(["default", "zh-Hans"])
  expect(() => execute(samples[2]!)).toThrow("default missing")
})
test("a stateful sibling cannot inherit the verdict of a stateless match", async () => {
  const code = String.raw`export function f(){
 const match=/^(a)(b)?$/.exec("a")
 if(match?.[2]!==undefined)return 1
 const next=/^(a)(b)?$/g.exec("a")
 if(next?.[2]!==undefined)return 2
 return 0
}`
  const result = await runAutoProofs([{ path, code }], { enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]), explainBranches: true })
  expect(result.branches?.find((b) => b.location === path + ":3" && b.arm === "then")).toMatchObject({ status: "unreachable", level: "static-ir-proved" })
  expect(result.branches?.find((b) => b.location === path + ":5" && b.arm === "then")).toMatchObject({ status: "inconclusive" })
})
