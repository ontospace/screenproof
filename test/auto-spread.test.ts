import { describe, test, expect } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const analyze = async (...lines: string[]) => {
  const { proved, findings } = await runAutoProofs([{ path: "src/iter.ts", code: lines.join("\n") }])
  const loc = (s: string) => Number(s.split(":").at(-1))
  return {
    claims: (id: string) => proved.filter((p) => p.ruleId === "ts/" + id).map((p) => loc(p.subject)),
    issues: (id: string) => findings.filter((f) => f.code === "ts/" + id).map((f) => [loc(f.location), f.severity]),
  }
}
describe("array spreads and own-key iteration", () => {
  test("uses read snapshots from before later operand effects and iterates strings by code point", async () => {
    const { claims, issues } = await analyze(
      "export function ok(){const a=[1,0]; const b=[...a,a.pop(),...a];return 1/b[3]}",
      "export function bad(){const a=[1,0]; const b=[...a,a.pop(),...a];return 1/b[1]}",
      "export function missing(){const a=[1,0]; const b=[...a,a.pop(),...a];return b[4]}",
      "export function letter(){const a=[...'😊','x',...new Set([2,2])];return 1/(a.length-3)}",
      "export function dense(){const items=[...[,5]];return 1/items.map(v=>v??0)[0]}",
      "export function copy(){const a=[1];const b=[...a.values(),a.pop()];return 1/b[0]}"
    )
    expect(issues("bounds-out-of-range")).toEqual([[3, "error"]])
    expect(issues("div-by-zero")).toEqual([
      [2, "error"],
      [4, "error"],
      [5, "error"],
    ])
    expect(claims("div-by-zero")).toEqual([1, 6])
  })
  test("distinguishes own names and enumerable keys with lexical shadowing", async () => {
    const { claims, issues } = await analyze(
      "export function props(){const list=[1,2];return 1/(Reflect.ownKeys(list).length-3)}",
      "export function names(){return 1/(Object.getOwnPropertyNames('abc').length-4)}",
      "export function custom(){const Reflect={ownKeys:x=>[1]};return 1/(Reflect.ownKeys({}).length-2)}",
      "export function objects(xs:Record<string,boolean>){for(const key of Reflect.ownKeys(xs)){if(key===undefined)break}}",
      "export function typed(xs:()=>string[]){for(const key of xs()){if(key==='hi')break}}"
    )
    expect(issues("div-by-zero")).toEqual([
      [1, "error"],
      [2, "error"],
    ])
    expect(claims("div-by-zero")).toContain(3)
    expect(claims("non-termination")).toEqual([4, 5])
  })
})
