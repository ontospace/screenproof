import { test, expect, describe } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const probe = async (...lines: string[]) => {
  const out = await runAutoProofs([{ path: "api.ts", code: lines.join("\n") }])
  const linesOf = (items: string[]) => items.map((s) => Number(s.slice(s.lastIndexOf(":") + 1)))
  return {
    errors: (code: string) => linesOf(out.findings.filter((f) => f.code === "ts/" + code && f.severity === "error").map((f) => f.location)),
    proofs: (code: string) => linesOf(out.proved.filter((c) => c.ruleId === "ts/" + code).map((c) => c.subject)),
  }
}
describe("symbolic argument sequences", () => {
  test("preserves order, arity, rest parameters and zero-length insertion", async () => {
    const { errors, proofs } = await probe(
      "export function one(){const a=[1,2];a.splice(0,1,...[]);return a[1]}",
      "export function many(){const a=[2];a.splice(0,1,...[1,2,3]);return a[2]}",
      "export function length(xs:number[]){const a=[1];a.push(...xs);return a[xs.length]}",
      "export function short(xs:number[]){const a=[1];a.splice(0,1,...xs);return a[xs.length]}",
      "export function rest(xs:number[]){const f=(...parts:number[])=>parts[0];return f(7,...xs)}",
      "export function spread(){const f=(a:number,b:number)=>1/b;return f(...[2,0])}",
      "export function chain(){const a=[1,2];const b=[...a,a.pop(),...a];return 1/(b[3]-1)}"
    )
    expect(errors("bounds-out-of-range")).toEqual([1, 4])
    expect(proofs("bounds-out-of-range")).toEqual([2, 3, 5, 7])
    expect(errors("div-by-zero")).toEqual([6, 7])
  })
  test("replays a cyclic replacement and distinguishes equal length from equal contents", async () => {
    const { errors, proofs } = await probe(
      "export function cycle(){const n={tag:'x',kids:[]}; n.kids=[n];const q=[n];while(q[0]?.tag==='x'){q.splice(0,1,...q[0].kids)}return q}",
      "export function done(){const end={tag:'y',kids:[]};const q=[{tag:'x',kids:[end]}];while(q[0]?.tag==='x')q.splice(0,1,...q[0].kids);return q}",
      "interface Item{tag:string;kids:Item[]} export function open(xs:Item[]){const q=[...xs];while(q[0]?.tag==='x')q.splice(0,1,...q[0].kids);return q}"
    )
    expect(proofs("non-termination")).toEqual([2])
    expect(errors("non-termination")).toContain(1)
    expect(errors("bounds-out-of-range")).toEqual([])
  })
})
