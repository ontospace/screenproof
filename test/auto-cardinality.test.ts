import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const div = "ts/div-by-zero"
const dead = "ts/unreachable-or-assertion-fail"
const review = async (...lines: string[]) => {
  const run = await runAutoProofs([{ path: "size.ts", code: lines.join("\n") }], { enabledRuleIds: new Set([div, dead]) })
  return {
    problems: run.findings.map((f) => [f.location, f.code, f.severity]),
    proved: run.proved.filter((p) => p.ruleId === div).map((p) => p.subject),
  }
}

describe("collection cardinality in the Float64 heap", () => {
  test("aliases, tombstones, SameValueZero and clear use the same store", async () => {
    const result = await review(
      "export function zeros(){const s = new Set([0,-0,0]);return 1/(s.size-1)}",
      "export function nan(){const s = new Set([NaN,NaN]);return 1/(s.size-2)}",
      "export function update(){const m = new Map([[0,3]]); const a=m; a.set(-0,4);a.delete(9);return 1/(m.size-1)}",
      "export function remove(){const m = new Map([[1,2]]);m.delete(1);m.delete(1);return 1/(m.size+1)}",
      "export function erase(){const m = new Map([[1,2]]);const a=m; a.clear();return 1/m.size}",
      "export function copy(){const s = new Set([1,2]);const t=new Set(s);s.clear();return 1/(t.size-1)}",
      "export function absent(){const m = new Map();m.has(1);m.delete(1);return 1/m.size}",
      "export function special(){const s=new Set([undefined,null,undefined]);return 1/(s.size-1)}"
    )
    expect(result.problems).toEqual([1, 3, 5, 7].map((n) => ["size.ts:" + n, div, "error"]))
    expect(result.proved).toEqual([2, 4, 6, 8].map((n) => "size.ts:" + n))
  })

  test("symbolic keys can alias and the cardinality follows conditional updates", async () => {
    const result = await review(
      "export function union(x:number,y:number){const s=new Set([x,y]);return 1/s.size}",
      "export function equal(x:number,y:number){const s=new Set([x,y]);return 1/(s.size-1)}",
      "export function distinct(x:number,y:number){const s=new Set([x,y]);return 1/(s.size-2)}",
      "export function choice(b:boolean){const m=new Map([[1,2]]);if(b)m.delete(1);else m.set(1,0);return 1/m.size}",
      "export function removed(x:number){const m=new Map([[x,3]]);m.delete(x);return 1/(m.size-1)}"
    )
    expect(result.problems).toEqual([2, 3, 4].map((n) => ["size.ts:" + n, div, "error"]))
    expect(result.proved).toEqual(["size.ts:1", "size.ts:5"])
  })

  test("array length constrains a set constructed from an arbitrary input", async () => {
    const result = await review(
      "export function nonempty(xs:number[]){const s=new Set(xs);if(!xs.length)return 0;return 1/s.size}",
      "export function range(xs:number[]){const s=new Set(xs);return 1/(xs.length+1-s.size)}",
      "export function empty(xs:number[]){const s=new Set(xs);if(s.size===0)return xs.length;return 1/s.size}",
      "export function impossible(){const s=new Set([3,3]);if(s.size>1)return 2;return 1/s.size}"
    )
    expect(result.problems).toEqual([["size.ts:4", dead, "error"]])
    expect(result.proved).toEqual([1, 2, 3, 4].map((n) => "size.ts:" + n))
  })

  test("observed external keys constrain size on both sides of a read", async () => {
    const result = await review(
      "export function before(s:Set<number>){if(!s.has(1))return 0;return 1/s.size}",
      "export function after(s:Set<number>){const n=s.size;if(!s.has(1)||!s.has(2))return 0;return 1/(n-1)}",
      "export function insert(s:Set<number>){s.add(42);return 1/s.size}",
      "export function free(s:Set<number>){return 1/s.size}"
    )
    expect(result.problems).toEqual([["size.ts:4", div, "error"]])
    expect(result.proved).toEqual([1, 2, 3].map((n) => "size.ts:" + n))
  })
})

test("optional Map keys retain value types, membership and the undefined partition", async () => {
  const r = await review(
    "export function narrow(a:ReadonlyMap<string,number>,o:{name?:string}){const i=o.name===undefined?1:a.get(o.name);if(!i)return 0;return 1/i}",
    "export function total(a:ReadonlyMap<string,number>,o:{name?:string}){const i=o.name===undefined?1:a.get(o.name);if(i===undefined)return 0;return 1/i}",
    "export function missing(k?:string){const m=new Map<string|undefined,number>();m.set(k,3);m.set(undefined,0);return 1/m.get(k)!}"
  )
  expect(r.problems).toEqual([
    ["size.ts:2", div, "error"],
    ["size.ts:3", div, "error"],
  ])
  expect(r.proved).toEqual(["size.ts:1"])
})

test("a deletion replays on a small aliased map without inventing a rounded post-state", async () => {
  const code = [
    'export function erase(a:Map<string,string>,b:Map<string,string>){if(a.has("x")){b.delete("x");return a.get("x")!.trim()}}',
    'export function keep(a:Map<string,string>,b:Map<string,string>){if(a.has("x")){b.delete("y");return a.get("x")!.trim()}}',
  ].join("\n")
  const rule = "ts/unsafe-non-null-assertion"
  const result = await runAutoProofs([{ path: "delete.ts", code }], { enabledRuleIds: new Set([rule]) })
  expect(result.findings).toHaveLength(1)
  expect(result.findings[0]?.counterexample).toContain("b === a")
  expect(result.findings[0]).toMatchObject({ code: rule, location: "delete.ts:1", level: "smt-proved", severity: "error" })
  expect(result.findings[0]?.counterexample).not.toContain("after mutation")
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: rule, subject: "delete.ts:2" }))
  const functions = Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replaceAll("export ", "")) + ";return {erase,keep}")()
  const map = new Map([["x", " saved "]])
  expect(functions.keep(map, map)).toBe("saved")
  expect(() => functions.erase(map, map)).toThrow(TypeError)
})
