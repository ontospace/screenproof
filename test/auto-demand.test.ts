import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const check = async (...statements: string[]) => {
  const { findings, proved } = await runAutoProofs([
    { path: "src/missing.ts", code: "export default (x:unknown):x is undefined=>x===undefined" },
    { path: "src/demo.ts", code: "import absent from './missing';" + statements.join("\n") },
  ])
  const code = "ts/bounds-out-of-range"
  const issues = findings.filter((f) => f.code === code)
  const errors = issues.filter((f) => f.severity === "error").map((f) => f.location)
  const claims = proved.filter((p) => p.ruleId === code).map((p) => p.subject)
  return { errors, issues, claims }
}

describe("bounds follow the identity and evaluation path of a read", () => {
  test("accepts probes through aliases and imported predicates, while retaining unsafe uses", async () => {
    const { issues, errors, claims } = await check(
      "export function local(xs:{ok:boolean}[]){const item=xs[0];const x=item;if(!x||!item.ok)return false;return x.ok}",
      "export function good(xs:number[],i:number){const v=xs[i];if(absent(v))return 0;return v+1}",
      "export function inverted(xs:number[]){const v=xs[0];if(!absent(v))return 0;return v+1}",
      "export function unused(xs:number[],i:number){return absent(xs[i])}",
      "export function bad(xs:{x:number}[]){const item=xs[0]; if(!item) return item.x;return 0}",
      "export function unrelated(xs:number[],i:number){const item=xs[i];if(absent(xs[0]))return 0;return item+1}"
    )
    expect(errors).toEqual([3, 5, 6].map((n) => "src/demo.ts:" + n))
    expect(issues).toHaveLength(3)
    expect(claims).toEqual([1, 2].map((n) => "src/demo.ts:" + n))
  })
  test("tracks indexing before writes, optional receivers, merged values and repeated uses", async () => {
    const { errors, claims } = await check(
      "export function first(xs:number[]){const v=xs[0];xs.length=1;return v+1}",
      "export function copied(xs:number[]){const v=xs[0];xs.length=0;if(v===undefined)return -1;return v+1}",
      "export function merge(xs:number[],a:boolean,b:boolean){const v=a?xs[0]:b?xs[1]:xs[2];if(v===undefined)return 0;return v*4}",
      "export function optional(xs?:number[]){return xs?.[1]}",
      "export function fallback(xs?:number[]){return xs?.[1]??0}",
      "export function escape(xs:number[],b:boolean){const a=xs[0];if(b&&a===undefined)return 0;return a+1}",
      "export function later(xs:number[],v:boolean){const a=xs[0];if(a===undefined&&v)return 0;return a!}",
      "export function checked(xs:{id:number}[]){const p=xs[0];return p?.id??0}"
    )
    expect(errors).toEqual([1, 4, 6, 7].map((n) => "src/demo.ts:" + n))
    expect(claims).toContain("src/demo.ts:2")
    expect(claims.filter((p) => p === "src/demo.ts:3")).toHaveLength(3)
  })
})

test("an optional target accepts absence but a subsequent dereference still requires the original slot", async () => {
  const { errors } = await check(
    "export function insert<T>(xs:(T|undefined)[],i:number){xs.splice(0,0,xs.splice(i,1)[0]);return xs}",
    "export function strict(xs:number[],i:number){xs.splice(0,0,xs.splice(i,1)[0]);return xs}",
    "export function store(xs:(number|undefined)[]){const a=[5];xs.push(a[2]);return 42}",
    "export function use(xs:({id:string}|undefined)[]){const a=[{id:'a'}];xs.unshift(a[1]);return xs[0].id}",
    "export function guard(xs:number[],i:number,other:(number|undefined)[]){const item=xs[i];other.push(item);return item+1}"
  )
  expect(errors).toEqual([2, 4, 5].map((i) => "src/demo.ts:" + i))
})
