import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
const analyze = async (lines: string[]) => {
  const r = await runAutoProofs([{ path: "case.ts", code: lines.join("\n") }])
  const errors = (line: number) => r.findings.filter((f) => f.location === "case.ts:" + line)
  const proved = (line: number, id: string) => r.proved.filter((p) => p.subject === "case.ts:" + line && p.ruleId === id)
  return { r, errors, proved }
}
const div = "ts/div-by-zero",
  nn = "ts/unsafe-non-null-assertion",
  bounds = "ts/bounds-out-of-range",
  loop = "ts/non-termination"

describe("control flow and array stores", () => {
  test("arbitrary callbacks include the failing later index and use the mapped result type", async () => {
    const { errors, proved, r } = await analyze([
      "export function bad(xs:number[]){return xs.map((x,i)=>1/(i-17))}",
      "export function ok(xs:number[]){return xs.map((x,i)=>1/(i+1))}",
      "export function absent(xs:number[]){if(!xs.length)return;return xs.map(()=>undefined)[0]!}",
      "export function past(xs:number[]){if(!xs.length)return;return xs.map(x=>x+1)[0]!}",
    ])
    expect(errors(1)).toHaveLength(1)
    const e = errors(1)[0]!
    expect(e).toMatchObject({ code: div, severity: "error" })
    const index = Number(e.counterexample?.match(/iteration = (\d+)/)?.[1])
    const length = Number(e.counterexample?.match(/xs\.length = (\d+)/)?.[1])
    expect(index).toBe(17)
    expect(length).toBeGreaterThan(index)
    expect(length).toBeLessThan(100)
    expect(Array.from({ length }, (_, i) => 1 / (i - 17))[index]).toBe(Infinity)
    expect(proved(1, div)).toHaveLength(0)
    expect(proved(2, div)).toHaveLength(1)
    expect(errors(3)).toMatchObject([{ code: nn, severity: "error" }])
    expect(proved(4, nn)).toHaveLength(1)
    expect(r.findings).toHaveLength(2)
  }, 15000)
  test("finite iteration preserves early exit, accumulator, state, holes, and callback return values", async () => {
    const { r, errors, proved } = await analyze([
      "export function short(){return [1,2,3].some((x,i)=>i===0 || 1/(i-1))}",
      "export function run(){return [1,2,3].every((x,i)=>i===0 || 1/(i-1))}",
      "export function mapok(){const a=[1,2].map((x,i)=>x-i);return 1/a[1]!}",
      "export function find(){const a=[1,2].find(n=>n===3);return a!}",
      "export function filter(){const a=[0,1].filter(n=>n!==0);return 1/a[0]!}",
      "export function assigned(){let i=0;[1,2,3].forEach(()=>i++);return 1/(i-3)}",
      "export function small(){return [0,1].reduce((a,n)=>a/n,1)}",
      "export function sparse(){let i=0;[1,,3].forEach(()=>i++);return 1/(i-3)}",
      "export function right(){return [1,2,3].reduceRight((a,n)=>a/(n-2),1)}",
      "export function last(){return [7,5].findLastIndex((v,i)=>i===1||1/i===0)}",
    ])
    expect(r.findings.map((f) => f.location)).toEqual([2, 4, 6, 7, 9].map((n) => "case.ts:" + n))
    expect(r.findings.every((f) => f.severity === "error")).toBe(true)
    expect(errors(4)[0]!.code).toBe(nn)
    for (const n of [3, 5, 8]) expect(proved(n, div)).toHaveLength(1)
  }, 12000)
  test("versions of a store keep exact elements under projection, alias writes, truncation and clamping", async () => {
    const { r, errors, proved } = await analyze([
      "export function sparse(){const xs=[1,,3];return [xs[0]!,xs[1]!,xs[2]!]}",
      "export function shift(){const a=[5,0];const b=a.slice();a.shift();return [1/a[0]!,1/b[0]!]}",
      "export function push(){const a=new Array(3);a.push(1);return [a[2]!,a[3]!]}",
      "export function cut(){const a=[1,2,3];a.length=1; a.length=3;return [a[0]!,a[1]!,a[2]!]}",
      "export function edit(){const a=[1,0,3];const b=a.splice(1,1,2);return [1/a[1]!,1/b[0]!]}",
      "export function fill(){const a=new Array(4).fill(7,1);return [a[0]!,a[1]!]}",
      "export function reverse(){const a=[0,1];a.reverse();return [1/a[0]!,1/a[1]!]}",
      "export function rest(){const [x,...xs]=[1,,3];return [xs[0]!,xs[1]!]}",
      "export function indexed(xs:number[],i:number){if(Number.isInteger(i)&&0<=i&&i<xs.length){const b=xs;b[i]=0;return 1/xs[i]!}}",
      "export function typed(){const a=new Uint8ClampedArray(3);a[1]=0.5; a[2]=1.5;return [1/a[0]!,1/a[1]!,1/a[2]!]}",
      "export function u8(a:Uint8Array){if(a.length)return 1/(a[0]!-300)}",
    ])
    expect(r.findings.every((f) => f.severity === "error")).toBe(true)
    for (const n of [1, 3, 6, 8]) expect(errors(n)).toMatchObject([{ code: nn }])
    expect(errors(4)).toMatchObject([{ code: nn }, { code: nn }])
    for (const n of [2, 5, 7, 9]) expect(errors(n)).toMatchObject([{ code: div }])
    expect(errors(10)).toMatchObject([{ code: div }, { code: div }])
    expect(r.findings).toHaveLength(12)
    expect(proved(1, nn)).toHaveLength(2)
    for (const n of [2, 5, 7, 10, 11]) expect(proved(n, div)).toHaveLength(1)
  }, 15000)
  test("indexOf witnesses have to agree with the searched array", async () => {
    const { errors, proved } = await analyze([
      "export function hit(){const a=[1,3];return a[a.indexOf(1)]!}",
      "export function miss(){const a=[1,3];return a[a.indexOf(2)]!}",
      "export function nan(xs:number[]){if(!xs.length)return;const i=xs.indexOf(xs[0]!);return xs[i]!}",
      "export function first(xs:number[]){if(!xs.length||Number.isNaN(xs[0]!))return;return xs[xs.indexOf(xs[0]!)]!}",
      "export function skips(){const h=[,1,2];return h[h.indexOf(undefined)]!}",
      "export function includes(){const h=[,1,2];return h.includes(undefined)?1:1/0}",
    ])
    expect(proved(1, bounds)).toHaveLength(1)
    expect(errors(2).find((f) => f.code === bounds)?.counterexample).toContain("index = -1")
    const example = errors(3).find((f) => f.code === bounds)?.counterexample
    expect(example).toContain("xs[0] = NaN")
    expect(example).not.toContain("xs[1] =")
    expect(errors(4)).toEqual([])
    expect(proved(4, bounds).length).toBeGreaterThanOrEqual(2)
    expect(errors(5)).toHaveLength(2)
    expect(errors(6)).toEqual([])
  }, 15000)
  test("destructuring partitions heap aliases, evaluates defaults and preserves structural rankings", async () => {
    const { r, errors, proved } = await analyze([
      "type Link={next?:Link;value:number}",
      "export function reset(n:Link){if(n.next){const x=n.next;n.next=undefined;x.next=n;return reset(x)}}",
      "export function guarded(n:Link){const {next}=n;if(next&&next===n)return guarded(next)}",
      "export function pull(n:Link){if(n.next){const {next}=n;n.next=undefined;return pull(next)}}",
      "export function all(n:Link){while(n.next){const x=n.next;n.next=undefined;n=x}return n}",
      "export function write(x:Link){const {next}=x;if(next&&x.value!==0){next.value=0;return 1/x.value}}",
      "export function defaults({n=0}:{n?:number}){return 1/n}",
      "export function ok({n=2}:{n?:number}){return n===0?0:1/n}",
      "export function alloc(n:Link){if(n.next){n.next=undefined;const b={value:0,next:n};return alloc(b)}}",
    ])
    for (const n of [2, 3]) expect(errors(n)).toMatchObject([{ code: loop, severity: "error", counterexample: expect.stringContaining("n.next === n") }])
    for (const n of [4, 5]) expect(proved(n, loop)[0]?.property).toContain("present .next fields")
    expect(errors(6)[0]?.counterexample).toContain("x.next === x")
    expect(errors(7)[0]?.counterexample).toContain("undefined")
    expect(proved(8, div)).toHaveLength(1)
    expect(proved(9, loop)).toHaveLength(0)
    expect(r.findings.every((f) => f.code !== "ts/unreachable-or-assertion-fail")).toBe(true)
  }, 15000)
})

test("distinguishes a loop cursor from another live reference that can restore the link", async () => {
  const { errors, proved } = await analyze([
    "type Link={next?:Link;value:number}",
    "export function drain(n:Link){while(n.next){const {next}=n;n.next=undefined;n=next}return n}",
    "export function restore(n:Link,spare:Link){while(n.next){const x=n.next;n.next=undefined;spare.next=n;n=x}return n}",
    "export function shared(n:Link,spare:Link){while(n.next){const x=n.next;n.next=undefined;n=x}return spare}",
  ])
  expect(proved(2, loop)[0]).toMatchObject({ level: "static-ir-proved", property: expect.stringContaining("present .next fields") })
  expect(errors(3)).toMatchObject([{ code: loop, severity: "error", counterexample: expect.stringContaining("spare === n, n.next === n") }])
  expect(proved(3, loop)).toEqual([])
  expect(errors(4)).toMatchObject([{ code: loop, severity: "inconclusive", message: expect.stringContaining("loop reassigns reference n") }])
  expect(proved(4, loop)).toEqual([])
})
