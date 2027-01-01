import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const bounds = "ts/bounds-out-of-range"
const nil = "ts/unsafe-non-null-assertion"
const div = "ts/div-by-zero"
const check = async (...code: string[]) => {
  const result = await runAutoProofs([{ path: "indexed.ts", code: code.join("\n") }], { enabledRuleIds: new Set([bounds, nil, div]) })
  const proofs = (line: number, rule: string) => result.proved.filter((p) => p.ruleId === rule && p.subject === "indexed.ts:" + line)
  const issues = (line: number, rule: string) => result.findings.filter((f) => f.code === rule && f.location === "indexed.ts:" + line)
  return { result, proofs, issues }
}

describe("indexed stores and HasProperty", () => {
  test("append, gap and old-element reads see the updated heap through aliases", async () => {
    const { proofs, issues } = await check(
      "export function append(){const a=[7], b=a; b[a.length]=2; return 1/(a.length-1)+a[1]!}",
      "export function sparse(){const a=[7], b=a; b[3]=2; return [a[0]!,a[1]!,a[2]!,a[3]!]}",
      "export function hole(){const a=[7];a[3]=2; return 1/((1 in a)||(2 in a)?0:1)}",
      "export function present(){const a=[7];a[3]=undefined;return 1/((3 in a)?0:1)}",
      "export function fixed(){const a=new Uint8Array(2); a[2]=1;return 1/((2 in a)||a.length!==2?0:1)}",
      "export function grow(){const a=[1];a[3]=1;return a[4]}"
    )
    expect(proofs(1, div)).toHaveLength(1)
    expect(proofs(1, nil)).toHaveLength(1)
    expect(issues(2, nil)).toMatchObject([{ severity: "error" }, { severity: "error" }])
    expect(proofs(2, nil)).toHaveLength(2)
    expect(proofs(3, div)).toHaveLength(1)
    expect(issues(4, div)).toMatchObject([{ severity: "error" }])
    expect(proofs(5, div)).toHaveLength(1)
    expect(issues(6, bounds)).toMatchObject([{ severity: "error" }])
  })
  test("a prior membership check constrains reads only while the same store survives", async () => {
    const { proofs, issues } = await check(
      "export function valid(a:number[]){if(2 in a)return a[2]+1}",
      "export function invalid(a:number[]){const b=a;if('2' in a){b.length=1;return a[2]+1}}",
      "export function different(a:number[]){const b=[3];if(2 in a)return b[2]+1}",
      "export function caught(){try{return 1/((2 in null)?1:2)}catch{return 1/0}}",
      "export function own(){const a={x:undefined};return 1/('x' in a?0:1)}"
    )
    expect(proofs(1, bounds)).toHaveLength(1)
    expect(issues(2, bounds)).toMatchObject([{ severity: "error" }])
    expect(issues(3, bounds)).toMatchObject([{ severity: "error" }])
    expect(issues(4, div)).toMatchObject([{ severity: "error" }])
    expect(issues(5, div)).toMatchObject([{ severity: "error" }])
  })
  test("read-modify-write checks the old value and evaluates the key only once", async () => {
    const { proofs, issues } = await check(
      "export function post(){const a=[3];a[a.length]++;return a}",
      "export function add(){const a=[3];a['1']+=2;return a}",
      "export function once(){let i=0;const a=[3];a[i++]++;return 1/(i-1)}",
      "export function direct(){const a=[3];a[1]=4;return 1/(a[1]-4)}"
    )
    for (const n of [1, 2]) expect(issues(n, bounds)).toMatchObject([{ severity: "error" }])
    expect(proofs(3, bounds)).toHaveLength(1)
    expect(issues(3, div)).toMatchObject([{ severity: "error" }])
    expect(issues(4, bounds)).toHaveLength(0)
    expect(issues(4, div)).toMatchObject([{ severity: "error" }])
  })
})

test("steady store effects have an independent proof across joins and unknown code", async () => {
  const { result, issues } = await check(
    "export function append(a:[string,string,string?,string?]){",
    " const out = [a[0],a[1]]",
    " if(2 in a)out[2]=a[2]",
    " if(3 in a)out[3]=a[3]",
    " out[out.length]=1",
    " return out",
    "}",
    "export function opaque(){const xs=[0];declareOpaque();xs[3]=22;return xs}",
    "export function alias(){const xs=[0];const b=xs;b.length=42;xs[2]=1;return xs}",
    "export function escape(){const xs=[0]; const fn=()=>xs;take(fn);xs[2]=1;return xs}",
    "export function deadGuard(a:number[]){const b=[0];if(2 in a){a.length=0;b[2]=a[2]}return b}",
    "export function fixed(){const xs=new Uint16Array(2);xs[2]=1;return xs}",
    "export function negative(){const xs=[0]; xs[-1]=1; return xs.length}",
    "export function jumbo(){const xs=[0];xs[4294967295]=1;return xs.length}",
    "export function fractional(){const xs=[0];xs[0.5]=1;return xs.length}"
  )
  const stores = result.proved.filter((p) => p.ruleId === bounds && p.property.includes("At the store"))
  // On line 11, the old array was truncated. The RHS read fails, but
  // storing that value in a different array still creates the slot.
  expect(stores.map((p) => p.subject)).toEqual(["indexed.ts:3", "indexed.ts:4", "indexed.ts:5", "indexed.ts:8", "indexed.ts:11"])
  expect(stores.at(-1)?.property).toContain("b[2]")
  for (const i of [3, 4]) {
    expect(issues(i, bounds)).toEqual([])
    expect(result.proved.filter((p) => p.ruleId === bounds && p.subject === "indexed.ts:" + i)).toHaveLength(2)
  }
  expect(issues(11, bounds)).toMatchObject([{ severity: "error" }])
})
