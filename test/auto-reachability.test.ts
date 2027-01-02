import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const rule = "ts/unreachable-or-assertion-fail"
const code = `
function make(x:unknown,y:unknown):Date {
  if(typeof x==="function") return x(y)
  if(x && typeof x==="object" && "create" in x) return (x.create as (a:unknown)=>Date)(y)
  if(x instanceof Date) return new (x.constructor as new(a:unknown)=>Date)(y)
  return new Date(y as string)
}
function coerce(d:unknown,fn?:Function){return make(fn||d,d)}
function ok(v:unknown){return !((!(v instanceof Date||Object.prototype.toString.call(v)==="[object Date]")&&typeof v!=="number")||isNaN(+coerce(v)))}
export function format(d:Date|number|string,opts?:{create?:(a:unknown)=>Date}){
  const y=coerce(d,opts?.create)
  if(!ok(y)) throw new Error()
  const other=coerce(y)
  return y.getFullYear()
}`
const audit = async (source: string) => runAutoProofs([{ path: "calendar.ts", code: source }], { enabledRuleIds: new Set([rule]) })

describe("reachability after state compression", () => {
  test("a feasible predecessor with no remaining guard defeats unsatisfiable siblings", async () => {
    const source = new Bun.Transpiler({ loader: "ts" }).transformSync(code)
    const run = Function(source.replace("export function format", "function format") + "\nreturn format")() as (value: Date) => number
    expect(run(new Date(2026, 5, 28))).toBe(2026)
    const result = await audit(code)
    expect(result.findings).toEqual([])
    expect(result.proved.some((p) => p.subject?.endsWith(":13"))).toBe(false)
  })
  test("an unconditional exit on every path still proves a dead fallback", async () => {
    const result = await audit(code.replace("return y.getFullYear()", "if (y) return other; else throw new Error(); return y.getFullYear()"))
    expect(result.findings).toContainEqual(expect.objectContaining({ severity: "error", code: rule, message: expect.stringContaining("return y.getFullYear()") }))
  })
})
