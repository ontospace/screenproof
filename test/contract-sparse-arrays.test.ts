import { describe, expect, it } from "bun:test"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const check = async (source: string) => verifyTsModuleWithBayleaf(source, { filePath: "array.ts", resolveImports: false, timeoutMs: 12_000 })
const proved = async (source: string) => {
  const result = await check(source)
  expect(result.status, result.reason).toBe("verified")
  expect(result.receipt?.assertionCount).toBeGreaterThan(0)
}
const hole = async (source: string) => {
  const result = await check(source)
  expect(result.status, result.reason).toBe("sat")
  expect(result.receipt).toBeUndefined()
  expect(result.counterexamples[0]?.replayed).toBe(true)
  expect(result.counterexamples[0]?.bindings).toContain("new Array(1)")
}

const alias = String.raw`//@ requires xs.length === 1
//@ ensures \result
function checkFirst(xs: number[]):boolean {
  const first=xs[0]!
  `
const indexed = String.raw`//@ requires Number.isInteger(i) && 0 <= i && i < xs.length
//@ requires i === j
//@ ensures \result
function equal(xs:(number|null)[], i:number, j:number):boolean {
`

describe("array slot presence in contract verification", () => {
  it("carries absence through aliases, non-null erasure, typeof, and truthiness", async () => {
    await hole(alias + "return first !== undefined }")
    await hole(alias + 'return typeof first === "number" }')
    await proved(alias + 'return typeof first === "undefined" || typeof first === "number" }')
    await proved(alias + "return first !== undefined || !first }")
    await proved(alias + "return first === undefined || Number.isNaN(first) || first > 0 || first <= 0 }")
  }, 30_000)
  it("separates nullable payloads, holes, and result annotations", async () => {
    await hole(alias.replace("number[]", "(number|null)[]") + "return first !== undefined }")
    await hole(String.raw`//@ requires xs.length===1
//@ ensures \result !== undefined
function head(xs:number[]):number{return xs[0]!}`)
    const bool = alias.replace("number[]", "boolean[]")
    await hole(bool + "return first===true || first===false }")
    await proved(bool + "return first===undefined || first===true || first===false }")
  }, 30_000)
  it("executes coalescing on a sparse element including the alternate branch", async () => {
    const read = String.raw`//@ requires xs.length === 1 && xs[0] === undefined
//@ ensures \result === 10
function choose(xs:number[]):number{const x=xs[0];return x ?? 10}`
    await proved(read)
    await hole(read.replace("?? 10", "?? 11"))
  }, 30_000)
  it("constrains repeated symbolic reads by key equality, including -0 and nested fields", async () => {
    await proved(indexed + "return Object.is(xs[i],xs[j+0]) }")
    await proved(indexed.replace("i === j", "i === j && Object.is(i,-0)") + "return Object.is(xs[i],xs[0]) }")
    await proved(indexed.replace("(number|null)", "{active:boolean}") + "return xs[i]===undefined || xs[i]!.active===xs[j]!.active }")
    const distinct = indexed.replace("i === j", "i===0 && j===1 && xs.length===2") + "return Object.is(xs[i],xs[j]) }"
    const result = await check(distinct)
    expect(result.status, result.reason).toBe("sat")
    expect(result.counterexamples[0]?.replayed).toBe(true)
  }, 30_000)
  it("does not treat an unconstrained numeric property as a valid array index", async () => {
    const result = await check(indexed.slice(indexed.indexOf("//@ requires i === j")) + "return Object.is(xs[i],xs[j]) }")
    expect(result.status).toBe("unknown")
    expect(result.receipt).toBeUndefined()
    expect(result.reason).toContain("numeric property")
  }, 30_000)
})
