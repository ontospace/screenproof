import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { createVcCache } from "../src/verify/cache"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const verify = async (code: string) =>
  verifyTsModuleWithBayleaf(code, { ts, filePath: "specification.ts", backend: "native", resolveImports: false, timeoutMs: 15_000, cache: createVcCache() })

const loop = String.raw`
export function count(n: bigint): bigint {
  //@ requires n >= 0n
  //@ ensures \result == n
  let index = 0n
  while (index < n) {
    //@ invariant 0n <= index && index <= n
    index += 1n
  }
  return index
}
export function consumer(n: bigint): bigint {
  //@ requires n >= 0n
  //@ ensures \result == count(n) + 1n
  return n + 1n
}
`
it("requires equivalence between a scalar loop and its specification function", async () => {
  const ok = await verify(loop)
  expect(ok.status, JSON.stringify(ok.findings)).toBe("verified")
  expect(ok.receipt?.engine).toBe("bayleaf")
  expect(ok.verifiedFunctions).toEqual(["count", "consumer"])
  expect(ok.dfySource).toContain("by method")
  expect(ok.dfySource).toContain("while ")
  const bad = await verify(loop.replace("return index", "return index + 1n"))
  expect(bad.status, JSON.stringify(bad.findings)).toBe("sat")
  expect(bad.verifiedFunctions).not.toContain("consumer")
  expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "count", confirmedObligation: true, replayed: true }))
}, 40_000)

it("bounds universal and existential string variables by the same runtime domain as formals", async () => {
  const proof = await verify(String.raw`
export function width(s: string): bigint {
  //@ ensures \result == BigInt(s.length)
  return BigInt(s.length)
}
export function nonnegative(): boolean {
  //@ ensures forall(s: string, width(s) >= 0n)
  //@ ensures exists(t: string, t == "" && width(t) == 0n)
  //@ assert width("") == 0n
  return true
}`)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.verifiedFunctions).toEqual(["width", "nonnegative"])
  expect(proof.dfySource).toContain("forall s: string :: ((|s| <= 9007199254740991) ==>")
  expect(proof.dfySource).toContain("exists t: string :: ((|t| <= 9007199254740991) &&")
}, 35_000)

const roundTrip = String.raw`
type Packet = { payload: bigint }
const unpack = (n: bigint): Packet => {
  //@ ensures \result.payload == n
  return { payload: n }
}
export const stamp = (n: bigint): bigint => {
  //@ ensures \result == n
  //@ ensures stamp(unpack(\result).payload) == \result
  const value = n + 0n
  return value
}`
it("checks the actual arguments of repeated deterministic scalar calls", async () => {
  const proof = await verify(roundTrip)
  expect(proof.status, JSON.stringify(proof.findings)).toBe("verified")
  expect(proof.verifiedFunctions).toEqual(["unpack", "stamp"])
  expect(proof.dfySource).toContain("payload")
  const different = await verify(roundTrip.replace("stamp(unpack(\\result).payload)", "stamp(unpack(\\result).payload + 1n)"))
  expect(different.status, JSON.stringify(different.findings)).toBe("sat")
  expect(different.counterexamples).toContainEqual(expect.objectContaining({ functionName: "stamp", confirmedObligation: true, replayed: true }))
}, 40_000)

it("refuses an object result, a repeated external effect, or a nonterminating repeated computation", async () => {
  const mutable = String.raw`
type Cell = { n: bigint }
export function fresh(n: bigint): Cell {
  //@ ensures fresh(n) === \result
  return { n }
}`
  const effect = "declare const consume: (n: bigint) => bigint\n" + roundTrip.replace("return value", "return consume(value)")
  const divergent = roundTrip.replace("return value", "return stamp(value)")
  const throwing = roundTrip.replace("return value", "if (value < 0n) throw Error('negative')\n return value")
  for (const source of [mutable, effect, divergent, throwing]) {
    const result = await verify(source)
    expect(result.status, JSON.stringify(result.findings)).toBe("unknown")
    expect(result.verifiedFunctions).not.toContain("stamp")
    expect(result.verifiedFunctions).not.toContain("fresh")
  }
}, 50_000)

it("retains the NaN counterexample and refuses congruence for Number", async () => {
  const unordered = roundTrip.replaceAll("bigint", "number").replace("n + 0n", "n")
  const result = await verify(unordered)
  expect(result.status).toBe("sat")
  expect(result.verifiedFunctions).toEqual([])
  expect(result.counterexamples).toContainEqual(expect.objectContaining({ functionName: "unpack", confirmedObligation: true, replayed: true }))
  expect(result.counterexamples[0]?.bindings).toContain("n = NaN")
  expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "stamp", ruleId: "ts/contract-error" }))
}, 35_000)
