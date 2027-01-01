import { expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { createVcCache } from "../src/verify/cache"
import { verifyTsModuleWithBayleaf, type TsDafnyVerifyResult } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const verify = async (code: string, signal?: AbortSignal) =>
  verifyTsModuleWithBayleaf(code, { ts, filePath: "unit.ts", backend: "native", resolveImports: false, timeoutMs: 15_000, cache: createVcCache(), signal })

const verified = (result: TsDafnyVerifyResult, ...functions: string[]) => {
  expect(result.status, result.findings.map((f) => f.message).join("\n")).toBe("verified")
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
  expect([...(result.verifiedFunctions ?? [])].sort()).toEqual(functions.sort())
}
const replayed = (result: TsDafnyVerifyResult, name: string) => {
  expect(result.status, result.findings.map((f) => f.message).join("\n")).toBe("sat")
  expect(result.findings).toContainEqual(expect.objectContaining({ functionName: name, ruleId: "ts/contract-violation" }))
  expect(result.counterexamples).toContainEqual(expect.objectContaining({ functionName: name, replayed: true, confirmedObligation: true }))
}

const nominal = String.raw`
declare class Phantom {
  private constructor()
  private readonly scalar: bigint
}
//@ type bigint
export type Quantity = Phantom & { readonly [Symbol.toStringTag]: "BigInt" }
export const encode = (input: bigint): Quantity => {
  //@ ensures \result == input
  return input as Quantity & bigint
}
export const decode = (packet: Quantity): bigint => {
  //@ ensures \result == packet
  return packet as Quantity & bigint
}`

it("checks both directions of an opaque scalar representation", async () => {
  const safe = await verify(nominal)
  verified(safe, "encode", "decode")
  expect(safe.dfySource).toContain("type Quantity = int")
  replayed(await verify(nominal.replace("return input", "return -input")), "encode")
  replayed(await verify(nominal.replace("return packet as Quantity & bigint", "return -(packet as Quantity & bigint)")), "decode")
}, 55_000)

it("proves an abstract type marker only while it has no runtime uses", async () => {
  const abstract = nominal.replace("declare class Phantom {\n  private constructor()", "declare abstract class Phantom {")
  verified(await verify(abstract), "encode", "decode")
  for (const source of [abstract.replace("abstract class", "class"), abstract + "\nclass Concrete extends Phantom {}", abstract + "\nconst leaked=Phantom"]) {
    const result = await verify(source)
    expect(result.status).toBe("unknown")
    expect(result.verifiedFunctions).toEqual([])
  }
}, 35_000)

it("refuses an unproved representation, a forged tag, and an observable class", async () => {
  for (const unproved of [
    nominal.replace("private constructor()", "constructor()"),
    nominal.replace("return input as", "return 0 as unknown as"),
    nominal.replace("readonly scalar: bigint", "readonly scalar: string"),
    nominal.replace("private readonly", "readonly"),
    "declare const Symbol: { readonly toStringTag: unique symbol }\n" + nominal,
  ]) {
    const result = await verify(unproved)
    expect(result.status).toBe("unknown")
    expect(result.verifiedFunctions).toEqual([])
  }
}, 45_000)

const nested = String.raw`
const signed = (x: bigint): bigint => {
  //@ ensures \result == -x
  const opposite = -x
  //@ assert opposite + x == 0n
  return opposite
}
const id = (x: bigint): bigint => x
export const read = (n: bigint): bigint => {
  //@ ensures \result == -n
  return id(signed(n))
}`
it("retains local proof steps when a statement-body helper occurs in a value expression", async () => {
  const safe = await verify(nested)
  verified(safe, "signed", "read")
  expect(safe.dfySource).toContain("function signed(")
  expect(safe.dfySource).toContain("assert ((opposite + x) == 0)")
  replayed(await verify(nested.replace("id(signed(n))", "id(signed(-n))")), "read")
  replayed(await verify(nested.replace("opposite + x == 0n", "opposite + x == 1n")), "signed")
}, 55_000)

const length = String.raw`
export const size = (s: string): bigint => {
  //@ ensures \result == BigInt(s.length) / 2n
  const widen = BigInt
  return widen(s.length) / 2n
}`
it("preserves BigInt division and requires an exact integer at the native conversion boundary", async () => {
  const safe = await verify(length)
  verified(safe, "size")
  expect(safe.dfySource).toContain("JsIntDiv(SpBigIntOfNumber(|s|), 2)")
  expect(safe.dfySource).toContain("requires IsSafeInt(x)")
  const bad = await verify(length.replace("return widen(s.length)", "return (widen(s.length) + 2n)"))
  replayed(bad, "size")
  expect(bad.counterexamples[0]?.bindings).toContain("result = 1n")
}, 40_000)

it("keeps a shadowed converter separate and refuses a fractional number domain", async () => {
  const shadow = String.raw`
const BigInt = (n: number): bigint => 3n
export const run = (): bigint => {
  //@ ensures \result == 1n
  return BigInt(1)
}`
  replayed(await verify(shadow), "run")
  const unsafe = await verify(
    length +
      String.raw`
export const parse = (n: number): bigint => {
  //@ requires 0 <= n && n < 18
  //@ ensures \result >= 0n
  return BigInt(n)
}`
  )
  expect(unsafe.status).toBe("unknown")
  expect(unsafe.verifiedFunctions).toEqual(["size"])
  expect(unsafe.receipt).toBeUndefined()
}, 45_000)

it("requires the UTF-16 code unit to exist before converting it to BigInt", async () => {
  const read = String.raw`
export const head = (text: string): bigint => {
  //@ requires text.length > 0
  //@ ensures 0n <= \result && \result <= 65535n
  return BigInt(text.charCodeAt(0))
}`
  const safe = await verify(read)
  verified(safe, "head")
  expect(safe.dfySource).toContain("SpBigIntOfNumber(SpUtf16Exact(SpUtf16CharCodeAt(")
  const cancelled = await verify(read, AbortSignal.abort())
  expect(cancelled.verifiedFunctions).toEqual([])
  expect(cancelled.receipt).toBeUndefined()
}, 40_000)

it("pairs finite selectors with feasible, nonzero tuples during source replay", async () => {
  const selector = String.raw`
type Action = "keep" | "shift" | "negate"
export const act = (a: bigint, b: bigint, c: bigint, d: bigint, mode: Action): bigint => {
  //@ requires a > 0n && a == b && b == c && c == d && d < 101n
  //@ ensures mode == "negate" ==> \result == -a
  return mode === "negate" ? -a : a
}`
  verified(await verify(selector), "act")
  const bad = await verify(selector.replace("? -a", "? a"))
  replayed(bad, "act")
  expect(bad.counterexamples[0]?.bindings).toContain('mode = "negate"')
}, 40_000)

const guarded = String.raw`
export const bridge = (value: number): number => {
  //@ ensures Number.isSafeInteger(value) ==> \result == value
  //@ ensures !Number.isSafeInteger(value) ==> \result == 9007199254740992
  if (!Number.isSafeInteger(value)) return 9007199254740992
  const narrow = Number
  return narrow(BigInt(value))
}`

it("requires an integer guard before decoding a Number and a safe bound before narrowing a BigInt", async () => {
  const good = await verify(guarded)
  verified(good, "bridge")
  expect(good.dfySource).toContain("SpNumberOfBigInt(SpBigIntOfRank(value))")
  expect(good.dfySource).toContain("JsMod(r, 18446744073709551616) == 0")
  replayed(await verify(guarded.replace("BigInt(value)", "-BigInt(value)")), "bridge")
  const missing = await verify(guarded.replace("if (!Number.isSafeInteger(value)) return 9007199254740992", ""))
  expect(missing.status).toBe("unknown")
  expect(missing.verifiedFunctions).toEqual([])
}, 58_000)

it("refuses a lossy narrow in an otherwise valid BigInt proof", async () => {
  const source = String.raw`
export const narrow = (value: bigint): number => {
  //@ requires -9007199254740991n <= value && value <= 9007199254740991n
  //@ ensures Number.isSafeInteger(\result) && BigInt(\result) == value
  return Number(value)
}`
  verified(await verify(source), "narrow")
  const bad = await verify(source.replace("value <= 9007199254740991n", "value <= 9007199254740993n"))
  // Out-of-range Number conversion fails the model precondition. A source
  // postcondition mismatch cannot validate a precondition counterexample.
  expect(bad.status).toBe("unknown")
  expect(bad.findings[0]?.message).toContain("precondition")
  expect(bad.verifiedFunctions).toEqual([])
  expect(bad.counterexamples).toEqual([])
  expect(BigInt(Number(9007199254740993n))).not.toEqual(9007199254740993n)
  replayed(await verify(source.replace("Number(value)", "Number(-value)")), "narrow")
}, 45_000)

it("keeps the native Number predicates non-coercing for BigInt without erasing an argument", async () => {
  const source = String.raw`
export const check = (v: bigint): boolean => {
  //@ ensures !\result
  const safe = Number.isSafeInteger
  return safe(v) || Number.isFinite(v) || Number.isInteger(v) || Number.isNaN(v)
}`
  verified(await verify(source), "check")
  const wrong = source.replace("!\\result", "\\result")
  replayed(await verify(wrong), "check")
  const throws = source.replace("safe(v)", "safe(1n / v)")
  const missing = await verify(throws)
  expect(missing.status).toBe("unknown")
  expect(missing.verifiedFunctions).toEqual([])
  const guarded = throws.replace("//@ ensures", "//@ requires v != 0n\n  //@ ensures")
  const ok = await verify(guarded)
  verified(ok, "check")
  expect(ok.dfySource).toContain("JsIntDiv(1, v)")
}, 65_000)

it("does not prove Number.isSafeInteger(1n)", async () => {
  const code = String.raw`
export const accepts = (n: bigint): boolean => {
  //@ requires n == 1n
  //@ ensures \result
  return Number.isSafeInteger(n)
}`
  const result = await verify(code)
  replayed(result, "accepts")
  expect(result.counterexamples[0]?.bindings).toContain("n = 1n")
  expect(Number.isSafeInteger(1n)).toBe(false)
}, 20_000)
