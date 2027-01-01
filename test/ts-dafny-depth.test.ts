import { describe, expect, it } from "bun:test"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import { findExecutableOnPath } from "../src/verify/smt"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"
import type { TsDafnyVerifyOptions, TsDafnyVerifyResult } from "../src/verify/ts-dafny/types"

const verify = async (name: string, code: string, options: TsDafnyVerifyOptions = {}) =>
  verifyTsModuleWithBayleaf(code, {
    filePath: `${name}.ts`,
    timeoutMs: 12_000,
    resolveImports: false,
    cache: createVcCache(),
    ...options,
  })
const bayleaf = findBayleafBinary() !== undefined
const z3 = findExecutableOnPath("z3") !== undefined

const expectProof = (result: TsDafnyVerifyResult, engine: "bayleaf" | "smt", functions = 1): void => {
  expect(result.status).toBe("verified")
  expect(result.verifiedCount).toBe(functions)
  expect(result.receipt).toMatchObject({ engine, status: "verified" })
  expect(result.findings.filter((finding) => finding.severity === "inconclusive" || finding.severity === "error")).toEqual([])
}

const violation = (result: TsDafnyVerifyResult, functionName: string, expectedWitness: string | RegExp): void => {
  expect(result.status).toBe("sat")
  const finding = result.findings.find((candidate) => candidate.ruleId === "ts/contract-violation")
  expect(finding).toMatchObject({ filePath: result.filePath, functionName, severity: "error", level: "smt-proved" })
  if (typeof expectedWitness === "string") expect(finding?.counterexample).toContain(expectedWitness)
  else expect(finding?.counterexample).toMatch(expectedWitness)
}

describe("JavaScript Float64 contract lowering", () => {
  it.skipIf(!z3)(
    "distinguishes rounding ties, the preceding float, and signed zero",
    async () => {
      const roundSource = (literal: string, contract: string): string => `
      const math = Math
      //@ requires amount === ${literal}
      //@ ensures ${contract}
      export function snapAmount(amount: number): number {
        const { round: renamedRound } = math
        return renamedRound(amount)
      }
    `
      expectProof(await verify("preceding-float", roundSource("0.49999999999999994", "\\result === 0")), "smt")
      expectProof(await verify("negative-zero", roundSource("-0.5", "Object.is(\\result, -0)")), "smt")
      violation(await verify("positive-zero", roundSource("-0.5", "Object.is(\\result, 0)")), "snapAmount", /amount = -0\.5, result = -0/)
      expect(Object.is(Math.round(-0.5), -0)).toBe(true)
      expect(Math.round(0.49999999999999994)).toBe(0)
    },
    35_000
  )

  it.skipIf(!z3)(
    "lowers Number predicates with lexical aliases and non-finite values",
    async () => {
      const source = `
      const check = Number["isFinite"]
      //@ ensures \\result || Number.isNaN(sample) || sample > Number.MAX_VALUE || sample < -Number.MAX_VALUE
      export function inspect(sample: number): boolean {
        const alias = check
        return alias(sample)
      }
    `
      expectProof(await verify("finite-complement", source), "smt")
      const bad = source.replace("\\result || Number.isNaN(sample) || sample > Number.MAX_VALUE || sample < -Number.MAX_VALUE", "\\result")
      violation(await verify("finite-invalid", bad), "inspect", /sample = (?:-?Infinity|NaN), result = false/)
      expect(Number.isFinite(Infinity)).toBe(false)
      expect(Number.isNaN(Infinity)).toBe(false)
    },
    35_000
  )

  it.skipIf(!z3)(
    "models truncating remainder on negative fractions and negative zero",
    async () => {
      const source = `
      //@ requires amount === -1.5
      //@ ensures \\result === -0.5
      export function tailFraction(amount: number): number {
        let copied = amount
        if (!Number.isFinite(copied)) { copied = 0 }
        return copied % 1
      }
    `
      expectProof(await verify("negative-remainder", source), "smt")
      violation(await verify("positive-remainder", source.replace("\\result === -0.5", "\\result >= 0")), "tailFraction", "amount = -1.5, result = -0.5")
      expect(-1.5 % 1).toBe(-0.5)
      expectProof(
        await verify(
          "signed-remainder",
          `
      //@ requires value === -3
      //@ ensures Object.is(\\result, -0)
      export function residue(value: number): number { return value % 1 }
    `
        ),
        "smt"
      )
      expect(Object.is(-3 % 1, -0)).toBe(true)
    },
    40_000
  )

  it.skipIf(!z3)(
    "checks NaN in record fields and array reads with a replayable input",
    async () => {
      const record = `
      interface Trial { sample: number }
      //@ ensures \\result === true
      export function orders(trial: Trial): boolean {
        const copy = trial
        return copy.sample >= 0 || copy.sample < 0
      }
    `
      violation(await verify("record-nan", record), "orders", "trial.sample = NaN")
      expectProof(await verify("record-nan-guarded", record.replace("return copy.sample", "return Number.isNaN(copy.sample) || copy.sample")), "smt")
      const items = `
      //@ ensures \\result === true
      export function orders(items: number[]): boolean {
        return items.length === 0 || items[0]! >= 0 || items[0]! < 0
      }
    `
      violation(await verify("array-nan", items), "orders", "result = false")
      const trial = { sample: NaN }
      const sample = [NaN]
      expect(trial.sample >= 0 || trial.sample < 0).toBe(false)
      expect(sample.length === 0 || sample[0]! >= 0 || sample[0]! < 0).toBe(false)
    },
    40_000
  )

  it.skipIf(!z3)(
    "withholds a proof when the engine is interrupted or a sibling has unlowered behavior",
    async () => {
      const code = `
      //@ ensures Number.isFinite(\\result) || Number.isNaN(\\result) || \\result > Number.MAX_VALUE || \\result < -Number.MAX_VALUE
      export function identity(x: number): number { return x }
      //@ ensures \\result > 0
      export function unknown(x: number): number { return unknownHostFunction(x) }
    `
      const incomplete = await verify("unsupported-sibling", code)
      expect(incomplete.status).toBe("unknown")
      expect(incomplete.receipt).toBeUndefined()
      expect(incomplete.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-error", severity: "inconclusive" }))

      const signal = AbortSignal.abort()
      const cancelled = await verify(
        "cancelled",
        `
      //@ ensures Number.isFinite(\\result) || Number.isNaN(\\result) || \\result > Number.MAX_VALUE || \\result < -Number.MAX_VALUE
      export function identity(x: number): number { return x }
    `,
        { signal }
      )
      expect(["unknown", "timeout"]).toContain(cancelled.status)
      expect(cancelled.receipt).toBeUndefined()
    },
    25_000
  )
  it.skipIf(!z3)(
    "refutes a completed path through a bounded do-while",
    async () => {
      const source = `
      //@ requires Number.isSafeInteger(limit) && limit >= 0 && limit <= Number.MAX_SAFE_INTEGER
      //@ ensures \\result <= limit
      export function stepByTwo(limit: number): number {
        let count = 0
        do {
          //@ invariant 0 <= count && count <= limit + 1
          //@ decreases limit + 1 - count
          count += 2
        } while (count < limit)
        return count
      }
    `
      const result = await verify("bounded-counterexample", source)
      violation(result, "stepByTwo", /limit = -?\d+, result = \d+/)
      const values = result.findings[0]?.counterexample?.match(/limit = (-?\d+), result = (\d+)/)
      const limit = Number(values?.[1])
      let count = 0
      do {
        count += 2
      } while (count < limit)
      expect(count).toBe(Number(values?.[2]))
      expect(count).toBeGreaterThan(limit)
    },
    25_000
  )
})

describe("JavaScript values lowered to Dafny", () => {
  it.skipIf(!bayleaf)(
    "distinguishes null and undefined and preserves an aliased nullish fallback",
    async () => {
      const source = `
      //@ requires source != null
      //@ ensures \\result === true
      export function isSet(source: number | null | undefined): boolean {
        const renamed = source
        return renamed !== undefined
      }
    `
      expectProof(await verify("both-absent", source), "bayleaf")
      violation(await verify("only-null-excluded", source.replace("source != null", "source !== null")), "isSet", "result = false")
      const nonNullish = (value: string | null | undefined): boolean => value !== null && value !== undefined
      expect(nonNullish(undefined)).toBe(false)
      expectProof(
        await verify(
          "fallback-null",
          `
      //@ ensures \\result !== undefined
      export function normalize(input: string | null | undefined): string | null {
        const alias = input
        return alias ?? null
      }
    `
        ),
        "bayleaf"
      )
    },
    35_000
  )

  it.skipIf(!bayleaf)(
    "counts and returns UTF-16 code units in the native and WASM proof paths",
    async () => {
      const source = `
      //@ requires word === "😀w"
      //@ ensures \\result === "\\uDE00"
      export function secondUnit(word: string): string {
        const alias = word
        return alias.charAt(1)
      }
    `
      expectProof(await verify("utf16-native", source, { backend: "native" }), "bayleaf")
      expectProof(await verify("utf16-wasm", source, { backend: "wasm" }), "bayleaf")
      violation(await verify("utf16-scalar-mutation", source.replace("\\uDE00", "w")), "secondUnit", /word = "😀w"|result/)
      expect("😀w".charAt(1)).toBe("\uDE00")
    },
    45_000
  )

  it.skipIf(!bayleaf)(
    "keeps Unicode modes distinct in the shared Bayleaf cache",
    async () => {
      const source = 'lemma UnitCount() ensures |"😀"| == 2 {}'
      const cache = createVcCache()
      const utf16 = await proveDafnyWithBayleaf(source, { backend: "native", cache, utf16: true })
      expect(utf16.status).toBe("verified")
      expect(utf16.receipt?.engine).toBe("bayleaf")
      const scalar = await proveDafnyWithBayleaf(source, { backend: "native", cache })
      expect(scalar.status).toBe("sat")
      expect(scalar.cached).toBe(false)
    },
    30_000
  )

  it.skipIf(!bayleaf)(
    "lowers Unicode expansion and contextual case conversion",
    async () => {
      const upper = `
      //@ requires word === "ß"
      //@ ensures \\result === "SS"
      export function expand(word: string): string { return word.toUpperCase() }
    `
      expectProof(await verify("case-expansion", upper), "bayleaf")
      violation(await verify("case-truncation", upper.replace('\\result === "SS"', '\\result === "S"')), "expand", /word = "ß"|result/)
      expectProof(
        await verify(
          "final-sigma",
          `
      //@ requires word === "ΟΣ"
      //@ ensures \\result === "ος"
      export function finalSigma(word: string): string { return word.toLowerCase() }
    `
        ),
        "bayleaf"
      )
      expect("ß".toUpperCase()).toBe("SS")
      expect("ΟΣ".toLowerCase()).toBe("ος")
    },
    45_000
  )

  it.skipIf(!bayleaf)(
    "retains literal type refinements on input and result fields and separates identity from contents",
    async () => {
      const source = `
      type Status = "resting" | "done"
      interface Session { status: Status; closed: boolean }
      //@ ensures \\result <==> status === "done"
      export function isDone(status: Status): boolean { return status === "done" }
      //@ ensures \\result <==> (isDone(session.status) ==> session.closed)
      export function valid(session: Session): boolean { return !isDone(session.status) || session.closed }
      //@ requires valid(session)
      //@ ensures valid(\\result)
      //@ ensures \\result === session
      export function retain(session: Session): Session { return session }
    `
      expectProof(await verify("record-type-and-identity", source), "bayleaf", 3)
      const copied = source.replace("return session }", "return { status: session.status, closed: session.closed } }")
      const bad = await verify("record-copy-is-distinct", copied)
      expect(bad.status).toBe("sat")
      expect(bad.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "retain", level: "smt-proved" }))
      const input = { status: "resting", closed: false }
      const copy = { ...input }
      expect(copy).not.toBe(input)
    },
    45_000
  )

  it.skipIf(!bayleaf)(
    "tracks an in-place array update through a destructured alias",
    async () => {
      const source = `
      //@ requires Number.isSafeInteger(size) && size === 0 && original.length === size
      //@ ensures \\result === 1
      export function append(original: number[], size: number): number {
        const [alias] = [original]
        alias.push(7)
        return original.length
      }
    `
      expectProof(await verify("alias-append", source), "bayleaf")
      violation(await verify("alias-append-mutation", source.replace("\\result === 1", "\\result === 0")), "append", "result = 1")
      const data: number[] = []
      const [second] = [data]
      second.push(7)
      expect(data.length).toBe(1)
    },
    35_000
  )
  it.skipIf(!bayleaf)(
    "binds destructured locals separately from the contract result",
    async () => {
      const source = `
      //@ requires Number.isSafeInteger(amount) && amount >= 0 && amount <= 10
      //@ ensures result >= 0
      export function unpack(amount: number): number { const { result } = { result: amount }; return result }
    `
      expectProof(await verify("destructured-result", source), "bayleaf")
      violation(await verify("destructured-result-mutation", source.replace("result >= 0", "result > 0")), "unpack", /amount = 0|result = 0/)
    },
    30_000
  )
})
