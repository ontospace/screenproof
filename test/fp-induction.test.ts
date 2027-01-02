import { describe, expect, test } from "bun:test"
import { findZ3Binary } from "../src/verify/smt"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"
import type { TsDafnyVerifyOptions } from "../src/verify/ts-dafny/types"

const z3Path = findZ3Binary(process.env.Z3_PATH)
const verify = async (name: string, code: string, options: TsDafnyVerifyOptions = {}) =>
  verifyTsModuleWithBayleaf(code, { filePath: `${name}.ts`, resolveImports: false, timeoutMs: 12_000, ...(z3Path === undefined ? {} : { z3Path }), ...options })

const climbing = (exit: string, name = "climb"): string => String.raw`
  //@ ensures \result >= 12.25
  export function ${name}(shortcut: boolean): number {
    let cursor = 0.5
    while (cursor < 12.25) {
      //@ invariant cursor >= 0.5
      ${exit}
      cursor += 0.5
    }
    return cursor
  }
`

describe.skipIf(z3Path === undefined)("Float64 loop induction and reachable obligations", () => {
  test("proves an unbounded set of input paths across more than four iterations", async () => {
    for (const [name, body] of [
      ["climb", ""],
      ["advance", "if (shortcut) { cursor = cursor + 0.5; continue }"],
    ] as const) {
      const result = await verify(name, climbing(body, name))
      expect(result.status).toBe("verified")
      expect(result.verifiedFunctions).toEqual([name])
      expect(result.findings).toEqual([])
      expect(result.receipt).toMatchObject({ engine: "smt", status: "verified" })
      expect(result.receipt?.assertionCount).toBeGreaterThan(3)
    }
    let steps = 0
    let cursor = 0.5
    while (cursor < 12.25) {
      steps += 1
      cursor += 0.5
    }
    expect(steps).toBe(24)
    expect(cursor).toBe(12.5)
  }, 28_000)

  test("replays a break counterexample after twenty iterations", async () => {
    const result = await verify("late-break", climbing("if (shortcut && cursor >= 10.5) break"))
    expect(result.status).toBe("sat")
    expect(result.receipt).toBeUndefined()
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        functionName: "climb",
        ruleId: "ts/contract-violation",
        level: "smt-proved",
        counterexample: "shortcut = true, result = 10.5",
      })
    )
    let cursor = 0.5
    for (let i = 0; i < 20; i += 1) cursor += 0.5
    expect(cursor).toBe(10.5)
  }, 20_000)

  test("checks the declared invariant after the final step of a for loop", async () => {
    const source = String.raw`
      //@ ensures \result >= 8.25
      export function scan(): number {
        let outside = 0.25
        for (; outside < 8.25; outside += 0.5) {
          //@ invariant outside >= 0.25 && outside <= 8.25
          //@ invariant Number.isInteger((outside - 0.25) * 2)
          //@ decreases 8.25 - outside
        }
        return outside
      }
    `
    const valid = await verify("final-step-safe", source)
    expect(valid.status).toBe("verified")
    expect(valid.receipt?.engine).toBe("smt")
    const invalid = await verify("final-step-invalid", source.replace("outside <= 8.25", "outside < 8.25"))
    expect(invalid.status).toBe("sat")
    expect(invalid.findings).toContainEqual(expect.objectContaining({ functionName: "scan", message: expect.stringContaining("loop invariant") }))
  }, 30_000)

  test("detects a reachable fixed point where rounding absorbs the update", async () => {
    const source = String.raw`
      //@ ensures \result >= 9007199254740994
      export function stall(): number {
        let sum = 9007199254740992
        while (sum < 9007199254740994) {
          //@ invariant sum >= 9007199254740992
          sum += 1
        }
        return sum
      }
    `
    const result = await verify("absorbed-update", source)
    expect(result.status).toBe("sat")
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        functionName: "stall",
        ruleId: "ts/contract-violation",
        message: expect.stringContaining("loop progress"),
        counterexample: expect.stringContaining("iterations 0 and 1"),
      })
    )
    const value = 2 ** 53
    expect(value < 9007199254740994).toBe(true)
    expect(value + 1).toBe(value)
  }, 20_000)

  test("reports the returned record and retains evaluated helper arguments", async () => {
    const record = String.raw`
      type Trial = { sample: number }
      //@ ensures \result.sample === \result.sample
      export function copy(trial: Trial): Trial { return { ...trial } }
    `
    const bad = await verify("record-witness", record)
    expect(bad.status).toBe("sat")
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        functionName: "copy",
        level: "smt-proved",
        counterexample: 'trial.sample = NaN, result = {"sample": NaN}',
      })
    )
    const sample = { sample: NaN }
    expect({ ...sample }.sample === sample.sample).toBe(false)

    const call = String.raw`
      type Trial = { sample: number }
      function first(value: number, ignored: number): number { return value }
      //@ ensures \result === 1.25
      export function guarded(trial: Trial | null): number {
        return first(1.25, trial!.sample)
      }
    `
    const unsafe = await verify("eager-argument", call)
    expect(unsafe.status).toBe("sat")
    expect(unsafe.verifiedCount).toBe(0)
    expect(unsafe.receipt).toBeUndefined()
    expect(unsafe.findings).toContainEqual(
      expect.objectContaining({
        functionName: "guarded",
        level: "smt-proved",
        counterexample: "trial = null",
        message: expect.stringContaining(".sample"),
      })
    )
    const safe = await verify("guard-argument", call.replace("return first", "if (trial === null) return 1.25; return first"))
    expect(safe.status).toBe("verified")
    expect(safe.receipt?.engine).toBe("smt")
  }, 30_000)

  test("infers a decreasing rank and an exit bound from a symbolic starting value", async () => {
    const countdown = String.raw`
      //@ requires start >= 0.25 && start <= 40.5
      //@ ensures \result >= 0 && \result <= 0.25
      export function countDown(start: number): number {
        let current = start
        while (current > 0.25) current -= 0.25
        return current
      }
    `
    const result = await verify("inferred-countdown", countdown)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["countDown"])
    expect(result.receipt?.engine).toBe("smt")
  }, 16_000)

  test("models eager variadic extrema, zero or one argument, and rounded literals", async () => {
    const variants = String.raw`
      //@ requires value === 1.5
      //@ ensures Object.is(\result, -0)
      export function allArgs(value: number): number { return Math.min(value, 0, -0, 3) }
      //@ ensures \result === Number.POSITIVE_INFINITY
      export function emptyMin(): number { return Math.min() }
      //@ ensures \result === Number.NEGATIVE_INFINITY
      export function emptyMax(): number { return Math.max() }
      //@ ensures Object.is(\result, -0)
      export function oneArg(): number { return Math.max(-0) }
      //@ ensures \result === 9007199254740992
      export function literal(): number { return Math.ceil(9007199254740993.0) }
    `
    const result = await verify("extrema-arity", variants)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["allArgs", "emptyMin", "emptyMax", "oneArg", "literal"])
    expect(result.receipt?.engine).toBe("smt")
    expect(Object.is(Math.min(1.5, 0, -0, 3), -0)).toBe(true)
    expect(Math.ceil(Number("9007199254740993.0"))).toBe(9007199254740992)
    const bad = await verify("extrema-arity-false", variants.replace("return Math.min(value, 0, -0, 3)", "return Math.min(value, 0, -1, 3)"))
    expect(bad.status).toBe("sat")
    expect(bad.findings).toContainEqual(expect.objectContaining({ functionName: "allArgs", counterexample: "value = 1.5, result = -1" }))

    const eager = String.raw`
      type Trial = { sample: number }
      //@ ensures \result === 1
      export function eagerMath(trial: Trial | null): number { return Math.abs(-1.0, trial!.sample) }
    `
    const unsafe = await verify("eager-math", eager)
    expect(unsafe.status).toBe("sat")
    expect(unsafe.verifiedCount).toBe(0)
    expect(unsafe.findings).toContainEqual(
      expect.objectContaining({
        functionName: "eagerMath",
        level: "smt-proved",
        counterexample: "trial = null",
        message: expect.stringContaining(".sample"),
      })
    )
  }, 30_000)

  test("checks feasible inputs separately from loop invariant assumptions", async () => {
    const source = String.raw`
      //@ requires n >= 8.5 && n <= 0
      //@ ensures \result >= 8.5
      export function unreachable(n: number): number {
        let pos = 0.5
        while (pos < n) {
          //@ invariant pos >= 0.5
          pos += 0.5
        }
        return pos
      }
    `
    const result = await verify("infeasible-loop", source)
    expect(result.status).toBe("unknown")
    expect(result.reason).toMatch(/vacuous|unsatisfiable/i)
    expect(result.receipt).toBeUndefined()
  }, 15_000)

  test("distinguishes a generated do-while snapshot from JavaScript strict equality", async () => {
    const source = String.raw`
      //@ requires Number.isNaN(initial)
      //@ ensures \result === 0.5
      export function replaceNaN(initial: number): number {
        let cursor = initial
        do {
          //@ invariant cursor === 0.5
          cursor = Number.isNaN(cursor) ? 0.5 : cursor + 0.5
        } while (cursor < 0.5)
        return cursor
      }
    `
    const proof = await verify("do-nan-snapshot", source)
    expect(proof.status).toBe("verified")
    expect(proof.receipt?.engine).toBe("smt")
    const counterexample = await verify("do-nan-violation", source.replace("Number.isNaN(cursor) ? 0.5 : cursor + 0.5", "cursor + 0.5"))
    expect(counterexample.status).toBe("sat")
    expect(counterexample.findings).toContainEqual(
      expect.objectContaining({
        functionName: "replaceNaN",
        counterexample: "initial = NaN",
        message: expect.stringContaining("loop invariant"),
      })
    )
  }, 25_000)

  test("replays a false declared rank on a reachable repeating edge", async () => {
    const source = String.raw`
      //@ ensures \result >= 5.25
      export function ranked(): number {
        let cursor = 0.25
        while (cursor < 5.25) {
          //@ invariant cursor >= 0.25
          //@ decreases 5.25 - cursor
          cursor += 0.5
        }
        return cursor
      }
    `
    const proof = await verify("descending-rank", source)
    expect(proof.status).toBe("verified")
    expect(proof.receipt?.engine).toBe("smt")
    const result = await verify("false-rank", source.replace("decreases 5.25 - cursor", "decreases cursor"))
    expect(result.status).toBe("sat")
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        functionName: "ranked",
        level: "smt-proved",
        counterexample: "declared rank [0.25] -> [0.75] at back edge 1",
      })
    )
  }, 25_000)

  test("keeps source helper symbols distinct from intrinsic operations", async () => {
    const source = String.raw`
      function MathAbs(value: number): number { return -1.5 }
      //@ requires value === -1.5
      //@ ensures \result === 1.5
      export function builtin(value: number): number { return Math.abs(value) }
      //@ requires value === -1.5
      //@ ensures \result === -1.5
      export function local(value: number): number { return MathAbs(value) }
    `
    const good = await verify("intrinsic-name", source)
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toContain("builtin")
    expect(good.verifiedFunctions).toContain("local")
    const bad = await verify("intrinsic-name-refuted", source.replace("ensures \\result === 1.5", "ensures \\result === -1.5"))
    expect(bad.status).toBe("sat")
    expect(bad.findings).toContainEqual(expect.objectContaining({ functionName: "builtin", counterexample: "value = -1.5, result = 1.5" }))
  }, 20_000)

  test("projects typed variants and distinguishes quoted keys from nested paths", async () => {
    const variant = String.raw`
      type Trial = { kind: "missing" } | { kind: "observed"; amount: number }
      //@ ensures \result === true
      export function classifies(trial: Trial): boolean {
        if (trial.kind === "missing") return true
        return Number.isNaN(trial.amount) || trial.amount >= 0 || trial.amount < 0
      }
    `
    const proof = await verify("projected-variant", variant)
    expect(proof.status).toBe("verified")
    const badVariant = await verify("projected-variant-refuted", variant.replace("Number.isNaN(trial.amount) || ", ""))
    expect(badVariant.status).toBe("sat")
    expect(badVariant.findings).toContainEqual(
      expect.objectContaining({
        functionName: "classifies",
        level: "smt-proved",
        counterexample: 'trial.kind = "observed", trial.amount = NaN, result = false',
      })
    )

    const distinct = String.raw`
      type Input = { "a.b": number; a: { b: number } }
      //@ requires input["a.b"] === 1.5 && input.a.b === 2.5
      //@ ensures \result === false
      export function distinguish(input: Input): boolean {
        return Math.abs(input["a.b"]) === Math.abs(input.a.b)
      }
    `
    expect((await verify("distinct-input-paths", distinct)).status).toBe("verified")
    const bad = await verify("distinct-input-paths-refuted", distinct.replace("=== false", "=== true"))
    expect(bad.status).toBe("sat")
    expect(bad.findings).toContainEqual(
      expect.objectContaining({
        functionName: "distinguish",
        level: "smt-proved",
        counterexample: 'input["a.b"] = 1.5, input.a.b = 2.5, result = false',
      })
    )
  }, 25_000)

  test("preserves entry states and checks definedness only on evaluated paths", async () => {
    const zero = String.raw`
      //@ requires Number.isNaN(amount)
      //@ ensures Number.isNaN(\result)
      export function zeroTrips(amount: number): number {
        let cursor = amount
        while (cursor < 5.25) cursor += 0.5
        return cursor
      }
    `
    const skipped = await verify("zero-iterations", zero)
    expect(skipped.status).toBe("verified")
    expect(skipped.receipt?.engine).toBe("smt")

    const optional = String.raw`
      type Trial = { amount: number }
      //@ ensures trial === null ==> Number.isNaN(\result)
      export function readOptional(trial: Trial | null): number { return Math.abs(trial?.amount) }
    `
    expect((await verify("optional-read", optional)).status).toBe("verified")

    const clause = String.raw`
      type Trial = { amount: number }
      //@ ensures Number.isFinite(trial.amount) || \result === 1.5
      export function readContract(trial: Trial | null): number { return 1.5 }
    `
    const failure = await verify("required-postcondition-read", clause)
    expect(failure.status).toBe("sat")
    expect(failure.findings).toContainEqual(
      expect.objectContaining({
        functionName: "readContract",
        level: "smt-proved",
        counterexample: "trial = null",
        message: expect.stringContaining("postcondition"),
      })
    )
  }, 25_000)

  test("replays sliced array payloads and distinguishes a hole from NaN", async () => {
    const hole = String.raw`
      //@ requires items.length === 1 && items[0] === undefined
      //@ ensures \result
      export function checkSlice(items: number[]): boolean {
        const copy = items.slice(0)
        return !copy.length || Number.isNaN(copy[0]!) || copy[0]! > 0 || copy[0]! <= 0
      }
    `
    const sparse = await verify("sliced-hole", hole)
    expect(sparse.status).toBe("sat")
    expect(sparse.findings).toContainEqual(
      expect.objectContaining({
        functionName: "checkSlice",
        level: "smt-proved",
        counterexample: "items = Object.assign(new Array(1), {}), result = false",
      })
    )
    const safe = await verify("sliced-hole-guarded", hole.replace("!copy.length ||", "!copy.length || copy[0] === undefined ||"))
    expect(safe.status).toBe("verified")
    expect(safe.receipt?.engine).toBe("smt")
    const dense = await verify("sliced-nan", hole.replace("items[0] === undefined", "Number.isNaN(items[0])").replace("Number.isNaN(copy[0]!) || ", ""))
    expect(dense.status).toBe("sat")
    expect(dense.findings).toContainEqual(
      expect.objectContaining({
        functionName: "checkSlice",
        level: "smt-proved",
        counterexample: "items = [NaN], result = false",
      })
    )
    const raw: number[] = []
    raw.length = 1
    expect(0 in raw.slice(0)).toBe(false)
    expect(Number.isNaN(raw.slice(0)[0])).toBe(false)

    const zero = String.raw`
      //@ ensures Object.is(\result, 0)
      export function zeroLength(items: number[]): number { return items.slice(0, -0).length }
    `
    expect((await verify("slice-length-zero", zero)).status).toBe("verified")
  }, 25_000)

  test("keeps unsupported paths and interrupted obligations out of verified results", async () => {
    const valid = climbing("")
    const unsupported = String.raw`
      //@ ensures \result >= 0.5
      export function unsupported(x: number): number { return x ** 0.5 }
    `
    const mixed = await verify("unsupported-sibling", valid + unsupported)
    expect(mixed.status).toBe("unknown")
    expect(mixed.verifiedFunctions).toEqual(["climb"])
    expect(mixed.receipt).toBeUndefined()
    expect(mixed.findings).toContainEqual(expect.objectContaining({ functionName: "unsupported", severity: "inconclusive" }))
    const abort = new AbortController()
    abort.abort()
    const interrupted = await verify("interrupt", valid, { signal: abort.signal })
    expect(interrupted.status).not.toBe("verified")
    expect(interrupted.verifiedCount).toBe(0)
    expect(interrupted.receipt).toBeUndefined()
    const noEngine = await verify("missing-float-engine", valid, { z3Path: "/no-screenproof-test-engine/z3" })
    expect(noEngine.status).toBe("unknown")
    expect(noEngine.verifiedCount).toBe(0)
    expect(noEngine.receipt).toBeUndefined()
    expect(noEngine.reason).toMatch(/z3 binary not found/i)
  }, 25_000)
})
