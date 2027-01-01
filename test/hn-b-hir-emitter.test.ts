// Regression tests for HN Review Round 1 B: safe-int/IEEE-754 soundness (B1), ref identity (B2), and expected record typing (B3).
import { describe, expect, test } from "bun:test"
import { emitDafnyFromHir } from "../src/verify/emitter"
import { lowerTypeScriptToHir } from "../src/verify/hir"
import { proveUiMachineSource } from "../src/verify/core"

const mkMachine = (stateFields: string, initBody: string, updateBody: string, invBody: string, msgDecl = 'type Msg = { kind: "tick" } | { kind: "other" }'): string => `
type State = { ${stateFields} }
${msgDecl}
export const init = (): State => (${initBody})
export const update = (s: State, m: Msg): { state: State } => { ${updateBody} }
export const invariant = (s: State): boolean => ${invBody}
`

describe("HN Round 1 B1: safe-integer / IEEE-754 soundness", () => {
  test("precision.ts overflow past MAX_SAFE_INTEGER is refuted with replayable JS witness", async () => {
    const src = mkMachine("a: number; b: number", "{ a: 9007199254740990, b: 9007199254740991 }", "return { state: { a: s.a + 2, b: s.b + 2 } }", "s.b > s.a")
    const res = await proveUiMachineSource(src, { fileName: "precision.ts", timeoutMs: 10_000 })
    expect(res.ok).toBe(false)
    expect(res.status).toBe("refuted")
    expect(res.level).toBe("unverified")
    expect(res.reason).toContain('Invariant violated after message "tick".')
    expect(res.counterexample).toContain("9007199254740992")
    expect(res.dfy).toContain("SpIsSafeInt")
  })

  test("nan.ts unguarded number message input fails closed as unsupported", async () => {
    const src = mkMachine("n: number", "{ n: 0 }", "return { state: { n: m.n } }", "s.n >= 0 || s.n < 0", "type Msg = { n: number }")
    const res = await proveUiMachineSource(src, { fileName: "nan.ts", timeoutMs: 10_000 })
    expect(res.ok).toBe(false)
    expect(res.status).toBe("unsupported")
    expect(res.reason).toContain("Number.isSafeInteger")
  })

  test("fraction.ts unguarded number message input fails closed as unsupported", async () => {
    const src = mkMachine("n: number", "{ n: 0 }", "return { state: { n: m.n > 0 ? m.n : 0 } }", "s.n === 0 || s.n >= 1", "type Msg = { n: number }")
    const res = await proveUiMachineSource(src, { fileName: "fraction.ts", timeoutMs: 10_000 })
    expect(res.ok).toBe(false)
    expect(res.status).toBe("unsupported")
    expect(res.reason).toContain("Number.isSafeInteger")
  })

  test("vacuous.ts unbounded increment reports safe-integer representation gap, not refuted", async () => {
    const src = mkMachine("n: number", "{ n: 0 }", "return { state: { n: s.n + 1 } }", "s.n >= 0 || s.n < 0")
    const res = await proveUiMachineSource(src, { fileName: "vacuous.ts", timeoutMs: 10_000 })
    expect(res.ok).toBe(false)
    expect(res.status).toBe("unsupported")
    expect(res.level).toBe("unverified")
    expect(res.reason).toBe("Safe-integer representation bound exceeded; invariant not refuted.")
    expect(res.reason).not.toContain("Invariant violation detected")
  })

  test("non-safe integer literal and fractional literal fail closed", async () => {
    const bigLit = mkMachine("n: number", "{ n: 9007199254740992 }", "return { state: s }", "s.n > 0")
    const bigRes = await proveUiMachineSource(bigLit, { fileName: "big-lit.ts", timeoutMs: 10_000 })
    expect(bigRes.ok).toBe(false)
    expect(bigRes.status).toBe("unsupported")

    const fracLit = mkMachine("n: number", "{ n: 0.5 }", "return { state: s }", "s.n >= 0")
    const fracRes = await proveUiMachineSource(fracLit, { fileName: "frac-lit.ts", timeoutMs: 10_000 })
    expect(fracRes.ok).toBe(false)
    expect(fracRes.status).toBe("unsupported")
  })

  test("safe controls (safe.ts, coercion.ts, bounded Number.isSafeInteger) stay proved", async () => {
    const safeSrc = mkMachine("n: number", "{ n: 0 }", "return { state: { n: s.n === 1 ? 0 : 1 } }", "s.n === 0 || s.n === 1")
    const safeRes = await proveUiMachineSource(safeSrc, { fileName: "safe.ts", timeoutMs: 10_000 })
    expect(safeRes.ok).toBe(true)
    expect(safeRes.status).toBe("proved")

    const coercionSrc = mkMachine("a: number; b: number", "{ a: 0, b: 1 }", "return { state: { a: s.a, b: s.b } }", "s.a !== s.b")
    const coercionRes = await proveUiMachineSource(coercionSrc, { fileName: "coercion.ts", timeoutMs: 10_000 })
    expect(coercionRes.ok).toBe(true)
    expect(coercionRes.status).toBe("proved")

    const guardedSrc = mkMachine(
      "n: number",
      "{ n: 0 }",
      "if (Number.isSafeInteger(m.n) && m.n >= 1) { return { state: { n: m.n } } } return { state: { n: 0 } }",
      "s.n === 0 || s.n >= 1",
      "type Msg = { n: number }"
    )
    const guardedRes = await proveUiMachineSource(guardedSrc, { fileName: "guarded-fraction.ts", timeoutMs: 10_000 })
    expect(guardedRes.ok).toBe(true)
    expect(guardedRes.status).toBe("proved")
  })

  test("single-variant string-tag Msg (bad.ts) is refuted, not unsupported", async () => {
    const src = `
type State = { readonly count: number }
type Msg = { readonly kind: "inc" }
export const init = (): State => ({ count: 0 })
export const update = (state: State, msg: Msg): { readonly state: State } => ({ state: { count: state.count + 1 } })
export const invariant = (s: State): boolean => s.count < 1
`
    const res = await proveUiMachineSource(src, { fileName: "bad.ts", timeoutMs: 10_000 })
    expect(res.ok).toBe(false)
    expect(res.status).toBe("refuted")
  })
})

describe("HN Round 1 B2: reference identity for arrays and objects", () => {
  test("distinct arrays [0] === [0] refuted; [0] !== [0] proved", async () => {
    const eqSrc = mkMachine("a: number[]; b: number[]", "{ a: [0], b: [0] }", "return { state: { a: s.a, b: s.b } }", "s.a === s.b")
    const eqRes = await proveUiMachineSource(eqSrc, { fileName: "ref-arr-eq.ts", timeoutMs: 10_000 })
    expect(eqRes.ok).toBe(false)
    expect(eqRes.status).toBe("refuted")
    expect(eqRes.dfy).toContain(".id == ")

    const neqSrc = mkMachine("a: number[]; b: number[]", "{ a: [0], b: [0] }", "return { state: { a: s.a, b: s.b } }", "s.a !== s.b")
    const neqRes = await proveUiMachineSource(neqSrc, { fileName: "ref-arr-neq.ts", timeoutMs: 10_000 })
    expect(neqRes.ok).toBe(true)
    expect(neqRes.status).toBe("proved")
    expect(neqRes.dfy).toContain(".id != ")
  })

  test("aliased arrays share identity (=== proved, !== refuted); fresh alloc breaks alias", async () => {
    const aliasInit = `
type State = { a: number[]; b: number[] }
type Msg = { kind: "tick" } | { kind: "other" }
export const init = (): State => { const x = [0]; return { a: x, b: x } }
export const update = (s: State, m: Msg): { state: State } => { return { state: { a: s.a, b: s.b } } }
export const invariant = (s: State): boolean => s.a === s.b
`
    const aliasRes = await proveUiMachineSource(aliasInit, { fileName: "ref-arr-alias.ts", timeoutMs: 10_000 })
    expect(aliasRes.ok).toBe(true)
    expect(aliasRes.status).toBe("proved")

    const aliasNeq = aliasInit.replace("s.a === s.b", "s.a !== s.b")
    const aliasNeqRes = await proveUiMachineSource(aliasNeq, { fileName: "ref-arr-alias-neq.ts", timeoutMs: 10_000 })
    expect(aliasNeqRes.ok).toBe(false)
    expect(aliasNeqRes.status).toBe("refuted")

    const breakAlias = aliasInit.replace("{ a: s.a, b: s.b }", "{ a: [0], b: s.b }")
    const breakRes = await proveUiMachineSource(breakAlias, { fileName: "ref-arr-break.ts", timeoutMs: 10_000 })
    expect(breakRes.ok).toBe(false)
    expect(breakRes.status).toBe("refuted")
    expect(breakRes.dfy).toContain("sp_fresh")

    const freshNeq = mkMachine("a: number[]; b: number[]", "{ a: [0], b: [0] }", "return { state: { a: [0], b: s.b } }", "s.a !== s.b")
    const freshNeqRes = await proveUiMachineSource(freshNeq, { fileName: "ref-arr-fresh-neq.ts", timeoutMs: 10_000 })
    expect(freshNeqRes.ok).toBe(true)
    expect(freshNeqRes.status).toBe("proved")
    expect(freshNeqRes.dfy).toContain("sp_fresh")
  })

  test("distinct objects refute === and prove !==; aliased objects prove ===", async () => {
    const objEq = `
type Item = { x: number }
type State = { a: Item; b: Item }
type Msg = { kind: "tick" } | { kind: "other" }
export const init = (): State => ({ a: { x: 0 }, b: { x: 0 } })
export const update = (s: State, m: Msg): { state: State } => { return { state: { a: s.a, b: s.b } } }
export const invariant = (s: State): boolean => s.a === s.b
`
    const eqRes = await proveUiMachineSource(objEq, { fileName: "ref-obj-eq.ts", timeoutMs: 10_000 })
    expect(eqRes.ok).toBe(false)
    expect(eqRes.status).toBe("refuted")

    const neqRes = await proveUiMachineSource(objEq.replace("s.a === s.b", "s.a !== s.b"), { fileName: "ref-obj-neq.ts", timeoutMs: 10_000 })
    expect(neqRes.ok).toBe(true)
    expect(neqRes.status).toBe("proved")

    const objAlias = `
type Item = { x: number }
type State = { a: Item; b: Item }
type Msg = { kind: "tick" } | { kind: "other" }
export const init = (): State => { const o: Item = { x: 0 }; return { a: o, b: o } }
export const update = (s: State, m: Msg): { state: State } => { return { state: { a: s.a, b: s.b } } }
export const invariant = (s: State): boolean => s.a === s.b
`
    const aliasRes = await proveUiMachineSource(objAlias, { fileName: "ref-obj-alias.ts", timeoutMs: 10_000 })
    expect(aliasRes.ok).toBe(true)
    expect(aliasRes.status).toBe("proved")
  })
})

describe("HN Round 1 B3: expected record type propagation with identical field sets", () => {
  test("State and Msg with identical { n: number } emit TransitionResult(State(...)), never Msg(...)", async () => {
    const src = mkMachine(
      "n: number",
      "{ n: 0 }",
      "if (Number.isSafeInteger(m.n) && m.n >= 1) { return { state: { n: m.n } } } return { state: { n: 0 } }",
      "s.n === 0 || s.n >= 1",
      "type Msg = { n: number }"
    )
    const hir = await lowerTypeScriptToHir(src, "same-fields.ts")
    const emitted = emitDafnyFromHir(hir)
    expect(emitted.ok).toBe(true)
    expect(emitted.dfy).toContain("TransitionResult(State(")
    expect(emitted.dfy).not.toContain("TransitionResult(Msg(")
  })

  test("untyped record matching colliding State/Msg fails closed instead of guessing", async () => {
    const src = `
type State = { n: number }
type Msg = { n: number }
export const make = () => ({ n: 1 })
`
    const hir = await lowerTypeScriptToHir(src, "ambig.ts")
    const emitted = emitDafnyFromHir(hir, { emitPreservationLemmas: false, emitLawLemmas: false })
    expect(emitted.ok).toBe(false)
    expect(emitted.unsupported.some((u) => u.includes("ambiguous"))).toBe(true)
  })
})
