import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import type { AutoProofRuleId } from "../src/verify/auto-proof/types"
import { createVcCache } from "../src/verify/cache"

const analyze = async (code: AutoProofRuleId, cases: Record<string, string>) =>
  runAutoProofs(
    Object.entries(cases).map(([name, source]) => ({ path: `src/${name}.ts`, code: source })),
    {
      cache: createVcCache({ maxMemoryEntries: 32 }),
      enabledRuleIds: new Set([code]),
      smtTimeoutMs: 4000,
    }
  )

const findingAt = (result: Awaited<ReturnType<typeof analyze>>, name: string, line: number) => result.findings.find((f) => f.location === `src/${name}.ts:${line}`)

const provedAt = (result: Awaited<ReturnType<typeof analyze>>, name: string, line: number, code: AutoProofRuleId) =>
  result.proved.find((p) => p.subject === `src/${name}.ts:${line}` && p.property.startsWith(`${code}:`))

const fpWitness = (f: ReturnType<typeof findingAt>, rule: AutoProofRuleId): string => {
  expect(f?.code).toBe(rule)
  expect(f?.severity).toBe("error")
  expect(f?.level).toBe("smt-proved")
  expect(f?.meta?.logic).toBe("QF_FP")
  expect(f?.meta?.queryDigest).toMatch(/^sp1-[a-f\d]{64}$/)
  expect(f?.meta?.replay).toContain("JavaScript")
  expect(f?.counterexample).toBeDefined()
  return f!.counterexample!
}

const numberFrom = (witness: string, name: string): number => {
  const entry = witness.split(", ").find((piece) => piece.startsWith(`${name} = `))
  expect(entry).toBeDefined()
  return Number(entry!.slice(name.length + 3))
}

describe("zero-annotation Float64 lowering", () => {
  test("proves a non-zero product and replays rounded cancellation and underflow through versioned aliases", async () => {
    const code = "ts/div-by-zero"
    const result = await analyze(code, {
      cancel: `export function check(x: number) {
  const rounded = x + 1;
  if (x < 1) return 0;
  return 5 / (rounded - x);
}`,
      underflow: `export const evaluate = (v: number) => {
  if (!(v > 0 && v < 1)) return 0;
  const squared = v * v;
  return 1 / squared;
}`,
      safeProduct: `export const evaluate = (sample: number) => {
  if (!(sample > 1 && sample < 4)) return 0;
  const product = sample * sample;
  return 1 / product;
}`,
      guarded: `export const score = (v: number) => {
  if (v === 0) return 0;
  return 5 / v;
}`,
    })
    const x = numberFrom(fpWitness(findingAt(result, "cancel", 4), code), "x")
    expect(x >= 1 && x + 1 - x === 0).toBe(true)
    const v = numberFrom(fpWitness(findingAt(result, "underflow", 4), code), "v")
    expect(0 < v && v < 1 && v * v === 0).toBe(true)
    expect(provedAt(result, "safeProduct", 4, code)?.level).toBe("smt-proved")
    expect(provedAt(result, "guarded", 3, code)?.level).toBe("smt-proved")
    expect(result.findings).toHaveLength(2)
  }, 45_000)

  test("preserves null tags through casts, while aliases and a closure guard the actual divisor", async () => {
    const code = "ts/div-by-zero"
    const result = await analyze(code, {
      cast: `export function discount(n: number | null) {
  if (n !== 0) return 1 / (n as number);
  return 0;
}`,
      closure: `export function discount(a: number) {
  const divide = () => 1 / a;
  if (a === 0) return 0;
  a = 0;
  return divide();
}`,
      safe: `export function discount(n: number | null) {
  const alias = n;
  const divide = () => 1 / (alias as number);
  if (typeof alias !== "number" || alias === 0) return 0;
  return divide();
}`,
    })
    const model = fpWitness(findingAt(result, "cast", 2), code)
    expect(model).toContain("n = null")
    const actual = (n: number | null) => (n !== 0 ? 1 / (n as number) : 0)
    expect(actual(null)).toBe(Infinity)
    const start = numberFrom(fpWitness(findingAt(result, "closure", 2), code), "a")
    expect(start === 0 ? 0 : 1 / 0).toBe(Infinity)
    expect(provedAt(result, "safe", 3, code)?.level).toBe("smt-proved")
    expect(result.findings).toHaveLength(2)
  }, 45_000)

  test("checks integrality as well as endpoints and replays a destructured write through the same array", async () => {
    const code = "ts/bounds-out-of-range"
    const result = await analyze(code, {
      fractional: `export function at(xs: string[], i: number) {
  if (i >= 0 && i < xs.length) return xs[i];
  return "";
}`,
      integral: `export function at(values: string[], index: number) {
  if (Number.isInteger(index) && index >= 0 && index < values.length) return values[index];
  return "";
}`,
      alias: `export function head(xs: string[]) {
  if (!xs.length) return "";
  const [shared] = [xs];
  shared.length = 0;
  return xs[0];
}`,
    })
    const bad = fpWitness(findingAt(result, "fractional", 2), code)
    const i = numberFrom(bad, "i")
    const len = numberFrom(bad, "xs.length")
    expect(i >= 0 && i < len && !Number.isInteger(i)).toBe(true)
    expect(Array.from({ length: len }, (_, p) => String(p))[i]).toBeUndefined()
    const lenBefore = numberFrom(fpWitness(findingAt(result, "alias", 5), code), "xs.length")
    const array = Array.from({ length: lenBefore }, () => "x")
    const [shared] = [array]
    shared.length = 0
    expect(array[0]).toBeUndefined()
    expect(provedAt(result, "integral", 2, code)?.level).toBe("smt-proved")
  }, 45_000)

  test("models intrinsic typed-array lengths, signed wrapping, and bounds after a structural alias write", async () => {
    const code = "ts/bounds-out-of-range"
    const result = await analyze(code, {
      typedStride: `export function add(vertices: Float32Array) {
  let total = 0;
  for (let i = 0; i < vertices.length; i += 3) total += vertices[i + 2]!;
  return total;
}`,
      renamedStride: `type Vertices = Float32Array;
export function add(samples: Vertices) {
  let total = 0;
  for (let offset = 0; offset + 2 < samples.length; offset += 3) total += samples[offset + 2]!;
  return total;
}`,
      wrap: `export function pick(a: number[], x: number) {
  const i = (x / 2) | 0;
  if (x >= 4294967296 && i < a.length) return a[i];
  return 0;
}`,
      wrapGuarded: `export function pick(a: number[], x: number) {
  const slot = (x / 2) | 0;
  if (x >= 4294967296 && slot >= 0 && slot < a.length) return a[slot];
  return 0;
}`,
      structuralAlias: `export function first(xs: string[], owner: { length: number }) {
  if (!xs.length) return "";
  owner.length = 0;
  return xs[0];
}`,
    })
    const n = numberFrom(fpWitness(findingAt(result, "typedStride", 3), code), "vertices.length")
    expect(new Float32Array(n)[2]).toBeUndefined()
    expect(provedAt(result, "renamedStride", 4, code)?.level).toBe("smt-proved")
    const x = numberFrom(fpWitness(findingAt(result, "wrap", 3), code), "x")
    expect((x / 2) | 0).toBeLessThan(0)
    expect(provedAt(result, "wrapGuarded", 3, code)?.level).toBe("smt-proved")
    expect(fpWitness(findingAt(result, "structuralAlias", 4), code)).toContain("owner === xs")
  }, 45_000)

  test("does not turn a specialized caller exit into globally unreachable source", async () => {
    const result = await analyze("ts/unreachable-or-assertion-fail", {
      specialize: `function first(xs: number[]) {
  if (xs.length === 0) return 0;
  return xs[0];
}
export const empty = () => first([]);
export const present = () => first([1]);`,
    })
    expect(result.findings).toEqual([])
  }, 45_000)

  test("distinguishes map presence from non-null values and checks narrowed read snapshots", async () => {
    const code = "ts/unsafe-non-null-assertion"
    const result = await analyze(code, {
      present: `export function look(m: Map<string, number | undefined>) {
  if (m.has("k")) return m.get("k")!;
}`,
      narrowed: `export function look(entries: Map<string, number | undefined>) {
  const entry = entries.get("k");
  if (entry === undefined) return 0;
  return entry!;
}`,
    })
    const bad = fpWitness(findingAt(result, "present", 2), code)
    expect(bad).toContain('m.has("k") = true')
    expect(bad).toContain("value is undefined = true")
    const present = new Map<string, number | undefined>([["k", undefined]])
    expect(present.has("k") && present.get("k") === undefined).toBe(true)
    expect(provedAt(result, "narrowed", 4, code)?.level).toBe("smt-proved")
  }, 45_000)

  test("checks complete Array length semantics and the validity of an integer refinement", async () => {
    const code = "ts/integer-overflow-nan"
    const result = await analyze(code, {
      fraction: `export function make(n: number) {
  if (n > 0 && n < 1) return new Array(n);
  return [];
}`,
      bounded: `export function make(size: number) {
  if (Number.isSafeInteger(size) && size >= 0 && size < 100) return new Array(size);
  return [];
}`,
    })
    const bad = numberFrom(fpWitness(findingAt(result, "fraction", 2), code), "n")
    expect(() => new Array(bad)).toThrow(RangeError)
    expect(provedAt(result, "bounded", 2, code)?.level).toBe("smt-proved")
  }, 45_000)

  test("checks Float64 reachability and assertion feasibility without rounding guard boundaries", async () => {
    const code = "ts/unreachable-or-assertion-fail"
    const result = await analyze(code, {
      open: `export function run(x: number) {
  if (x > 0 && x < 1) return 42;
  return 0;
}`,
      contradiction: `export function run(x: number) {
  if (x < 0 && x >= 0) return 42;
  return 0;
}`,
      assertion: `declare function invariant(k: boolean): void;
export function run(x: number) {
  if (x >= 0) invariant(x > 0);
}`,
      guard: `declare function invariant(check: boolean): void;
export function run(distance: number) {
  if (distance > 0) invariant(distance >= 0);
}`,
    })
    expect(result.findings.filter((f) => f.location.startsWith("src/open.ts:"))).toEqual([])
    expect(findingAt(result, "contradiction", 2)?.level).toBe("smt-proved")
    expect(numberFrom(fpWitness(findingAt(result, "assertion", 3), code), "x")).toBe(0)
    expect(provedAt(result, "guard", 3, code)?.level).toBe("smt-proved")
  }, 45_000)

  test("proves collected and early-exit loops and replays stalled collections and recursive progress", async () => {
    const code = "ts/non-termination"
    const result = await analyze(code, {
      breakNow: `export function f(quota: number) {
  while (quota > 0) {
    if (quota > 0) break;
  }
}`,
      active: `export function consume(input: number[]) {
  while (input.length) input.pop();
}`,
      skipped: `export function consume(xs: number[], consume: boolean) {
  while (xs.length) if (consume) xs.pop();
}`,
      unsafeRec: `export function advance(n: number): number {
  if (n <= 0) return 0;
  return advance(n - 1);
}`,
      safeRec: `export function stepDown(remaining: number): number {
  if (!Number.isSafeInteger(remaining) || remaining <= 0) return 0;
  const next = remaining - 1;
  return stepDown(next);
}`,
      slice: `export function count(xs: string[]): number {
  if (!xs.length) return 0;
  return count(xs.slice(0));
}`,
    })
    const stalled = fpWitness(findingAt(result, "skipped", 2), code)
    expect(stalled).toContain("consume = false")
    expect(numberFrom(stalled, "xs.length")).toBeGreaterThan(0)
    const n = numberFrom(fpWitness(findingAt(result, "unsafeRec", 1), code), "n")
    expect(n > 0 && n - 1 === n).toBe(true)
    const len = numberFrom(fpWitness(findingAt(result, "slice", 1), code), "xs.length")
    expect(Array.from({ length: len }, () => "q").slice(0).length).toBe(len)
    expect(provedAt(result, "breakNow", 2, code)?.level).toBe("smt-proved")
    expect(provedAt(result, "active", 2, code)?.level).toBe("smt-proved")
    expect(provedAt(result, "safeRec", 1, code)?.level).toBe("smt-proved")
  }, 45_000)

  test("keeps unsupported or cancelled obligations out of the proved receipt even when a sibling proves", async () => {
    const code = "ts/div-by-zero"
    const result = await analyze(code, {
      mixed: `declare function external(): number;
export function unsafe() { return 1 / external(); }
export function safe(v: number) { if (v !== 0) return 1 / v; }`,
    })
    expect(findingAt(result, "mixed", 2)?.severity).toBe("inconclusive")
    expect(result.trustBoundary.some((item) => item.surface.includes("src/mixed.ts:2"))).toBe(true)
    expect(provedAt(result, "mixed", 2, code)).toBeUndefined()
    expect(provedAt(result, "mixed", 3, code)?.level).toBe("smt-proved")
    const c = new AbortController()
    c.abort()
    const cancelled = await runAutoProofs([{ path: "src/cancelled.ts", code: "export const f = (v: number) => v !== 0 ? 1 / v : 0" }], { signal: c.signal })
    expect(cancelled.proved).toEqual([])
    expect(cancelled.trustBoundary[0]?.surface).toBe("auto-proof:cancelled")
  }, 45_000)
})
