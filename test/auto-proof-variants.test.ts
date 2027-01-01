import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const run = (code: string, path = "variants.ts") => runAutoProofs([{ path, code }])

describe("auto-proof variants: t1-t8 exact probe cases", () => {
  test("catches t1-t6 and proves t7-t8 with zero false positives", async () => {
    const code = [
      "export function t1(total: number, days: number): number { const d = days; const e = d; if (days >= 0) return total / e; return 0 }",
      "export function t2(total: number, days: number): number { const o = { d: days }; if (days >= 0) return total / o.d; return 0 }",
      "export function t3(total: number, days: number): number { const d = days - 1; if (days >= 1) return total / d; return 0 }",
      "export function t4(xs: readonly string[]): number { let n = 0; for (let i = 0; i <= xs.length; i++) { n += xs[i]!.length } return n }",
      "export function t5(xs: readonly string[]): string { const i = xs.length - 1; return xs[i + 1]! }",
      "export function t6(n: number): number { let s = 0; for (let i = 0; i < n; s++) { s += i } return s }",
      "export function t7(total: number, days: number): number { const d = days; if (d === 0) return 0; return total / days }",
      'export function t8(xs: readonly string[]): string { if (xs.length === 0) return ""; const i = xs.length - 1; return xs[i]! }',
    ].join("\n")

    const res = await run(code, "t_cases.ts")
    const byLine = new Map(res.findings.map((f) => [f.location, f.code]))

    expect(byLine.get("t_cases.ts:1")).toBe("ts/div-by-zero")
    expect(byLine.get("t_cases.ts:2")).toBe("ts/div-by-zero")
    expect(byLine.get("t_cases.ts:3")).toBe("ts/div-by-zero")
    expect(byLine.get("t_cases.ts:4")).toBe("ts/bounds-out-of-range")
    expect(byLine.get("t_cases.ts:5")).toBe("ts/bounds-out-of-range")
    expect(byLine.get("t_cases.ts:6")).toBe("ts/non-termination")
    expect(byLine.has("t_cases.ts:7")).toBe(false)
    expect(byLine.has("t_cases.ts:8")).toBe(false)
    expect(res.findings).toHaveLength(6)
  })
})

describe("auto-proof variants: object-literal fields, aliases, and destructuring", () => {
  test("tracks multi-field objects, shorthand properties, and destructuring", async () => {
    const code = [
      "export function twoField(total: number, a: number, b: number): number {",
      "  const o = { first: a, second: b }",
      "  if (b >= 0) return total / o.second",
      "  return 0",
      "}",
      "export function shorthandBug(total: number, days: number): number {",
      "  const o = { days }",
      "  if (days >= 0) return total / o.days",
      "  return 0",
      "}",
      "export function destructuredBug(total: number, days: number): number {",
      "  const o = { d: days }",
      "  const { d } = o",
      "  if (days >= 0) return total / d",
      "  return 0",
      "}",
      "export function destructuredRenamedBug(total: number, days: number): number {",
      "  const o = { d: days }",
      "  const { d: denom } = o",
      "  if (days >= 0) return total / denom",
      "  return 0",
      "}",
      "export function guardOnFieldSafe(total: number, days: number): number {",
      "  const o = { d: days }",
      "  if (o.d === 0) return 0",
      "  return total / days",
      "}",
    ].join("\n")

    const res = await run(code)
    const divLines = res.findings.filter((f) => f.code === "ts/div-by-zero").map((f) => f.location)
    expect(divLines).toContain("variants.ts:3")
    expect(divLines).toContain("variants.ts:8")
    expect(divLines).toContain("variants.ts:14")
    expect(divLines).toContain("variants.ts:20")
    expect(divLines).not.toContain("variants.ts:26")
    expect(divLines).toHaveLength(4)
  })

  test("invalidates object fields on field, object, or source reassignment", async () => {
    const code = [
      "export function fieldReassigned(total: number, days: number): number {",
      "  const o = { d: days }",
      "  o.d = 5",
      "  if (days >= 0) return total / o.d",
      "  return 0",
      "}",
      "export function objReassigned(total: number, days: number): number {",
      "  let o = { d: days }",
      "  o = { d: 5 }",
      "  if (days >= 0) return total / o.d",
      "  return 0",
      "}",
      "export function sourceReassigned(total: number, x: number): number {",
      "  let days = x",
      "  const o = { d: days }",
      "  days = 0",
      "  if (days === 0) return total / o.d",
      "  return 0",
      "}",
      "export function fieldCompoundMut(total: number, days: number): number {",
      "  const o = { d: days }",
      "  o.d += 1",
      "  if (days >= 0) return total / o.d",
      "  return 0",
      "}",
    ].join("\n")

    const res = await run(code)
    expect(res.findings).toHaveLength(0)
  })
})

describe("auto-proof variants: affine numeric expressions and narrowing", () => {
  test("propagates positive, negative, and chained affine offsets", async () => {
    const code = [
      "export function negTwoBug(total: number, days: number): number {",
      "  const d = days - 2",
      "  if (days >= 2) return total / d",
      "  return 0",
      "}",
      "export function plusOneNegGuardBug(total: number, days: number): number {",
      "  const d = days + 1",
      "  if (days >= -1) return total / d",
      "  return 0",
      "}",
      "export function chainedAffineBug(total: number, days: number): number {",
      "  const a = days - 2",
      "  const b = a + 1",
      "  if (days >= 1) return total / b",
      "  return 0",
      "}",
      "export function safeGtOne(total: number, days: number): number {",
      "  const d = days - 1",
      "  if (days > 1) return total / d",
      "  return 0",
      "}",
      "export function safeGeZeroPlusOne(total: number, days: number): number {",
      "  const d = days + 1",
      "  if (days >= 0) return total / d",
      "  return 0",
      "}",
      "export function safeNegBound(total: number, days: number): number {",
      "  const d = days - 1",
      "  if (days < 0) return total / d",
      "  return 0",
      "}",
      "export function safeNeqOffset(total: number, days: number): number {",
      "  const d = days - 1",
      "  if (days === 1) return 0",
      "  return total / d",
      "}",
      "export function safeAliasChainGuard(total: number, days: number): number {",
      "  const d = days",
      "  const e = d",
      "  if (e === 0) return 0",
      "  return total / days",
      "}",
      "export function safeReassignedAffine(total: number, days: number): number {",
      "  let d = days - 1",
      "  d = 7",
      "  if (days >= 1) return total / d",
      "  return 0",
      "}",
    ].join("\n")

    const res = await run(code)
    const divLines = res.findings.filter((f) => f.code === "ts/div-by-zero").map((f) => f.location)
    expect(divLines).toEqual(["variants.ts:3", "variants.ts:8", "variants.ts:14"])
  })
})

describe("auto-proof variants: affine .length bounds", () => {
  test("catches computed out-of-bounds indices and proves guarded negative offsets", async () => {
    const code = [
      "export function lenPlusOneBug(xs: readonly string[]): string {",
      "  const i = xs.length - 2",
      "  return xs[i + 2]!",
      "}",
      "export function chainedIndexBug(xs: readonly string[]): string {",
      "  const i = xs.length - 1",
      "  const j = i + 1",
      "  return xs[j]!",
      "}",
      "export function safeSecondToLast(xs: readonly string[]): string {",
      '  if (xs.length < 2) return ""',
      "  const i = xs.length - 1",
      "  return xs[i - 1]!",
      "}",
      "export function safeSecondToLastLe(xs: readonly string[]): string {",
      '  if (xs.length <= 1) return ""',
      "  const i = xs.length - 1",
      "  return xs[i - 1]!",
      "}",
      "export function safeLengthAlias(xs: readonly string[]): string {",
      "  const n = xs.length",
      '  if (n === 0) return ""',
      "  return xs[n - 1]!",
      "}",
    ].join("\n")

    const res = await run(code)
    const boundLines = res.findings.filter((f) => f.code === "ts/bounds-out-of-range").map((f) => f.location)
    expect(boundLines).toEqual(["variants.ts:3", "variants.ts:8"])
    expect(res.proved.some((p) => p.subject === "variants.ts:13" && p.property.includes("ts/bounds-out-of-range"))).toBe(true)
    expect(res.proved.some((p) => p.subject === "variants.ts:18" && p.property.includes("ts/bounds-out-of-range"))).toBe(true)
    expect(res.proved.some((p) => p.subject === "variants.ts:23" && p.property.includes("ts/bounds-out-of-range"))).toBe(true)
  })
})

describe("auto-proof variants: non-terminating for loops", () => {
  test("catches unmodified condition variables and avoids false positives when terminating", async () => {
    const code = [
      "export function wrongUpdate(n: number): number {",
      "  let s = 0",
      "  for (let i = 0; i < n; s++) { s += i }",
      "  return s",
      "}",
      "export function noInitWrongUpdate(a: number, b: number): number {",
      "  let s = 0",
      "  for (; a < b; s++) { s += a }",
      "  return s",
      "}",
      "export function mismatchedCondVar(j: number, n: number): number {",
      "  let s = 0",
      "  for (let i = 0; j < n; i++) { s += j }",
      "  return s",
      "}",
      "export function commaWrongUpdate(n: number): number {",
      "  let s = 0",
      "  let k = 0",
      "  for (let i = 0; i < n; s++, k++) { s += k }",
      "  return s",
      "}",
      "export function safeIncrement(n: number): number {",
      "  let s = 0",
      "  for (let i = 0; i < n; i++) { s += i }",
      "  return s",
      "}",
      "export function safeBoundShrink(n: number): number {",
      "  let s = 0",
      "  for (let i = 0; i < n; s++) { n-- }",
      "  return s",
      "}",
    ].join("\n")

    const res = await run(code)
    const ntLines = res.findings.filter((f) => f.code === "ts/non-termination").map((f) => f.location)
    expect(ntLines).toEqual(["variants.ts:3", "variants.ts:8", "variants.ts:13", "variants.ts:19"])
  })
})

describe("auto-proof round 3 regressions", () => {
  test("1. recognizes splice(i--, 1), this.arr.pop()?.(), and owner method calls in while loops", async () => {
    const code = [
      "export class Queue {",
      "  private queue: number[] = []",
      "  private bursts: number[] = []",
      "  private unsubs: Array<() => void> = []",
      "  private retire(i: number): void { this.bursts.splice(i, 1) }",
      "  tick(limit: number): void {",
      "    for (let i = 0; i < this.queue.length; i++) {",
      "      if (this.queue[i]! > limit) this.queue.splice(i--, 1)",
      "    }",
      "    while (this.bursts.length > 0) this.retire(0)",
      "    while (this.unsubs.length > 0) { this.unsubs.pop()?.() }",
      "  }",
      "  realBug(): void {",
      "    while (this.queue.length > 0) { console.log(this.queue[0]) }",
      "  }",
      "}",
    ].join("\n")

    const res = await run(code, "r3_term.ts")
    const ntLines = res.findings.filter((f) => f.code === "ts/non-termination").map((f) => f.location)
    expect(ntLines).toEqual(["r3_term.ts:14"])
    expect(res.proved.some((p) => p.subject === "r3_term.ts:7" && p.property.includes("this.queue.length - i"))).toBe(true)
    expect(res.proved.some((p) => p.subject === "r3_term.ts:11" && p.property.includes("this.unsubs.length"))).toBe(true)
  })

  test("2. respects optional chaining rest[0]?.kind guards without bogus bounds errors", async () => {
    const code = [
      "interface Node { kind: string; children: Node[] }",
      "export function flatten(steps: Node[]): Node[] {",
      "  const rest = [...steps]",
      '  while (rest[0]?.kind === "series") rest.splice(0, 1, ...rest[0].children)',
      "  return rest",
      "}",
      "export function unguardedEmpty(steps: Node[]): Node {",
      "  const rest: Node[] = []",
      "  return rest[0]",
      "}",
    ].join("\n")

    const res = await run(code, "r3_opt.ts")
    const boundsLines = res.findings.filter((f) => f.code === "ts/bounds-out-of-range").map((f) => f.location)
    expect(boundsLines).toEqual(["r3_opt.ts:9"])
  })

  test("3. proves values.length >= 1 inside for (let offset = 1; offset <= values.length; offset++)", async () => {
    const code = [
      "export function nextMatch<T>(values: T[], from: number, match: (v: T) => boolean): T | undefined {",
      "  for (let offset = 1; offset <= values.length; offset++) {",
      "    const value = values[(from + offset) % values.length]!",
      "    if (match(value)) return value",
      "  }",
      "  return undefined",
      "}",
      "export function zeroStartBug(values: number[], from: number): number {",
      "  let total = 0",
      "  for (let offset = 0; offset <= values.length; offset++) {",
      "    total += (from + offset) % values.length",
      "  }",
      "  return total",
      "}",
    ].join("\n")

    const res = await run(code, "r3_divloop.ts")
    const divLines = res.findings.filter((f) => f.code === "ts/div-by-zero").map((f) => f.location)
    expect(divLines).toEqual(["r3_divloop.ts:11"])
    expect(res.proved.some((p) => p.subject === "r3_divloop.ts:3" && p.property.includes("values.length !== 0"))).toBe(true)
  })

  test("4. exempts guaranteed capturing groups from RegExp.exec and matchAll", async () => {
    const code = [
      "export function extractKeys(source: string): string[] {",
      '  const calls = /\\bt\\("([\\w.]+)"/g',
      "  const out: string[] = []",
      "  for (let call; (call = calls.exec(source));) {",
      "    out.push(call[1]!)",
      "  }",
      "  return out",
      "}",
      "export function extractDeps(manifest: string): string[] {",
      "  return [...manifest.matchAll(/^(\\S+?)(?:\\.workspace = true| = \\{ workspace = true)/gm)].map((m) => m[1]!)",
      "}",
      "export function badGroup(source: string): string {",
      '  const re = /\\bt\\("([\\w.]+)"/',
      "  const m = re.exec(source)",
      '  if (!m) return ""',
      "  return m[2]!",
      "}",
    ].join("\n")

    const res = await run(code, "r3_regex.ts")
    const nnLines = res.findings.filter((f) => f.code === "ts/unsafe-non-null-assertion").map((f) => f.location)
    expect(nnLines).toEqual(["r3_regex.ts:16"])
  })

  test("5. avoids false i = bytes.length - 1 bounds errors on stride-3/4 loops while catching out-of-stride access", async () => {
    const code = [
      "export function avgTone(bytes: Uint8ClampedArray): number {",
      "  let sum = 0",
      "  for (let i = 0; i < bytes.length; i += 4) {",
      "    sum += (bytes[i]! + bytes[i + 1]! + bytes[i + 2]!) / 3",
      "  }",
      "  return sum",
      "}",
      "export function sumXyz(verts: Float32Array): number {",
      "  let sum = 0",
      "  for (let i = 0; i < verts.length; i += 3) {",
      "    sum += verts[i]! + verts[i + 1]! + verts[i + 2]!",
      "  }",
      "  return sum",
      "}",
      "export function outOfStride(bytes: Uint8ClampedArray): number {",
      "  let sum = 0",
      "  for (let i = 0; i < bytes.length; i += 4) {",
      "    sum += bytes[i + 4]!",
      "  }",
      "  return sum",
      "}",
    ].join("\n")

    const res = await run(code, "r3_stride.ts")
    const boundsLines = res.findings.filter((f) => f.code === "ts/bounds-out-of-range").map((f) => f.location)
    expect(boundsLines).toEqual(["r3_stride.ts:18"])
    expect(res.proved.some((p) => p.subject === "r3_stride.ts:4" && p.property.includes("i + "))).toBe(false)
  })

  test("6. propagates non-empty as const array lengths through ternaries", async () => {
    const code = [
      'const NEAR = ["n1", "n2"] as const',
      'const FAR = ["f1", "f2", "f3", "f4"] as const',
      "export function pick(near: boolean, turn: number): string {",
      "  const set = near ? NEAR : FAR",
      "  return set[turn % set.length]!",
      "}",
      "const EMPTY = [] as const",
      "export function pickMaybeEmpty(near: boolean, turn: number): string {",
      "  const set = near ? NEAR : EMPTY",
      "  return set[turn % set.length]!",
      "}",
    ].join("\n")

    const res = await run(code, "r3_constlen.ts")
    const divLines = res.findings.filter((f) => f.code === "ts/div-by-zero").map((f) => f.location)
    expect(divLines).toEqual(["r3_constlen.ts:10"])
    expect(res.proved.some((p) => p.subject === "r3_constlen.ts:5" && p.property.includes("set.length !== 0"))).toBe(true)
  })

  test("7. recognizes Map.groupBy and set()+get() while flagging uninserted keys", async () => {
    const code = [
      "interface Screen { title: string }",
      "export function markDupes(screens: Screen[]): string[] {",
      "  const counts = Map.groupBy(screens, (s) => s.title)",
      "  const out: string[] = []",
      "  screens.forEach((s, i) => {",
      "    if (counts.get(s.title)!.length > 1) out.push(s.title + i)",
      "  })",
      "  return out",
      "}",
      "export function setThenGet(k: string, other: string): number {",
      "  const counts = new Map<string, number>()",
      "  counts.set(k, 1)",
      "  const ok = counts.get(k)!",
      "  const bad = counts.get(other)!",
      "  return ok + bad",
      "}",
    ].join("\n")

    const res = await run(code, "r3_map.ts")
    const nnLines = res.findings.filter((f) => f.code === "ts/unsafe-non-null-assertion").map((f) => f.location)
    expect(nnLines).toEqual(["r3_map.ts:14"])
  })
})
