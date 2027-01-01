import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const division = "ts/div-by-zero"
const gates = Array.from({ length: 7 }, (_, i) => `enabled${i}`)

const grid = (name: string, sign: string, reverse = false) => {
  const index = reverse ? "offset" : "slot"
  const code = [
    `export function ${name}(xs: number[], row: number, width: number, a: number, b: number, c: number, d: number, ${gates.map((g) => g + ": boolean").join(", ")}) {`,
    `  if (!(${gates.join(" && ")})) return 0;`,
    `  const ${index} = ${reverse ? "width * row" : "row * width"};`,
    `  if (${["a*b", "c*d", index].map((k) => `!Number.isInteger(${k}) || ${k} < 0 || ${k} >= xs.length`).join(" || ")}) return 0;`,
    `  return 42 / (xs.length ${sign} 1);`,
    "}",
  ].join("\n")
  return { path: `src/${name}.ts`, code }
}

test("preserves simultaneous nonlinear index guards when proving and replaying a divisor", async () => {
  const result = await runAutoProofs([grid("ratio", "+"), grid("bad", "-"), grid("flipped", "+", true)], { enabledRuleIds: new Set([division]), smtTimeoutMs: 500 })
  expect(result.proved.map(({ subject, ruleId, level }) => ({ subject, ruleId, level }))).toEqual([
    { subject: "src/ratio.ts:5", ruleId: division, level: "smt-proved" },
    { subject: "src/flipped.ts:5", ruleId: division, level: "smt-proved" },
  ])
  expect(result.findings.map(({ location, code, severity, level }) => ({ location, code, severity, level }))).toEqual([
    { location: "src/bad.ts:5", code: division, severity: "error", level: "smt-proved" },
  ])
  expect(result.trustBoundary).toEqual([])
  const failure = result.findings[0]!
  expect(failure.meta?.logic).toBe("QF_FP")
  const inputs = new Map(failure.counterexample!.split(", ").map((pair) => pair.split(" = ") as [string, string]))
  for (const gate of gates) expect(inputs.get(gate)).toBe("true")
  const length = Number(inputs.get("xs.length"))
  for (const [left, right] of [
    ["row", "width"],
    ["a", "b"],
    ["c", "d"],
  ] as const) {
    const index = Number(inputs.get(left)) * Number(inputs.get(right))
    expect(Number.isInteger(index) && index >= 0 && index < length).toBe(true)
  }
  expect(42 / (length - 1)).toBe(Infinity)
})

test("models ties to even on both sides of the last consecutive Float64 integers", async () => {
  const build = (name: string, direction: 1 | -1, bad: boolean) => {
    const step = direction === 1 ? "n + 1" : "n - 1"
    const range = direction === 1 ? "n >= 0 && n <= 9007199254740992" : "n <= 0 && n >= -9007199254740992"
    return {
      path: `src/${name}.ts`,
      code: [`export function ${name}(n:number) {`, `  if (!Number.isInteger(n) || !(${range})) return 0;`, `  return 1 / (${bad ? "(" + step + ") - n" : step});`, "}"].join("\n"),
    }
  }
  const result = await runAutoProofs([build("up", 1, false), build("down", -1, false), build("stuck", 1, true), build("repeated", -1, true)], {
    enabledRuleIds: new Set([division]),
    smtTimeoutMs: 1000,
  })
  expect(result.proved.map(({ subject, ruleId, level }) => ({ subject, ruleId, level }))).toEqual([
    { subject: "src/up.ts:3", ruleId: division, level: "smt-proved" },
    { subject: "src/down.ts:3", ruleId: division, level: "smt-proved" },
  ])
  for (const claim of result.proved) expect(claim.detail).toContain("QF_LIA")
  expect(result.findings.map(({ location, code, severity, level }) => ({ location, code, severity, level }))).toEqual([
    { location: "src/stuck.ts:3", code: division, severity: "error", level: "smt-proved" },
    { location: "src/repeated.ts:3", code: division, severity: "error", level: "smt-proved" },
  ])
  for (const [index, sign] of [1, -1].entries()) {
    const n = sign * 2 ** 53
    expect(result.findings[index]!.counterexample).toContain(`n = ${n}`)
    expect(n + sign - n).toBe(0)
  }
})

test("uses ordered Float64 ranks for clamped endpoints and replays a reversed slice", async () => {
  const code = "ts/bounds-out-of-range"
  const fixture = (name: string, expr: string) => ({
    path: `src/${name}.ts`,
    code: [`export function ${name}(text: string, pos: number) {`, `  return text.slice(${expr});`, "}"].join("\n"),
  })
  const result = await runAutoProofs([fixture("forward", "pos, pos + 10"), fixture("back", "pos + 10, pos"), fixture("next", "pos, 2 + pos")], {
    enabledRuleIds: new Set([code]),
    smtTimeoutMs: 500,
  })
  expect(result.proved.map(({ subject, ruleId, level }) => ({ subject, ruleId, level }))).toEqual([
    { subject: "src/forward.ts:2", ruleId: code, level: "smt-proved" },
    { subject: "src/next.ts:2", ruleId: code, level: "smt-proved" },
  ])
  for (const claim of result.proved) expect(claim.detail).toContain("QF_LIA")
  expect(result.findings.map(({ location, code, severity, level }) => ({ location, code, severity, level }))).toEqual([
    { location: "src/back.ts:2", code, severity: "error", level: "smt-proved" },
  ])
  const inputs = new Map(result.findings[0]!.counterexample!.split(", ").map((pair) => pair.split(" = ") as [string, string]))
  const pos = Number(inputs.get("pos"))
  const length = Number(inputs.get("text.length"))
  expect(pos).toBeGreaterThanOrEqual(0)
  expect(Math.min(length, Math.trunc(pos + 10))).toBeGreaterThan(Math.min(length, Math.trunc(pos)))
})

test("projects ordered sums only when the guard excludes NaN", async () => {
  const sample = (name: string, guard: string) => ({
    path: `src/${name}.ts`,
    code: [
      `export function ${name}(i:number, width:number, xs:number[]) {`,
      "  if (!Number.isInteger(i) || i < 0) return 0;",
      `  if (${guard}) return 1 / ((i + 1) - i);`,
      "  return 0;",
      "}",
    ].join("\n"),
  })
  const result = await runAutoProofs([sample("ordered", "0 * width + i < xs.length"), sample("unordered", "!(0 * width + i >= xs.length)")], {
    enabledRuleIds: new Set([division]),
    smtTimeoutMs: 1000,
  })
  expect(result.proved.map(({ subject, ruleId, level }) => ({ subject, ruleId, level }))).toEqual([{ subject: "src/ordered.ts:3", ruleId: division, level: "smt-proved" }])
  expect(result.proved[0]!.detail).toContain("QF_LIA")
  expect(result.findings.map(({ location, code, severity, level }) => ({ location, code, severity, level }))).toEqual([
    { location: "src/unordered.ts:3", code: division, severity: "error", level: "smt-proved" },
  ])
  const inputs = new Map(result.findings[0]!.counterexample!.split(", ").map((pair) => pair.split(" = ") as [string, string]))
  const i = Number(inputs.get("i"))
  const width = Number(inputs.get("width"))
  expect(Number.isInteger(i) && i >= 0).toBe(true)
  expect(Number.isNaN(0 * width + i)).toBe(true)
  expect(i + 1 - i).toBe(0)
})

test("requires strict progress from a moving component on every continuing path", async () => {
  const code = "ts/non-termination"
  const sample = (name: string, pause: boolean) => ({
    path: `src/${name}.ts`,
    code: [
      `export function ${name}(a:number[], b:number[], first:boolean, pause:boolean) {`,
      "  let i = 0, j = 0;",
      "  while(i < a.length && j < b.length) {",
      pause ? "    if (pause) continue;" : "",
      "    if (first) { i++; continue; }",
      "    j++;",
      "  }",
      "}",
    ].join("\n"),
  })
  const result = await runAutoProofs([sample("walk", false), sample("interrupt", true)], { enabledRuleIds: new Set([code]), smtTimeoutMs: 1000 })
  expect(result.proved).toEqual([
    expect.objectContaining({ subject: "src/walk.ts:3", ruleId: code, level: "smt-proved", property: expect.stringContaining("strict product ranking") }),
  ])
  expect(result.findings).toEqual([expect.objectContaining({ location: "src/interrupt.ts:3", code, severity: "error", level: "smt-proved" })])
  const inputs = new Map(result.findings[0]!.counterexample!.split(", ").map((pair) => pair.split(" = ") as [string, string]))
  const i = Number(inputs.get("i")),
    j = Number(inputs.get("j"))
  expect(i < Number(inputs.get("a.length")) && j < Number(inputs.get("b.length"))).toBe(true)
  const next = inputs.get("pause") === "true" ? [i, j] : inputs.get("first") === "true" ? [i + 1, j] : [i, j + 1]
  expect(next).toEqual([i, j])
})

test("keeps a contradictory, unavailable or opaque site outside proved", async () => {
  const code = "ts/bounds-out-of-range"
  const file = {
    path: "src/guard.ts",
    code: [
      "declare function external():unknown;",
      "export function clip(s:string, i:number) {",
      "  if(i < 0 && i >= 0) return s.slice(i, i + 2);",
      "  if(i < 0) return 1 / (external() as number);",
      "  return s.slice(i, i + 2);",
      "}",
      "export function grounded() { return 12/4; }",
    ].join("\n"),
  }
  const opts = { enabledRuleIds: new Set([code, division]), smtTimeoutMs: 1000 }
  const result = await runAutoProofs([file], opts)
  expect(result.proved.map((p) => [p.subject, p.ruleId, p.level])).toEqual([
    ["src/guard.ts:5", code, "smt-proved"],
    ["src/guard.ts:7", division, "static-ir-proved"],
  ])
  expect(result.findings).toContainEqual(expect.objectContaining({ location: "src/guard.ts:4", code: division, severity: "inconclusive" }))
  const skipped = await runAutoProofs([file], { ...opts, skipSmt: true })
  expect(skipped.proved.map((p) => [p.subject, p.ruleId, p.level])).toEqual([["src/guard.ts:7", division, "static-ir-proved"]])
  expect(skipped.trustBoundary).toContainEqual(expect.objectContaining({ surface: expect.stringContaining("src/guard.ts:5"), reason: "SMT was skipped" }))
})

test("composes offset order with the actual guard before truncating a slice", async () => {
  const code = "ts/bounds-out-of-range"
  const sample = (name: string, cmp: string) => ({
    path: `src/${name}.ts`,
    code: [
      `export function ${name}(text: string, start: number, cursor: number) {`,
      `  if (start < 0 || !(${cmp})) return "";`,
      "  return text.slice(start, cursor + 1);",
      "}",
    ].join("\n"),
  })
  const result = await runAutoProofs([sample("ordered", "cursor >= start + 2"), sample("renamed", "start + 2 <= cursor"), sample("crossed", "cursor < start - 1")], {
    enabledRuleIds: new Set([code]),
    smtTimeoutMs: 500,
  })
  expect(result.proved.map((p) => [p.subject, p.ruleId, p.level])).toEqual([
    ["src/ordered.ts:3", code, "smt-proved"],
    ["src/renamed.ts:3", code, "smt-proved"],
  ])
  for (const claim of result.proved) expect(claim.detail).toContain("QF_LIA")
  expect(result.findings).toEqual([expect.objectContaining({ location: "src/crossed.ts:3", code, severity: "error", level: "smt-proved" })])
  const model = new Map(result.findings[0]!.counterexample!.split(", ").map((entry) => entry.split(" = ") as [string, string]))
  const start = Number(model.get("start"))
  const cursor = Number(model.get("cursor"))
  const length = Number(model.get("text.length"))
  expect(start >= 0 && cursor < start - 1 && cursor + 1 >= 0).toBe(true)
  expect(Math.min(length, Math.trunc(start))).toBeGreaterThan(Math.min(length, Math.trunc(cursor + 1)))
})
