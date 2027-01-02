import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { ForkStore } from "../src/verify/auto-proof/float-store"
import { DomainHistory } from "../src/verify/auto-proof/float-domain-history"
import { keyOfTerm, literal, term, type Term } from "../src/verify/auto-proof/float-terms"

const division = "ts/div-by-zero"
const run = async (sources: Readonly<Record<string, string>>, smtTimeoutMs = 500) =>
  runAutoProofs(
    Object.entries(sources).map(([name, code]) => ({ path: `src/${name}.ts`, code })),
    { enabledRuleIds: new Set([division]), smtTimeoutMs }
  )

const numberFrom = (witness: string, label: string): number => {
  const binding = witness.split(", ").find((part) => part.startsWith(label + " = "))
  expect(binding).toBeDefined()
  return Number(binding!.slice(label.length + 3))
}

test("projects a shifted Float64 expression into a bounded, divisible Int32 result", async () => {
  const result = await run({
    safe: ["export function ratio(a: number, b: number, c: number) {", "  const word = ((a + b) * c) << 7;", "  return 12 / (word - 1);", "}"].join("\n"),
    renamed: ["export function proportion(x: number, y: number, multiplier: number) {", "  return 12 / ((multiplier * (y + x) << 39) - 1);", "}"].join("\n"),
    unsafe: ["export function ratio(a: number, b: number, c: number) {", "  const word = ((a + b) * c) << 7;", "  return 12 / (word - 128);", "}"].join("\n"),
    unknown: ["declare function external(): unknown;", "export function ratio() { return 12 / (external() as number); }"].join("\n"),
  })

  expect(result.proved.map(({ ruleId, subject, level }) => ({ ruleId, subject, level }))).toEqual([
    { ruleId: division, subject: "src/safe.ts:3", level: "smt-proved" },
    { ruleId: division, subject: "src/renamed.ts:2", level: "smt-proved" },
  ])
  for (const claim of result.proved) expect(claim.detail).toContain("QF_LIA")
  expect(result.findings.map(({ code, location, severity }) => ({ code, location, severity }))).toEqual([
    { code: division, location: "src/unsafe.ts:3", severity: "error" },
    { code: division, location: "src/unknown.ts:2", severity: "inconclusive" },
  ])
  const witness = result.findings[0]!
  expect(witness.level).toBe("smt-proved")
  expect(witness.meta?.logic).toBe("QF_FP")
  expect(witness.meta?.encoding).toBe("QF_FPBV")
  const [a, b, c] = ["a", "b", "c"].map((name) => numberFrom(witness.counterexample!, name))
  expect((((a! + b!) * c!) << 7) - 128).toBe(0)
  expect(result.trustBoundary).toEqual([expect.objectContaining({ surface: "auto-proof:ts/div-by-zero@src/unknown.ts:2:34", reason: "divisor coercion is unmodelled" })])
})

test("keeps map snapshots and alias writes isolated across symbolic forks", async () => {
  const source = (read: string) =>
    [
      "export function ratio(take: boolean) {",
      "  const table = new Map([['first', 2], ['backup', 5]]);",
      "  const snapshot = [...table.values()];",
      "  const alias = table;",
      "  if (take) alias.set('first', 0);",
      `  return 12 / ${read};`,
      "}",
    ].join("\n")
  const result = await run({ safe: source("snapshot[0]!"), unsafe: source("table.get('first')!") })
  expect(result.proved.map(({ subject, ruleId, level }) => ({ subject, ruleId, level }))).toEqual([{ subject: "src/safe.ts:6", ruleId: division, level: "static-ir-proved" }])
  expect(result.findings.map(({ location, code, severity, level }) => ({ location, code, severity, level }))).toEqual([
    { location: "src/unsafe.ts:6", code: division, severity: "error", level: "smt-proved" },
  ])
  const witness = result.findings[0]!.counterexample
  expect(witness).toContain("take = true")
  const table = new Map([
    ["first", 2],
    ["backup", 5],
  ])
  const snapshot = [...table.values()]
  if (witness?.includes("take = true")) table.set("first", 0)
  expect(12 / table.get("first")!).toBe(Infinity)
  expect(12 / snapshot[0]!).toBe(6)
})

test("proves decreasing signed-word steps and replays a branch that keeps the old value", async () => {
  const code = "ts/non-termination"
  const source = (pause: string) =>
    ["export function reduce(index: number, pause: boolean) {", "  while (index > 0) {", pause, "    index = ((index + 1) >> 1) - 1;", "  }", "}"].join("\n")
  const result = await runAutoProofs(
    [
      { path: "src/advance.ts", code: source("") },
      { path: "src/stall.ts", code: source("    if (pause) continue;") },
    ],
    { enabledRuleIds: new Set([code]), smtTimeoutMs: 2000 }
  )
  expect(result.proved.map(({ ruleId, subject, level }) => ({ ruleId, subject, level }))).toEqual([{ ruleId: code, subject: "src/advance.ts:2", level: "smt-proved" }])
  expect(result.findings.map(({ code, location, severity, level }) => ({ code, location, severity, level }))).toEqual([
    { code, location: "src/stall.ts:2", severity: "error", level: "smt-proved" },
  ])
  const witness = result.findings[0]!.counterexample!
  expect(witness).toContain("pause = true")
  const index = numberFrom(witness, "index")
  const pause = witness.includes("pause = true")
  expect(index).toBeGreaterThan(0)
  const next = pause ? index : ((index + 1) >> 1) - 1
  expect(next).toBe(index)
})

test("joins guarded writes with the same ordered Map keys without losing values", async () => {
  const flags = Array.from({ length: 9 }, (_, i) => `f${i}`)
  const signature = flags.map((f) => `${f}: boolean`).join(", ")
  const source = (last: string) =>
    [
      `export function ratio(${signature}) {`,
      "  const slots = new Map([['score', 1]]);",
      ...flags.map((f, i) => `  if (${f}) slots.set('score', slots.get('score')! + ${2 ** i}); else slots.set('score', slots.get('score')!);`),
      `  return 12 / (${last});`,
      "}",
    ].join("\n")
  const result = await run({ safe: source("slots.get('score')!"), unsafe: source("slots.get('score')! - 200") }, 2000)
  expect(result.proved.map(({ subject, ruleId, level }) => ({ subject, ruleId, level }))).toEqual([{ subject: "src/safe.ts:12", ruleId: division, level: "smt-proved" }])
  expect(result.findings.map(({ location, code, severity, level }) => ({ location, code, severity, level }))).toEqual([
    { location: "src/unsafe.ts:12", code: division, severity: "error", level: "smt-proved" },
  ])
  const witness = result.findings[0]!.counterexample!
  const store = new Map([["score", 1]])
  for (const [i, flag] of flags.entries()) {
    const binding = witness.split(", ").find((part) => part.startsWith(flag + " = "))
    expect(binding).toBeDefined()
    if (binding?.endsWith("true")) store.set("score", store.get("score")! + 2 ** i)
  }
  expect(store.get("score")).toBe(200)
})

test("preserves Map insertion order after a cached miss, delete and reinsert", async () => {
  const source = (index: number) =>
    [
      "export function ratio() {",
      "  const entries = new Map([['a', 2], ['b', 5]]);",
      "  entries.get('missing');",
      "  entries.delete('a');",
      "  entries.set('a', 0);",
      "  entries.set('missing', 3);",
      `  return 12 / [...entries.values()][${index}]!;`,
      "}",
    ].join("\n")
  const result = await run({ safe: source(0), unsafe: source(1) })
  expect(result.proved.map(({ subject, ruleId, level }) => ({ subject, ruleId, level }))).toEqual([{ subject: "src/safe.ts:7", ruleId: division, level: "static-ir-proved" }])
  expect(result.findings.map(({ location, code, severity, level }) => ({ location, code, severity, level }))).toEqual([
    { location: "src/unsafe.ts:7", code: division, severity: "error", level: "static-ir-proved" },
  ])
  const entries = new Map([
    ["a", 2],
    ["b", 5],
  ])
  entries.get("missing")
  entries.delete("a")
  entries.set("a", 0)
  entries.set("missing", 3)
  expect([...entries.values()]).toEqual([5, 0, 3])
})

test("keeps store values and insertion order when sharing, deleting and compacting", () => {
  const store = new ForkStore<string, object>()
  const first = { n: 1 }
  const replacement = { n: 2 }
  store.set("x", first).set("y", first)
  const sibling = store.fork()
  sibling.delete("x")
  sibling.set("x", replacement)
  store.set("z", first)
  expect([...store]).toEqual([
    ["x", first],
    ["y", first],
    ["z", first],
  ])
  expect([...sibling]).toEqual([
    ["y", first],
    ["x", replacement],
  ])
  expect([...store.changesFrom(sibling)!]).toEqual(["z", "x"])
  const expected = new Map(sibling)
  let current = sibling
  for (let i = 0; i < 80; i++) {
    current = current.fork()
    const key = `branch${i}`
    expected.set(key, first)
    current.set(key, first)
  }
  expect([...current]).toEqual([...expected])
  expect(sibling.size).toBe(2)
})

test("sealed point lookups retain tombstones and sibling deltas through deep forks", () => {
  const keys = Array.from({ length: 39 }, (_, i) => "binding" + i)
  const root = new ForkStore<string, object>()
  const expected = new Map<string, object>()
  for (const k of keys) {
    const v = { k }
    root.set(k, v)
    expected.set(k, v)
  }
  let current = root.fork()
  for (let i = 0; i < 69; i++) {
    const sibling = current.fork()
    const prior = new Map(expected)
    const deleted = keys[i % keys.length]!
    const changed = keys[(i + 5) % keys.length]!
    const value = { i }
    current.delete(deleted)
    expected.delete(deleted)
    current.set(changed, value)
    expected.set(changed, value)
    const next = current.fork()
    for (const k of keys) expect(next.get(k)).toBe(expected.get(k))
    expect([...next]).toEqual([...expected])
    expect([...sibling]).toEqual([...prior])
    const other = keys[(i + 2) % keys.length]!
    sibling.set(other, { sibling: true })
    expect(next.get(other)).toBe(expected.get(other))
    const delta = next.changesFrom(sibling)
    if (delta) {
      for (const k of keys) if (next.get(k) !== sibling.get(k)) expect(delta.has(k)).toBe(true)
    }
    current = next
  }
  expect(current.changesFrom(root)).toBeUndefined()
  expect(root.size).toBe(keys.length)
})

test("uses compact symbolic Map keys and preserves signed zero inside them", async () => {
  const x: Term = { kind: "symbol", sort: "Float64", id: "spv_0", label: "x", input: true }
  expect(keyOfTerm(term("divide", x, literal(0)))).not.toBe(keyOfTerm(term("divide", x, literal(-0))))
  expect(keyOfTerm(literal(0))).toBe(keyOfTerm(literal(-0)))
  let expression = x as Term
  for (let i = 0; i < 80; i++) expression = term("plus", expression, expression)
  expect(keyOfTerm(expression).length).toBeLessThan(40)

  const result = await run({
    safe: ["export function ratio() {", "  const key = [...new Map([[-0, 2]]).keys()][0];", "  return 12 / (Object.is(key, -0) ? 0 : 1);", "}"].join("\n"),
  })
  expect(result.findings).toEqual([])
  expect(result.proved.map(({ ruleId, subject, level }) => ({ ruleId, subject, level }))).toEqual([{ ruleId: division, subject: "src/safe.ts:3", level: "static-ir-proved" }])
  expect(12 / (Object.is([...new Map([[-0, 2]]).keys()][0], -0) ? 0 : 1)).toBe(12)
})

test("keeps domain snapshots independent and joins only their common prefix", () => {
  const first = literal(1)
  const second = literal(2)
  const third = literal(3)
  const history = new DomainHistory()
  history.push(first)
  const branch = history.fork()
  branch.push(second, third)
  history.push(second)
  const shared = DomainHistory.common([history, branch])
  expect([...history]).toEqual([first, second])
  expect([...branch]).toEqual([first, second, third])
  expect([...shared]).toEqual([first, second])
  expect(history.sameAs(shared)).toBe(true)
  expect(branch.sameAs(shared)).toBe(false)
})

test("root snapshots keep deleted slots absent and preserve branch order across compaction", () => {
  const store = new ForkStore<string, object>()
  const a = {},
    b = {},
    c = {}
  store.set("a", a).set("b", b).set("c", c)
  store.delete("b")
  const first = store.snapshot()
  let branch = store.fork()
  const frozen = store.snapshot()
  for (let i = 0; i < 60; i++) {
    branch.delete("a")
    branch.set("a", { i })
    branch = branch.fork()
  }
  branch.set("b", b)
  store.clear()
  expect([...first]).toEqual([
    ["a", a],
    ["c", c],
  ])
  expect([...frozen]).toEqual([...first])
  expect([...branch.snapshot()]).toEqual([
    ["c", c],
    ["a", { i: 59 }],
    ["b", b],
  ])
  expect([...store.snapshot()]).toEqual([])
})
