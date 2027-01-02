import { expect, test } from "bun:test"
import type { AnalysisInput, AnalysisReport } from "../src/kernel/analysis"
import { jsRules, runJs } from "../src/frameworks/web/js"
import { JSON_RULE, LIFECYCLE, NAN, REGEXP, SORT, TEXT } from "../src/frameworks/web/js/model"
import { verifyEngineReceipt } from "../src/receipt"
import { sourceBatch } from "../src/standard/define"
import { createVcCache } from "../src/verify/cache"

const execute = sourceBatch("test-web-js", jsRules, "source", runJs).rules[0]!.analysis!.run
const run = async (code: string, source: string, options: Partial<AnalysisInput> = {}): Promise<AnalysisReport> =>
  execute({
    project: { rootDir: "/web-js-fixture", files: ["fixture.ts"], readFile: () => source },
    enabledRuleIds: new Set([code]),
    timeoutMs: 14000,
    bayleafBackend: "native",
    ...options,
  })
const violation = (report: AnalysisReport, code: string, engine: "bayleaf" | "smt" | "model-checker" = "bayleaf") => {
  const row = report.findings.find((finding) => finding.code === code && finding.severity !== "inconclusive")
  expect(row?.location).toMatch(/^fixture\.ts:\d+:\d+$/)
  expect(row?.level).toBe(engine === "model-checker" ? "bounded-model-checked" : "smt-proved")
  expect(verifyEngineReceipt(row?.receipt, code, [engine]).ok).toBe(true)
  return row!.meta!
}
const proof = (report: AnalysisReport, code: string, engine: "bayleaf" | "smt" | "model-checker" = "bayleaf") => {
  expect(report.findings).toEqual([])
  expect(report.coveredRuleIds.has(code)).toBe(true)
  const claim = report.proved.find((item) => item.ruleId === code && item.receipt?.engine === engine)
  expect(claim?.subject).toMatch(/^fixture\.ts:\d+:\d+ /)
  expect(claim?.level).toBe(engine === "model-checker" ? "bounded-model-checked" : "smt-proved")
  expect(verifyEngineReceipt(claim?.receipt, code, [engine]).ok).toBe(true)
  return claim!
}

test("checks comparator laws with the finite element domain, signed zeros and renamed aliases", async () => {
  const bad = `const data = [1, 2, 3]; const alias = data; alias.sort((x, y) => x === y ? 0 : (x === 1 && y === 2 || x === 2 && y === 3 || x === 3 && y === 1) ? -1 : 1);`
  const report = await run(SORT, bad)
  expect(violation(report, SORT).witness).toMatchObject({ law: "transitive strict order", triple: [1, 2, 3] })
  const safe = `const data = [3, -0, 2]; function ordered(a: number, b: number) { if (a === b) return -0; return a - b; } data.sort(ordered);`
  expect(proof(await run(SORT, safe), SORT).detail).toContain("ComparatorTripleLaws")
}, 60_000)

test("solves NaN reachability through a relational early exit and replays precision loss", async () => {
  const unsafe = `export function admit(input: string) { const n = Number(input); const copy = n; if (copy < 0 || copy > 10) return; return n; }`
  const report = await run(NAN, unsafe)
  expect(violation(report, NAN, "smt")).toMatchObject({ inputs: { input: "NaN" }, witness: { value: "NaN" } })
  const safe = unsafe.replace("if (copy <", "if (Number.isNaN(n)) return; if (copy <")
  expect(proof(await run(NAN, safe), NAN, "smt").detail).toContain("fp.isNaN")
  const int = await run(NAN, `export function asNumber() { const exact = 9007199254740993n; return Number(exact); }`)
  expect(violation(int, NAN).witness).toMatchObject({ integer: "9007199254740993", represented: "9007199254740992" })
}, 60_000)

test("tracks a module RegExp through a second entry call and a dominating cursor reset", async () => {
  const source = `const p = /a/g; const alias = p; export function lookup() { return alias.test("a"); }`
  const bad = await run(REGEXP, source)
  expect(violation(bad, REGEXP).witness).toMatchObject({ input: "a", before: 1, actual: { result: false, after: 0 }, fresh: { result: true, after: 1 } })
  expect(proof(await run(REGEXP, source.replace("return alias", "p.lastIndex = 0; return alias")), REGEXP).detail).toContain("StableRegExpUse")
}, 60_000)

test("checks surrogate boundaries with native slice replay and abstract regular-pattern costs", async () => {
  expect(violation(await run(TEXT, `const label = "a😀b"; label.slice(0, 2);`), TEXT).witness).toMatchObject({ input: "a😀b", start: 0, end: 2, outputUnits: [97, 55357] })
  proof(await run(TEXT, `const label = "a😀b"; label.slice(0, 3);`), TEXT)
  const regular = await run(TEXT, `export function match(s: string) { return /^(?:ab)+$/.test(s); }`)
  proof(regular, TEXT, "model-checker")
}, 60_000)

test("walks JSON graph aliases and distinguishes a shared leaf from a cycle", async () => {
  const prefix = `const node = {child: {count: 3}}; const ref = node.child; const encode = JSON.stringify;`
  const yes = await run(JSON_RULE, `${prefix} encode({node, ref});`)
  proof(yes, JSON_RULE)
  const cycle = await run(JSON_RULE, `${prefix} ref.parent = node; encode({node, ref});`)
  expect(violation(cycle, JSON_RULE).witness).toMatchObject({ error: "TypeError" })
  const loss = await run(JSON_RULE, `JSON.stringify({ payload: new Map(), total: Infinity, skipped: undefined });`)
  expect(violation(loss, JSON_RULE).witness).toMatchObject({ output: '{"payload":{},"total":null}' })
  proof(await run(JSON_RULE, `JSON.stringify({value: 1n}, (_key, v) => typeof v === "bigint" ? v.toString() : v);`), JSON_RULE)
  const hook = await run(JSON_RULE, `JSON.stringify({toJSON() { return 1n; }});`)
  expect(violation(hook, JSON_RULE).witness).toMatchObject({ error: "TypeError", projectedDesign: "post-hook native serialization" })
}, 60_000)

test("checks Date grammar and weak reachability across an explicit turn", async () => {
  expect(violation(await run(LIFECYCLE, `const parse = Date.parse; parse("2026-11-04 10:30");`), LIFECYCLE).witness).toMatchObject({ input: "2026-11-04 10:30" })
  proof(await run(LIFECYCLE, `Date.parse("2026-11-04T10:30:00.000Z");`), LIFECYCLE)
  const dynamic = await run(LIFECYCLE, `export function readDate(value: string) { return Date.parse(value); }`)
  expect(violation(dynamic, LIFECYCLE).witness).toMatchObject({ entryArguments: { value: "2026-11-04 10:30" } })
  const weak = `export async function read() { const w = new WeakRef({ready: true}); await new Promise(resolve => setTimeout(resolve, 0)); return w.deref().ready; }`
  const report = await run(LIFECYCLE, weak)
  expect(violation(report, LIFECYCLE).witness).toMatchObject({ beforeRead: 1, nativeMissingValue: "undefined" })
  proof(await run(LIFECYCLE, weak.replace("deref().ready", "deref()?.ready")), LIFECYCLE)
  proof(await run(LIFECYCLE, weak.replace("new Promise(resolve => setTimeout(resolve, 0))", "Promise.resolve()")), LIFECYCLE)
}, 60_000)

test("lowers disposal order and suppressed failures through abrupt completion", async () => {
  const cleanup = `export function close() { using a = {[Symbol.dispose]() { throw "A"; }}; using b = {[Symbol.dispose]() { throw "B"; }}; throw "body"; }`
  const result = proof(await run(LIFECYCLE, cleanup), LIFECYCLE)
  expect(result.detail).toContain("Suppressed(")
  expect(result.detail).toContain("ValidDisposal")
  const invalid = await run(LIFECYCLE, `export function broken() { using resource = {value: 3}; }`)
  expect(violation(invalid, LIFECYCLE).witness).toMatchObject({ error: "TypeError: missing callable disposal method" })
}, 60_000)

test("keeps unsupported and interrupted decisions outside proved", async () => {
  const unsupported = await run(SORT, `const rows = [1, 2]; declare const cmp: (a: number, b: number) => number; rows.sort(cmp);`)
  expect(unsupported.findings.some((d) => d.severity === "inconclusive")).toBe(true)
  expect(unsupported.proved).toEqual([])
  const interrupted = await run(JSON_RULE, `JSON.stringify({a: 1});`, { signal: AbortSignal.abort() })
  expect(interrupted.findings.some((d) => d.severity === "inconclusive")).toBe(true)
  expect(interrupted.proved).toEqual([])
  const scoped = await run(JSON_RULE, `JSON.stringify({a: 1n});`, { onlyFiles: new Set(["other.ts"]) })
  expect(scoped.findings).toEqual([])
  expect(scoped.proved).toEqual([])
}, 60_000)

test("certifies an exact guard over the 64-bit input and a concrete rounding witness", async () => {
  const before = `export function toId(value: bigint) { if (value < 0n) return; return Number(value); }`
  const unsafe = await run(NAN, before)
  expect(violation(unsafe, NAN, "smt").witness).toMatchObject({ integer: expect.any(String), represented: expect.any(String) })
  const safe = before.replace("if (value < 0n)", "if (value < 0n || value > 9007199254740991n)")
  proof(await run(NAN, safe), NAN, "smt")
  expect(violation(await run(NAN, `const id = Number("9007199254740993");`), NAN).witness).toMatchObject({ integer: "9007199254740993", represented: "9007199254740992" })
}, 60_000)

test("correlates Number conversion with the source string on both branches", async () => {
  const source = `export function emptyNumber(input: string) { if (input) return; const n = Number(input); if (n < 0) return; return n; }`
  proof(await run(NAN, source), NAN, "smt")
  expect(violation(await run(NAN, source.replace("if (input)", "if (!input)")), NAN, "smt").inputs).toMatchObject({ input: "NaN" })
}, 60_000)

test("certifies abstract pattern ambiguity without generating an input", async () => {
  const disjoint = `export function read(s: string) { return /^(?:a|b)+$/i.test(s); }`
  proof(await run(TEXT, disjoint), TEXT, "model-checker")
  const overlap = disjoint.replace("a|b", "a|A")
  const row = violation(await run(TEXT, overlap), TEXT, "model-checker")
  expect(row.witness).toMatchObject({ class: "exponential ambiguity", synchronizedTransitions: expect.any(Array) })
  expect(row.witness).not.toHaveProperty("input")
}, 60_000)

test("reaches a retained cursor after later entry states and certifies a symbolic fresh cursor", async () => {
  const source = `let rounds = 0; const pattern = /a/g; export function call() { rounds += 1; if (rounds < 4) pattern.lastIndex = 0; return pattern.test("a"); }`
  expect(violation(await run(REGEXP, source), REGEXP).witness).toMatchObject({ before: 1, input: "a" })
  const reset = `const pattern = /a/g; export function call(text: string) { pattern.lastIndex = 0; return pattern.test(text); }`
  expect(proof(await run(REGEXP, reset), REGEXP).detail).toContain("forall ends")
}, 60_000)

test("replays captured comparator mutations between successive calls", async () => {
  const source = `let flip = false; const values = [1, 2]; values.sort((a,b) => { flip = !flip; if (flip) return a - b; return b - a; });`
  const row = violation(await run(SORT, source), SORT)
  expect(row.witness).toMatchObject({ firstResult: expect.any(Number), laterResult: expect.any(Number), previousComparisons: expect.any(Array) })
  expect(row.constraint).toContain("StableSortStep")
}, 60_000)

test("proves slicing at the symbolic input's full length and supports imperative iteration", async () => {
  const safe = `export function full(text: string) { return text.substring(0, text.length); }`
  expect(proof(await run(TEXT, safe), TEXT).detail).toContain("AllTextSlicePreservesPairs")
  const source = `const terms = [1, 2]; let input = { good: true }; for (let i = 0; i < terms.length; i++) { if (i === 1) input.bad = 1n; } JSON.stringify(input);`
  expect(violation(await run(JSON_RULE, source), JSON_RULE).witness).toMatchObject({ error: "TypeError" })
  proof(await run(JSON_RULE, source.replace("input.bad = 1n", "input.bad = 1")), JSON_RULE)
}, 60_000)

test("keeps a dereferenced target over an awaited task and distinguishes sync disposal mode", async () => {
  const source = `export async function keep() { const w = new WeakRef({ok: true}); const target = w.deref(); await new Promise(r => setTimeout(r, 0)); return target.ok; }`
  proof(await run(LIFECYCLE, source), LIFECYCLE)
  const disposal = `export async function close() { using resource = { async [Symbol.dispose]() { await Promise.resolve(); } }; }`
  expect(violation(await run(LIFECYCLE, disposal), LIFECYCLE).witness).toMatchObject({ promiseReturned: true, awaitedByDisposal: false })
  const correct = disposal.replace("using resource", "await using resource").replace("Symbol.dispose", "Symbol.asyncDispose")
  expect(proof(await run(LIFECYCLE, correct), LIFECYCLE).detail).toContain("await")
}, 60_000)

test("solves cursor ToLength classes after writes to a RegExp alias", async () => {
  const source = `export function search(cursor: number) { const pattern = /a/y; const alias = pattern; alias.lastIndex = cursor; return pattern.test("a"); }`
  const bad = await run(REGEXP, source)
  expect(violation(bad, REGEXP, "smt").witness).toMatchObject({ input: "a", actual: { result: false }, fresh: { result: true } })
  proof(await run(REGEXP, source.replace("const pattern", "if (cursor >= 1) return; const pattern")), REGEXP, "smt")
  proof(await run(REGEXP, `const x = /a/g; x.lastIndex = "0"; x.test("a");`), REGEXP)
}, 60_000)

test("uses exact-input VC caching and keeps independent same-line sites distinct", async () => {
  const stored = createVcCache()
  let hits = 0
  const cache = {
    ...stored,
    get: (key: Parameters<typeof stored.get>[0]) => {
      const entry = stored.get(key)
      if (entry !== undefined) hits++
      return entry
    },
  }
  const safe = `JSON.stringify({first: 1}); JSON.stringify({second: 2});`
  const cold = await run(JSON_RULE, safe, { cache })
  proof(cold, JSON_RULE)
  expect(cold.proved.filter((claim) => claim.ruleId === JSON_RULE)).toHaveLength(2)
  const warm = await run(JSON_RULE, safe, { cache })
  proof(warm, JSON_RULE)
  expect(hits).toBeGreaterThan(0)
  const revised = await run(JSON_RULE, safe.replace("second: 2", "second: 2n"), { cache })
  expect(revised.proved.filter((claim) => claim.ruleId === JSON_RULE)).toHaveLength(1)
  expect(violation(revised, JSON_RULE).witness).toMatchObject({ error: "TypeError" })
}, 60_000)

test("keeps the optional WeakRef chain intact and checks erased non-null assertions", async () => {
  const source = `export default async function () { const w = new WeakRef({nested: {value: 1}}); await new Promise(r => setTimeout(r, 0)); return w.deref()?.nested.value; }`
  proof(await run(LIFECYCLE, source), LIFECYCLE)
  const unsafe = source.replace("?.nested.value", "!")
  expect(violation(await run(LIFECYCLE, unsafe), LIFECYCLE).witness).toMatchObject({ beforeRead: 1 })
}, 60_000)

test("preserves named exec captures and matched indices in a cursor-reset branch", async () => {
  const fixture = `const r = /(?<tag>a)/dg; const first = r.exec("a"); if (first?.groups?.tag === "a" && first.indices?.groups?.tag?.[0] === 0) r.lastIndex = 0; r.test("a");`
  proof(await run(REGEXP, fixture), REGEXP)
  expect(violation(await run(REGEXP, fixture.replace("=== 0", "=== 1")), REGEXP).witness).toMatchObject({ before: 1, input: "a" })
}, 60_000)

test("distinguishes bound-swap input-NaN propagation from real NaN guard bypasses", async () => {
  const valToP = `
export const flipVal = (val: number, min: number, max: number): number =>
  Math.abs(val * (Math.sign(val) || 1) - max) + min;
export function valToP(value: number, min: number, max: number): number {
  if (min > max) {
    [min, max] = [max, min];
    value = flipVal(value, min, max);
  }
  return (value - min) / (max - min);
}
`
  const swapReport = await run(NAN, valToP)
  expect(swapReport.findings).toEqual([])
  expect(proof(swapReport, NAN, "smt").detail).toContain("fp.isNaN")

  const clampBug = await run(NAN, `export function clampPos(x: number) { if (x < 0) { x = 0; } return x; }`)
  expect(violation(clampBug, NAN, "smt")).toMatchObject({ inputs: { x: "NaN" }, witness: { value: "NaN" } })

  const clampSafe = await run(NAN, `export function clampPosSafe(x: number) { if (!(x >= 0)) { x = 0; } return x; }`)
  expect(proof(clampSafe, NAN, "smt").detail).toContain("fp.isNaN")

  const multiSub = await run(NAN, `export function clampBranch(x: number, flag: boolean) { if (x < 0) { x = flag ? 0 : 1; } return x; }`)
  expect(violation(multiSub, NAN, "smt")).toMatchObject({ inputs: { x: "NaN" }, witness: { value: "NaN" } })

  const unguardedSecond = await run(NAN, `export function addAfter(x: number, y: number) { if (x < 0) return 0; return x + y; }`)
  expect(violation(unguardedSecond, NAN, "smt")).toMatchObject({ inputs: { x: "NaN" }, witness: { value: "NaN" } })

  const badTrueBranch = await run(NAN, `export function badGuard(x: number) { if (!(x >= 0)) return x; return 0; }`)
  expect(violation(badTrueBranch, NAN, "smt")).toMatchObject({ inputs: { x: "NaN" }, witness: { value: "NaN" } })

  const opaqueSibling = await run(NAN, `declare function unknownFn(): void; export function check(x: number) { if (x < 0) { unknownFn(); } return x; }`)
  expect(opaqueSibling.proved).toEqual([])
  expect(opaqueSibling.findings.some((f) => f.severity === "inconclusive")).toBe(true)
}, 60_000)

test("lowers pure ClassDeclaration without poisoning unrelated functions, and preserves class/short-circuit reasons", async () => {
  const withUnusedClass = `
export class Helper {
  run() { return 1; }
}
export function admit(input: string) {
  const n = Number(input);
  if (n < 0 || n > 10) return;
  return n;
}
`
  expect(violation(await run(NAN, withUnusedClass), NAN, "smt")).toMatchObject({ inputs: { input: "NaN" }, witness: { value: "NaN" } })
  const safeWithClass = withUnusedClass.replace("if (n < 0", "if (Number.isNaN(n)) return; if (n < 0")
  expect(proof(await run(NAN, safeWithClass), NAN, "smt").detail).toContain("fp.isNaN")

  const usesClass = `export class Box { value = 1; } export function f(x: number) { const b = new Box(); if (x < 0) return 0; return x + b.value; }`
  const usedReport = await run(NAN, usesClass)
  expect(usedReport.proved).toEqual([])
  expect(usedReport.findings.some((f) => f.severity === "inconclusive" && f.message.includes("Box"))).toBe(true)

  const staticSideEffect = `declare function ext(): number; export class Config { static v = ext(); } export function g(x: number) { if (x < 0) return; return x; }`
  const staticReport = await run(NAN, staticSideEffect)
  expect(staticReport.proved).toEqual([])
  expect(staticReport.findings.some((f) => f.severity === "inconclusive")).toBe(true)

  const shortCircuit = `declare const extFlag: boolean; export function h(x: number) { if (extFlag && x < 0) return; return x; }`
  const scReport = await run(NAN, shortCircuit)
  expect(scReport.proved).toEqual([])
  expect(scReport.findings.some((f) => f.severity === "inconclusive" && !f.message.startsWith("Short-circuit control depends on"))).toBe(true)
}, 60_000)
