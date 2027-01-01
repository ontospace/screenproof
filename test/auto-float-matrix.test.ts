import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const bounds = "ts/bounds-out-of-range"
const nonNull = "ts/unsafe-non-null-assertion"
const termination = "ts/non-termination"
const rules = new Set([bounds, nonNull, termination])
const options = { enabledRuleIds: rules, smtTimeoutMs: 1000 }
const bindings = (text: string) => new Map(text.split(", ").map((s) => s.split(" = ") as [string, string]))
const matrix = (name: string, offset: string) => ({
  path: `src/${name}.ts`,
  code: [
    `export function ${name}(a:Float64Array,n:number,i:number,j:number){`,
    "  if (!Number.isSafeInteger(n) || n < 1 || a.length !== n * n) return 0;",
    "  if (!(Number.isInteger(i) && i >= 0 && i < n)) return 0;",
    "  if (!(Number.isInteger(j) && j >= 0 && j < n)) return 0;",
    `  return a[${offset}]!;`,
    "}",
  ].join("\n"),
})
test("proves exact row-major and transposed products and replays the one-past offset", async () => {
  const result = await runAutoProofs([matrix("read", "i * n + j"), matrix("flipped", "i + n * j"), matrix("past", "i * n + j + 1")], options)
  for (const c of result.proved) expect(c.detail).toContain("QF_NIA")
  const proved = result.proved.map((c) => [c.subject, c.ruleId, c.level]).sort()
  expect(proved).toEqual(["flipped", "read"].flatMap((name) => [bounds, nonNull].map((rule) => [`src/${name}.ts:5`, rule, "smt-proved"])))
  expect(result.findings.map((f) => [f.location, f.code, f.severity, f.level]).sort()).toEqual([bounds, nonNull].map((rule) => ["src/past.ts:5", rule, "error", "smt-proved"]))
  for (const fail of result.findings) {
    const inputs = bindings(fail.counterexample!)
    const n = Number(inputs.get("n")),
      i = Number(inputs.get("i")),
      j = Number(inputs.get("j"))
    expect(Number.isSafeInteger(n) && n >= 1 && Number(inputs.get("a.length")) === n * n).toBe(true)
    expect([i, j].every((k) => Number.isInteger(k) && k >= 0 && k < n)).toBe(true)
    expect(i * n + j + 1).toBe(n * n)
  }
})

const sweep = (name: string, mutate: boolean) => ({
  path: `src/${name}.ts`,
  code: [
    `export function ${name}(a:Float64Array,n:number,skip:boolean) {`,
    "  if (!Number.isSafeInteger(n) || n < 1 || !Number.isSafeInteger(n*n*8) || a.length !== n*n) return;",
    "  const b = a;",
    "  for (let i = 0; i < n; ++i) {",
    "    for (let j = 0; j < n; ++j) {",
    "      if(skip) continue;",
    `      const offset = n*i + j${mutate ? " + 1" : ""};`,
    "      const x = b[offset]!;",
    "      a[offset] = x + 1;",
    "    }",
    "  }",
    "}",
  ].join("\n"),
})
test("preserves a typed array's extent across writes and checks nested loop backedges", async () => {
  const result = await runAutoProofs([sweep("sweep", false), sweep("overflow", true)], options)
  const proofs = result.proved
    .filter((c) => c.subject.includes("sweep.ts"))
    .map((c) => [c.subject, c.ruleId, c.level])
    .sort()
  expect(proofs).toEqual([
    ["src/sweep.ts:4", termination, "smt-proved"],
    ["src/sweep.ts:5", termination, "smt-proved"],
    ["src/sweep.ts:8", bounds, "smt-proved"],
    ["src/sweep.ts:8", nonNull, "smt-proved"],
  ])
  expect(result.findings.map((f) => [f.location, f.code, f.severity, f.level]).sort()).toEqual([bounds, nonNull].map((rule) => ["src/overflow.ts:8", rule, "error", "smt-proved"]))
  for (const fail of result.findings) {
    const inputs = bindings(fail.counterexample!)
    const n = Number(inputs.get("n"))
    expect([n, Number(inputs.get("a.length")), inputs.get("skip")]).toEqual([1, 1, "false"])
    const a = new Float64Array(n * n)
    expect(a[0 * n + 0 + 1]).toBeUndefined()
  }
})

test("checks a conditional coordinate under its own integer guard", async () => {
  const file = (name: string, guard: boolean) => ({
    path: `src/${name}.ts`,
    code: [
      `export function ${name}(a: Uint8Array, n:number, swap:boolean, first:number, second:number) {`,
      "  if (!Number.isSafeInteger(n) || n < 1 || a.length !== n*n) return 0;",
      "  const pos = swap ? first : second;",
      `  if (${guard ? "!Number.isInteger(pos) || " : ""}pos < 0 || pos >= n) return 0;`,
      "  return a[pos * n]!;",
      "}",
    ].join("\n"),
  })
  const r = await runAutoProofs([file("guarded", true), file("unchecked", false)], options)
  expect(r.proved.map((p) => [p.subject, p.ruleId, p.level]).sort()).toEqual([bounds, nonNull].map((rule) => ["src/guarded.ts:5", rule, "smt-proved"]))
  expect(r.findings.map((f) => [f.location, f.code, f.severity, f.level]).sort()).toEqual([bounds, nonNull].map((rule) => ["src/unchecked.ts:5", rule, "error", "smt-proved"]))
  for (const f of r.findings) {
    const inputs = bindings(f.counterexample!)
    const n = Number(inputs.get("n")),
      pos = Number(inputs.get(inputs.get("swap") === "true" ? "first" : "second"))
    expect(Number.isSafeInteger(n) && n > 0 && n * n === Number(inputs.get("a.length"))).toBe(true)
    expect(!(pos < 0 || pos >= n)).toBe(true)
    expect(Number.isInteger(pos * n)).toBe(false)
  }
})

test("does not infer integer square roots for fractional operands or offsets", async () => {
  const code = "ts/div-by-zero"
  const sample = (name: string, value: string) => ({
    path: `src/${name}.ts`,
    code: [`export function ${name}(n:number){`, "  if (!Number.isSafeInteger(n)) return 0;", `  const q=${value};`, "  if (q*q <= 3) return 1/(q-1.5);", "  return 0;", "}"].join(
      "\n"
    ),
  })
  const r = await runAutoProofs([sample("whole", "n"), sample("fraction", "n+0.5")], { ...options, enabledRuleIds: new Set([code]) })
  expect(r.proved.map((p) => [p.subject, p.ruleId, p.level])).toEqual([["src/whole.ts:4", code, "smt-proved"]])
  expect(r.findings).toEqual([
    expect.objectContaining({ location: "src/fraction.ts:4", code, level: "smt-proved", severity: "error", counterexample: expect.stringContaining("n = 1") }),
  ])
  const q = 1 + 0.5
  expect(q * q <= 3 && q - 1.5 === 0).toBe(true)
})

test("checks the byte width after adding a reference coordinate at the binary64 boundary", async () => {
  const rule = "ts/integer-overflow-nan"
  const file = (name: string, width: string) => ({
    path: `src/${name}.ts`,
    code: [
      `export function ${name}(count:number){`,
      "  if(!Number.isSafeInteger(count) || count<33554430)return;",
      "  const side = count+1;",
      `  if(!Number.isSafeInteger(side*side*${width}.BYTES_PER_ELEMENT))return;`,
      "  return new Float64Array(side*side);",
      "}",
    ].join("\n"),
  })
  const r = await runAutoProofs([file("fullWidth", "Float64Array"), file("halfWidth", "Uint32Array")], { ...options, enabledRuleIds: new Set([rule]) })
  expect(r.proved.map((p) => [p.subject, p.ruleId, p.level])).toEqual([["src/fullWidth.ts:5", rule, "smt-proved"]])
  expect(r.proved[0]!.detail).toContain("QF_NIA")
  expect(r.findings.map((f) => [f.location, f.code, f.severity, f.level])).toEqual([["src/halfWidth.ts:5", rule, "error", "smt-proved"]])
  const count = Number(bindings(r.findings[0]!.counterexample!).get("count"))
  expect(count).toBe(33554431)
  const side = count + 1
  expect(Number.isSafeInteger(side * side * Uint32Array.BYTES_PER_ELEMENT)).toBe(true)
  expect(side * side * Float64Array.BYTES_PER_ELEMENT).toBe(2 ** 53)
  expect(Number.isSafeInteger(count * count * Float64Array.BYTES_PER_ELEMENT)).toBe(true)
})

test("a backedge that undoes the counter update still needs a ranking", async () => {
  const file = (name: string, stall: boolean) => ({
    path: `src/${name}.ts`,
    code: [
      `export function ${name}(a:Float64Array,n:number,pause:boolean){`,
      "  if(!Number.isSafeInteger(n) || n<1 || a.length!==n*n)return;",
      "  for(let i=0; i<n; i++){",
      `    if(pause){ ${stall ? "--i;" : ""} continue; }`,
      "    a[i*n]=1;",
      "  }",
      "}",
    ].join("\n"),
  })
  const r = await runAutoProofs([file("moving", false), file("stuck", true)], options)
  expect(r.proved.map((p) => [p.subject, p.ruleId, p.level])).toContainEqual(["src/moving.ts:3", termination, "smt-proved"])
  expect(r.findings).toEqual([expect.objectContaining({ location: "src/stuck.ts:3", code: termination, severity: "error", level: "smt-proved" })])
  const inputs = bindings(r.findings[0]!.counterexample!)
  const i = Number(inputs.get("i")),
    n = Number(inputs.get("n"))
  expect(i < n && n * n === Number(inputs.get("a.length")) && inputs.get("pause") === "true").toBe(true)
  expect(i - 1 + 1).toBe(i)
})

test("a nested loop with no exit must be unreachable or block its parent's proof", async () => {
  const file = (name: string, guard: string, exit = "") => ({
    path: `src/${name}.ts`,
    code: [
      `export function ${name}(a:Float64Array,n:number){`,
      "  if(!Number.isSafeInteger(n) || n<1 || a.length!==n*n)return;",
      "  for(let i=0; i<n; i++){",
      `    if(i${guard}n){`,
      `      while(true){ a[i*n]=1; ${exit} }`,
      "    }",
      "    a[i*n]=0;",
      "  }",
      "}",
    ].join("\n"),
  })
  const r = await runAutoProofs([file("skipped", ">="), file("blocked", "<"), file("returned", "<", "return i;")], options)
  expect(r.proved.map((p) => [p.subject, p.ruleId, p.level]).sort()).toEqual([
    ["src/returned.ts:3", termination, "smt-proved"],
    ["src/returned.ts:5", termination, "static-ir-proved"],
    ["src/skipped.ts:3", termination, "smt-proved"],
  ])
  expect(r.findings.map((f) => [f.location, f.severity, f.code]).sort()).toEqual([
    ["src/blocked.ts:3", "inconclusive", termination],
    ["src/blocked.ts:5", "error", termination],
  ])
  const failure = r.findings.find((f) => f.severity === "error")!
  expect(failure.level).toBe("smt-proved")
  const inputs = bindings(failure.counterexample!)
  expect([inputs.get("n"), inputs.get("a.length")]).toEqual(["1", "1"])
  const a = new Float64Array(1)
  const i = 0
  expect(i < a.length).toBe(true)
  a[i] = 1
  const after = a.slice()
  a[i] = 1
  expect(a).toEqual(after)
})

test("selection of a parent still requires a proof for its imported child", async () => {
  const helper = {
    path: "src/rows.ts",
    code: [
      "export function clear(a:Uint8Array,n:number,row:number){",
      "  for(let col=0;col<n;col++){ a[row*n+col]=0; }",
      "}",
      "export function stall(a:Uint8Array,n:number,row:number){",
      "  for(;;){ a[n*row]=0; }",
      "}",
    ].join("\n"),
  }
  const caller = {
    path: "src/driver.ts",
    code: [
      'import {clear,stall} from "./rows"',
      ...["clear", "stall"].flatMap((fn) => [
        `export function ${fn}All(a:Uint8Array,n:number){`,
        "  if(!Number.isSafeInteger(n)||n<1||a.length!==n*n)return;",
        `  for(let row=0;row<n;++row){${fn}(a,n,row)}`,
        "}",
      ]),
    ].join("\n"),
  }
  const r = await runAutoProofs([caller, helper], { ...options, onlyFiles: new Set([caller.path]) })
  expect(r.proved.map((p) => [p.subject, p.ruleId, p.level])).toEqual([["src/driver.ts:4", termination, "smt-proved"]])
  expect(r.findings).toEqual([
    expect.objectContaining({ location: "src/driver.ts:8", code: termination, severity: "inconclusive", message: expect.stringContaining("nested loop") }),
  ])
})

test("an external alias can invalidate the previous typed-array extent", async () => {
  const name = "src/effects.ts"
  const source = {
    path: name,
    code: [
      "declare function external(data:Float64Array):void",
      "export function inspect(data:Float64Array) {",
      "  if(data.length!==1)return;",
      "  const alias=data;",
      "  const before=data[0]!;",
      "  external(alias);",
      "  return data[0]! + before;",
      "}",
    ].join("\n"),
  }
  const r = await runAutoProofs([source], options)
  expect(r.proved.map((p) => [p.subject, p.ruleId, p.level]).sort()).toEqual([bounds, nonNull].map((rule) => [name + ":5", rule, "smt-proved"]))
  expect(r.findings.map((f) => [f.location, f.code, f.severity]).sort()).toEqual([bounds, nonNull].map((rule) => [name + ":7", rule, "inconclusive"]))
  for (const f of r.findings) expect(f.message).toContain("path depends on an opaque call")
  const data = new Float64Array([3])
  const alias = data
  const before = data[0]
  structuredClone(alias.buffer, { transfer: [alias.buffer] })
  expect([before, data.length, data[0]]).toEqual([3, 0, undefined])
  const skipped = await runAutoProofs([source], { ...options, skipSmt: true })
  expect(skipped.proved).toEqual([])
  expect(skipped.trustBoundary).toContainEqual(expect.objectContaining({ surface: expect.stringContaining(name + ":5"), reason: "SMT was skipped" }))
})
