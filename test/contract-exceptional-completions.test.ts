import { expect, it } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import type { ContractsReport } from "../src/bin/contracts-report"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const filePath = "src/limits.ts"
const source = String.raw`class LimitError extends Error {
 readonly code="limit"
 constructor(readonly limit: "depth" | "nodes") {
  super("Exceeded " + limit + ".")
  this.name = "LimitError"
 }
}
function stop(limit:"depth" | "nodes"): string {
 throw new LimitError(limit)
}
export function bounded(text:string):string {
 //@ may-throw text.length > 64
 //@ ensures text.length <= 64 ==> \result === text
 if(text.length <= 64) return text
 return stop("depth")
}
`
const scope = { functionName: "bounded", line: 11, mayThrow: "text.length > 64", ensures: String.raw`text.length <= 64 ==> \result === text` }
const check = async (code: string, signal?: AbortSignal) => verifyTsModuleWithBayleaf(code, { filePath, backend: "native", resolveImports: false, ...(signal ? { signal } : {}) })
const runtime = async (code: string, n: number, raises: boolean) => {
  const dir = mkdtempSync(join(tmpdir(), "sp-exception-replay-"))
  try {
    const name = join(dir, "limits.ts")
    writeFileSync(name, code)
    const loaded = (await import(name)) as { bounded: (text: string) => string }
    const invoke = () => loaded.bounded("a".repeat(n))
    if (raises) expect(invoke).toThrow("Exceeded depth.")
    else expect(invoke()).toBe("a".repeat(n))
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

it("proves the explicit exception domain and preserves both completion paths", async () => {
  const r = await check(source)
  expect(r.status, r.reason).toBe("verified")
  expect(r.verifiedFunctions).toEqual(["bounded"])
  expect(r.receipt).toMatchObject({ status: "verified", engine: "bayleaf", ruleId: "ts-dafny/contract" })
  expect(r.exceptionalCompletions).toEqual([scope])
  expect(r.dfySource).toContain("ensures result.None?")
  expect(r.dfySource).toContain('result := stop("depth")')
  expect(r.dfySource).toContain("ensures (result.Some? || ((|text| > 64) && !((|text| <= 64))))")
  expect(r.dfySource).toContain("ensures (result.Some? ==> ((|text| <= 64) ==> (result.value == text)))")
  await runtime(source, 64, false)
  await runtime(source, 65, true)
})

for (const [name, code, size] of [
  ["inside the guaranteed domain", source.replace("if(text.length <= 64)", "if(text.length < 64)"), 64],
  ["outside a stricter exception permission", source.replace("throw text.length > 64", "throw text.length > 65"), 65],
  ["without an explicit exception permission", source.replace(" //@ may-throw text.length > 64", ""), 65],
  [
    "when permission overlaps the guaranteed domain",
    source.replace("throw text.length > 64", "throw text.length > 0").replace("if(text.length <= 64)", "if(text.length < 64)"),
    64,
  ],
] as const) {
  it("refutes a throw " + name, async () => {
    const r = await check(code)
    expect(r.status, r.reason).toBe("sat")
    expect(r.receipt).toBeUndefined()
    expect(r.verifiedFunctions).toEqual([])
    expect(r.exceptionalCompletions).toBeUndefined()
    expect(r.findings[0]).toMatchObject({
      filePath,
      line: 11,
      functionName: "bounded",
      level: "smt-proved",
      ruleId: "ts/contract-violation",
      message: expect.stringContaining("uncaught throw from stop"),
    })
    expect(r.counterexamples[0]).toMatchObject({ functionName: "bounded", confirmedObligation: true, replayed: true, bindings: `text = "${"a".repeat(size)}"` })
    await runtime(code, size, true)
  })
}

const consumer = String.raw`export function strict(text:string):string {
 //@ ensures \result === text
 const part=bounded(text)
 return part
}`
it("propagates the completion before the caller dereferences it and checks the caller's own domain", async () => {
  const safe = await check(source + consumer.replace("//@ ensures", "//@ requires text.length <= 64\n //@ ensures"))
  expect(safe.status, safe.reason).toBe("verified")
  expect(safe.verifiedFunctions?.toSorted()).toEqual(["bounded", "strict"])
  expect(safe.exceptionalCompletions).toEqual([scope])
  expect(safe.dfySource).toMatch(/var (spCompletion_\d+): Option<string> := bounded\(text\);\s+if !\(\1\.Some\?\) \{\s+result := None;\s+return;\s+\}\s+var part := \1\.value;/)
  const wrong = await check(source + consumer)
  expect(wrong.status, wrong.reason).toBe("sat")
  expect(wrong.verifiedFunctions).toEqual(["bounded"])
  expect(wrong.exceptionalCompletions).toEqual([scope])
  expect(wrong.receipt).toBeUndefined()
  expect(wrong.findings[0]).toMatchObject({ functionName: "strict", line: 17, ruleId: "ts/contract-violation", level: "smt-proved" })
  expect(wrong.counterexamples[0]).toMatchObject({ functionName: "strict", confirmedObligation: true, replayed: true, bindings: `text = "${"a".repeat(65)}"` })
})
it("does not apply exception permission to a wrong normal payload", async () => {
  const bad = await check(source.replace("return text", 'return ""'))
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]).toMatchObject({ functionName: "bounded", ruleId: "ts/contract-violation", level: "smt-proved" })
  expect(bad.counterexamples[0]).toMatchObject({ confirmedObligation: true, replayed: true, functionName: "bounded", bindings: expect.stringContaining('result = ""') })
})
it("rejects result-dependent, nested, missing or multiple postconditions and a vacuous normal domain", async () => {
  for (const code of [
    source.replace("text.length > 64", String.raw`\result.length > 64`),
    source.replace(String.raw`==> \result`, String.raw`==> text.length > 0 ==> \result`),
    source.replace(" //@ ensures " + scope.ensures, ""),
    source.replace(" //@ may-throw", " //@ ensures \\result.length >= 0\n //@ may-throw"),
    source.replace(" //@ may-throw", " //@ requires text.length > 64\n //@ may-throw"),
  ]) {
    const r = await check(code)
    expect(r.status, r.reason).toBe("unknown")
    expect(r.findings[0]).toMatchObject({ functionName: "bounded", severity: "inconclusive" })
    expect(r.receipt).toBeUndefined()
    expect(r.verifiedFunctions).toEqual([])
  }
})
it("never turns a shadowed, replaceable or effectful constructor into a pure throw", async () => {
  for (const code of [
    source.replace("class LimitError", "class Error {}\nclass LimitError"),
    source.replace('this.name = "LimitError"', 'fetch("x")'),
    source.replace("function stop", "LimitError = class extends Error {}\nfunction stop"),
  ]) {
    const r = await check(code)
    expect(r.status, r.reason).toBe("unknown")
    expect(r.findings[0]).toMatchObject({ functionName: "bounded", severity: "inconclusive", message: expect.stringContaining("throwing helper") })
    expect(r.receipt).toBeUndefined()
    expect(r.verifiedCount).toBe(0)
  }
})
it("does not certify an interrupted exceptional completion", async () => {
  const cancelled = await check(source.replaceAll("bounded", "cancelled"), AbortSignal.abort())
  expect(cancelled.status, cancelled.reason).toBe("timeout")
  expect(cancelled.receipt).toBeUndefined()
  expect(cancelled.verifiedCount).toBe(0)
  expect(cancelled.exceptionalCompletions).toBeUndefined()
})

for (const format of ["json", "pretty"] as const) {
  it("reports the verified exception restriction in CLI " + format, () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-exception-cli-"))
    try {
      writeFileSync(join(dir, "text.ts"), source.replaceAll("bounded", "guarded").replaceAll("LimitError", "DepthError"))
      const cli = join(import.meta.dir, "..", "src", "bin", "screenproof.ts")
      const r = spawnSync(process.execPath, [cli, "contracts", "text.ts", "--format", format, "--no-cache"], { cwd: dir, encoding: "utf8", timeout: 25000 })
      expect(r.status, r.stderr).toBe(0)
      if (format === "json") {
        const report = JSON.parse(r.stdout) as ContractsReport
        expect(report.files[0]).toMatchObject({
          status: "verified",
          level: "smt-proved",
          verifiedFunctions: ["guarded"],
          exceptionalCompletions: [{ ...scope, functionName: "guarded" }],
        })
      } else {
        expect(r.stdout).toContain("text.ts [verified]")
        expect(r.stdout).toContain("guarded (line 11) may throw only if (text.length > 64)")
        expect(r.stdout).toContain(scope.ensures)
      }
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
}
