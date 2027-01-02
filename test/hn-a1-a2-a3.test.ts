import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { definePlugin, defineRule, runRules } from "../src/index"
import { buildMachineProofCacheKey, parseProveJsonResult, verifyMachineFile, verifyProject } from "../src/verify/runner"

const ROOT = resolve(import.meta.dir, "..")
const SRC_CLI = join(ROOT, "src/bin/screenproof.ts")
const BILLING_EXAMPLE = join(ROOT, "examples/typescript/BillingProration.ts")
const tempDirs: string[] = []

const makeTempDir = (prefix: string): string => {
  const dir = mkdtempSync(join(tmpdir(), prefix))
  tempDirs.push(dir)
  return dir
}

const runSrcCli = (args: readonly string[], timeout = 30_000) => {
  const res = spawnSync(process.execPath, [SRC_CLI, ...args], { cwd: ROOT, encoding: "utf8", timeout })
  return { status: res.status ?? -1, stdout: res.stdout ?? "", stderr: res.stderr ?? "" }
}

afterEach(() => {
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

describe("HN A1: verifyMachineFile and verifyProject", () => {
  test("rejects plain non-machine modules instead of certifying smt-proved", async () => {
    const dir = makeTempDir("sp-a1-plain-")
    const plain = join(dir, "plain.ts")
    writeFileSync(plain, "export const answer = 42\n", "utf8")

    const res = verifyMachineFile(plain, { skipSmt: false })
    expect(res.ok).toBe(false)
    expect(res.inconclusive).toBe(true)
    expect(res.level).toBe("unverified")

    const proj = await verifyProject({ dir, machines: ["plain.ts"], strict: true, noCache: true })
    expect(proj.receipt.passed).toBe(false)
    expect(proj.inconclusive).toBe(true)
    expect(proj.receipt.proved.some((p) => p.subject === "plain.ts")).toBe(false)
    expect(proj.receipt.findings.some((f) => f.location === "plain.ts")).toBe(true)
  })

  test("rejects unsupported machine and refuted machine (bad.ts) without smt-proved claim", async () => {
    const dir = makeTempDir("sp-a1-bad-")
    const counter = join(dir, "bad.ts")
    writeFileSync(
      counter,
      [
        "type State = { readonly count: number }",
        'type Msg = { readonly kind: "inc" }',
        "export const init = (): State => ({ count: 0 })",
        "export const update = (state: State, msg: Msg): { readonly state: State } => ({ state: { count: state.count + 1 } })",
        "export const invariant = (s: State): boolean => s.count < 1",
        "",
      ].join("\n"),
      "utf8"
    )

    const counterRes = verifyMachineFile(counter, { skipSmt: false })
    expect(counterRes.ok).toBe(false)
    expect(counterRes.inconclusive).toBe(false)
    expect(counterRes.reason).toContain('Invariant violated after message "inc"')
    expect(counterRes.level).toBe("unverified")

    const counterProj = await verifyProject({ dir, machines: ["bad.ts"], strict: true, noCache: true })
    expect(counterProj.receipt.passed).toBe(false)
    expect(counterProj.inconclusive).toBe(false)
    expect(counterProj.receipt.findings.some((f) => f.code === "machine-verification")).toBe(true)
    expect(counterProj.receipt.proved.some((p) => p.subject === "bad.ts")).toBe(false)

    // A random update has no deterministic transition in the flat machine subset.
    const unsupported = join(dir, "random.ts")
    writeFileSync(unsupported, readFileSync(counter, "utf8").replace("state.count + 1", "Math.random()"), "utf8")
    expect(verifyMachineFile(unsupported, { skipSmt: false })).toMatchObject({ ok: false, inconclusive: true, level: "unverified", reason: expect.stringContaining("Math.random") })
    const partial = await verifyProject({ dir, machines: ["random.ts"], strict: true, noCache: true })
    expect(partial.inconclusive).toBe(true)
    expect(partial.receipt.proved.some((p) => p.subject === "random.ts")).toBe(false)

    const refuted = join(dir, "refuted.ts")
    writeFileSync(
      refuted,
      [
        "export const init = (): { readonly count: number } => ({ count: 0 })",
        "export const update = (state: { readonly count: number }, _msg: number): { readonly state: { readonly count: number } } => ({ state: { count: state.count + 1 } })",
        "export const invariant = (s: { readonly count: number }): boolean => s.count < 1",
        "",
      ].join("\n"),
      "utf8"
    )
    const refutedProj = await verifyProject({ dir, machines: ["refuted.ts"], strict: true, noCache: true })
    expect(refutedProj.receipt.passed).toBe(false)
    expect(refutedProj.receipt.proved.some((p) => p.subject === "refuted.ts")).toBe(false)
    expect(refutedProj.receipt.findings.some((f) => f.location === "refuted.ts")).toBe(true)
  }, 30_000)

  test("skipSmt never invents runtime-monitored or ok:true and reports inconclusive under strict", async () => {
    const dir = makeTempDir("sp-a1-skip-")
    const counterPath = join(dir, "counter.ts")
    writeFileSync(
      counterPath,
      [
        "export const init = () => ({ count: 0 })",
        "export const update = (s: { count: number }) => ({ state: { count: s.count + 1 } })",
        "export const invariant = (s: { count: number }) => s.count >= 0",
        "",
      ].join("\n"),
      "utf8"
    )
    const badPath = join(dir, "bad.ts")
    writeFileSync(
      badPath,
      [
        "type State = { readonly count: number }",
        'type Msg = { readonly kind: "inc" }',
        "export const init = (): State => ({ count: 0 })",
        "export const update = (state: State, msg: Msg): { readonly state: State } => ({ state: { count: state.count + 1 } })",
        "export const invariant = (s: State): boolean => s.count < 1",
        "",
      ].join("\n"),
      "utf8"
    )

    for (const target of [counterPath, badPath]) {
      const m = verifyMachineFile(target, { skipSmt: true })
      expect(m.level).toBe("unverified")
      expect(m.ok).toBe(false)
      expect(m.inconclusive).toBe(true)
    }

    const strictProj = await verifyProject({ dir, machines: ["bad.ts"], skipSmt: true, strict: true, noCache: true })
    expect(strictProj.receipt.passed).toBe(false)
    expect(strictProj.inconclusive).toBe(true)
    expect(strictProj.receipt.inconclusive).toBe(true)
    expect(strictProj.receipt.proved.some((p) => p.subject === "bad.ts")).toBe(false)
    expect(strictProj.receipt.trustBoundary.some((t) => t.surface === "machine:bad.ts")).toBe(true)
    expect(strictProj.receipt.findings.some((f) => f.location === "bad.ts" && f.severity === "inconclusive" && f.code === "smt-inconclusive")).toBe(true)

    const laxProj = await verifyProject({ dir, machines: ["counter.ts"], skipSmt: true, noCache: true })
    expect(laxProj.receipt.passed).toBe(true)
    expect(laxProj.inconclusive).toBe(true)
    expect(laxProj.receipt.inconclusive).toBe(true)
    expect(laxProj.receipt.proved.some((p) => p.subject === "counter.ts")).toBe(false)
    expect(laxProj.receipt.trustBoundary.some((t) => t.surface === "machine:counter.ts")).toBe(true)
    expect(laxProj.receipt.findings.some((f) => f.location === "counter.ts" && f.severity === "inconclusive")).toBe(true)
  })

  test("missing explicit machine fails verifyProject instead of passing or throwing", async () => {
    const dir = makeTempDir("sp-a1-missing-")
    const proj = await verifyProject({ dir, machines: ["does-not-exist.ts"], strict: true, noCache: true })
    expect(proj.receipt.passed).toBe(false)
    expect(proj.inconclusive).toBe(true)
    expect(proj.receipt.findings.some((f) => f.location === "does-not-exist.ts")).toBe(true)
  })

  test("parseProveJsonResult strictly requires matching smt-proved claim and zero inconclusive/error findings", () => {
    const modPath = "/tmp/example/counter.ts"
    expect(parseProveJsonResult("not json", "", 0, modPath).status).toBe("inconclusive")
    expect(parseProveJsonResult(JSON.stringify({ passed: true, inconclusive: true, proved: [], findings: [] }), "", 0, modPath).status).toBe("inconclusive")
    expect(parseProveJsonResult(JSON.stringify({ passed: true, inconclusive: false, proved: [], findings: [] }), "", 0, modPath).status).toBe("inconclusive")
    expect(
      parseProveJsonResult(
        JSON.stringify({ passed: true, inconclusive: false, proved: [{ subject: "/tmp/other.ts", level: "smt-proved", detail: "ok" }], findings: [] }),
        "",
        0,
        modPath
      ).status
    ).toBe("inconclusive")
    expect(
      parseProveJsonResult(
        JSON.stringify({
          passed: true,
          inconclusive: false,
          proved: [{ subject: modPath, level: "smt-proved", detail: "ok" }],
          findings: [{ severity: "inconclusive", code: "prove/timeout", message: "timed out" }],
        }),
        "",
        0,
        modPath
      ).status
    ).toBe("inconclusive")
    expect(
      parseProveJsonResult(JSON.stringify({ passed: true, inconclusive: false, proved: [{ subject: modPath, level: "smt-proved", detail: "ok" }], findings: [] }), "", 0, modPath)
    ).toEqual({
      status: "proved",
      detail: "ok",
      cacheable: true,
    })
    expect(parseProveJsonResult("", "", null, modPath, undefined, "SIGTERM").status).toBe("inconclusive")
  })

  test("cache key changes when screenproof, cli, bayleaf, or tool version changes", () => {
    const base = { screenproofVersion: "2.2.0", cliVersion: "cli-a", bayleafVersion: "0.9.0", toolVersion: "z3-4.13", source: "export const init = () => ({})" }
    const kBase = buildMachineProofCacheKey(base)
    expect(buildMachineProofCacheKey({ ...base, screenproofVersion: "2.3.0" })).not.toBe(kBase)
    expect(buildMachineProofCacheKey({ ...base, cliVersion: "cli-b" })).not.toBe(kBase)
    expect(buildMachineProofCacheKey({ ...base, bayleafVersion: "0.9.1" })).not.toBe(kBase)
    expect(buildMachineProofCacheKey({ ...base, toolVersion: "z3-4.14" })).not.toBe(kBase)
    expect(buildMachineProofCacheKey({ ...base, source: "export const init = () => ({ a: 1 })" })).not.toBe(kBase)
  })
})

describe("HN A2: runRules per-rule obligation accounting", () => {
  test("mixed unsat plus timeout/unknown/sat/unavailable never records a blanket proved claim", async () => {
    const statuses = ["timeout", "unknown", "sat", "unavailable", "unsat"] as const
    const rules = statuses.map((status) =>
      defineRule({
        id: `probe/${status}`,
        title: "all allocations succeed",
        category: "correctness",
        preset: "recommended",
        defaultSeverity: "error",
        proofLevel: "smt-proved",
        trustBoundary: "solver",
        needs: ["smt"],
        appliesTo: () => true,
        run: async (ctx) => {
          await ctx.smt.check("(declare-const x Int) (assert (> x 0)) (assert (<= x 0))\n(check-sat)")
          await ctx.smt.check(`(declare-const y Int) (assert (> y 1)) (assert (<= y ${status === "sat" ? 3 : 1}))\n(check-sat)\n;${status}`)
          return []
        },
      })
    )
    const receipt = await runRules({
      target: "x",
      config: {},
      project: { rootDir: ".", files: ["a.ts"], readFile: () => "" },
      builtInPlugins: [definePlugin({ name: "probe", version: "1.0.0", rules })],
      providers: {
        smtCheck: async (s) => ({ status: (s.split(";")[1] || "unsat") as "unsat" | "sat" | "unknown" | "timeout" | "unavailable" }),
      },
    })
    expect(receipt.proved.map((p) => p.subject)).toEqual(["probe/unsat"])
    for (const status of ["timeout", "unknown", "sat", "unavailable"] as const) {
      const tb = receipt.trustBoundary.find((t) => t.surface === `probe/${status}`)
      expect(tb).toBeDefined()
      expect(tb?.reason).toContain("1/2 obligations verified; 1 incomplete")
      expect(tb?.reason).toContain(status)
    }
  })

  test("mixed interval/model-checker/bayleaf obligations block blanket proved claim", async () => {
    const mixed = definePlugin({
      name: "mixed-engines",
      version: "1.0.0",
      rules: [
        defineRule({
          id: "probe/interval-mixed",
          title: "interval check",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "interval-proved",
          trustBoundary: "interval",
          needs: ["interval"],
          appliesTo: () => true,
          run: async (ctx) => {
            for (const max of [1, 2]) {
              ctx.check.linear({
                name: "range",
                logic: "QF_LRA",
                variables: [{ name: "x", min: 0, max }],
                constraints: [],
                property: { id: "xlimit", lhs: { kind: "var", name: "x" }, op: "<=", rhs: { kind: "const", value: 1 } },
              })
            }
            return []
          },
        }),
        defineRule({
          id: "probe/mc-mixed",
          title: "model check",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "model-checked",
          trustBoundary: "mc",
          needs: ["model-checker"],
          appliesTo: () => true,
          run: async (ctx) => {
            for (const end of [1, 3]) ctx.check.explore({ initial: 0, next: (s: number) => [{ event: "next", state: Math.min(s + 1, end) }], invariant: (s: number) => s <= 3 })
            return []
          },
        }),
        defineRule({
          id: "probe/bayleaf-mixed",
          title: "bayleaf check",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "smt-proved",
          trustBoundary: "bayleaf",
          needs: ["bayleaf"],
          appliesTo: () => true,
          run: async (ctx) => {
            await ctx.bayleaf.prove("lemma Ok(n:int) requires n > 0 ensures n >= 1 {}")
            await ctx.bayleaf.prove("lemma Timeout(n:int) requires n > 0 ensures n >= 1 {} // timeout")
            return []
          },
        }),
      ],
    })
    const receipt = await runRules({
      target: "y",
      config: { engines: { maxStates: 2 } },
      project: { rootDir: ".", files: ["a.ts"], readFile: () => "" },
      builtInPlugins: [mixed],
      providers: {
        bayleafProve: async (dfy) => ({ status: dfy.includes("timeout") ? "timeout" : "verified" }),
      },
    })
    expect(receipt.proved).toEqual([])
    expect(receipt.trustBoundary.find((t) => t.surface === "probe/interval-mixed")?.reason).toContain("1/2 obligations verified; 1 incomplete (failed)")
    expect(receipt.trustBoundary.find((t) => t.surface === "probe/mc-mixed")?.reason).toContain("1/2 obligations verified; 1 incomplete (inconclusive)")
    expect(receipt.trustBoundary.find((t) => t.surface === "probe/bayleaf-mixed")?.reason).toContain("1/2 obligations verified; 1 incomplete (timeout)")
  })
})

describe("HN A3: --rule validation and proved/finding scoping", () => {
  test("unknown --rule fails non-zero with clear error under --json and plain output", () => {
    const jsonRes = runSrcCli(["check", BILLING_EXAMPLE, "--rule", "totally-unknown/missing", "--strict", "--json"])
    expect(jsonRes.status).toBe(2)
    const parsed = JSON.parse(jsonRes.stdout) as { ok?: boolean; error?: string }
    expect(parsed.ok).toBe(false)
    expect(parsed.error).toContain("totally-unknown/missing")

    const plainRes = runSrcCli(["check", BILLING_EXAMPLE, "--rule", "totally-unknown/missing"])
    expect(plainRes.status).toBe(2)
    expect(plainRes.stderr).toContain("totally-unknown/missing")
  }, 30_000)

  test("--rule ts/div-by-zero scopes both findings and proved claims without leaking bounds proofs", () => {
    const res = runSrcCli(["check", BILLING_EXAMPLE, "--rule", "ts/div-by-zero", "--json"])
    expect(res.status).toBe(1)
    const parsed = JSON.parse(res.stdout) as {
      passed: boolean
      findings: { code: string }[]
      proved: { subject: string; property: string }[]
      trustBoundary: { surface: string }[]
    }
    expect(parsed.passed).toBe(false)
    expect(parsed.findings.length).toBeGreaterThan(0)
    expect(parsed.findings.every((f) => f.code === "ts/div-by-zero")).toBe(true)
    expect(parsed.proved.some((p) => p.property.includes("ts/bounds-out-of-range"))).toBe(false)
    expect(parsed.proved.some((p) => p.subject === "jsx-audit")).toBe(false)
    expect(parsed.trustBoundary.some((t) => t.surface === "core/postmessage-sandbox")).toBe(false)
  }, 30_000)

  test("--rule ts/bounds-out-of-range retains bounds claim and omits ts/div-by-zero findings", () => {
    const res = runSrcCli(["check", BILLING_EXAMPLE, "--rule", "ts/bounds-out-of-range", "--json"])
    expect(res.status).toBe(1)
    const parsed = JSON.parse(res.stdout) as {
      findings: { code: string }[]
      proved: { subject: string; property: string }[]
    }
    expect(parsed.findings.every((f) => f.code === "ts/bounds-out-of-range")).toBe(true)
    expect(parsed.proved.some((p) => p.property.includes("ts/bounds-out-of-range"))).toBe(true)
    expect(parsed.proved.some((p) => p.subject === "jsx-audit")).toBe(false)
  }, 30_000)
})
