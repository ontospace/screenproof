import { describe, expect, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { loadScreenproofConfig } from "../src/config/load"
import { defineConfig, definePlugin, defineRule, presets, runRules, validateRuleOptions } from "../src/index"
import { verifyEngineReceipt, type EngineReceipt } from "../src/receipt"

describe("plugin kernel and EngineReceipt anti-spoofing", () => {
  test("zero-config recommended runs correctness rules and skips policy rules", async () => {
    const ran: string[] = []
    const plugin = definePlugin({
      name: "test-pack",
      version: "1.0.0",
      rules: [
        defineRule({
          id: "core/ok",
          title: "Core correctness check",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "model-checked",
          trustBoundary: "finite model",
          needs: ["model-checker"],
          appliesTo: () => true,
          run: async (ctx) => {
            ran.push("core/ok")
            ctx.check.explore({ initial: 0, next: (state: number) => [{ event: "tick", state: 1 - state }], invariant: (n: number) => n >= 0 && n < 2 })
            return []
          },
        }),
        defineRule({
          id: "a11y/policy",
          title: "Policy check",
          category: "policy",
          preset: "a11yStrict",
          defaultSeverity: "error",
          proofLevel: "interval-proved",
          trustBoundary: "palette",
          needs: [],
          appliesTo: () => true,
          run: async () => {
            ran.push("a11y/policy")
            return []
          },
        }),
      ],
    })
    const receipt = await runRules({
      target: "app",
      project: { rootDir: ".", files: [], readFile: () => undefined },
      config: defineConfig({ extends: [presets.recommended] }),
      builtInPlugins: [plugin],
    })
    expect(ran).toEqual(["core/ok"])
    expect(receipt.passed).toBe(true)
    expect(receipt.proved.map((p) => p.subject)).toEqual(["core/ok"])
  })

  test("forged EngineReceipt downgrades smt-proved claim and records trustBoundary", async () => {
    const forged = { ruleId: "custom/spoof", engine: "smt", status: "unsat", queryDigest: "sp1-00000000", assertionCount: 5 } as unknown as EngineReceipt
    expect(verifyEngineReceipt(forged, "custom/spoof", ["smt"]).ok).toBe(false)

    const plugin = definePlugin({
      name: "spoof-pack",
      version: "1.0.0",
      rules: [
        defineRule({
          id: "custom/spoof",
          title: "Spoof rule",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "smt-proved",
          trustBoundary: "solver",
          needs: [],
          appliesTo: () => true,
          run: async () => [
            {
              ruleId: "custom/spoof",
              severity: "error",
              location: "a.ts:1",
              message: "claimed smt-proved",
              proofLevel: "smt-proved",
              receipt: forged,
            },
          ],
        }),
      ],
    })
    const receipt = await runRules({
      target: "app",
      project: { rootDir: ".", files: [], readFile: () => undefined },
      config: {},
      builtInPlugins: [plugin],
    })
    expect(receipt.passed).toBe(false)
    expect(receipt.findings[0]?.level).toBe("unverified")
    expect(receipt.trustBoundary.some((t) => t.reason.includes("forged"))).toBe(true)
  })

  test("an unsat proof cannot serve as a counterexample", async () => {
    const plugin = definePlugin({
      name: "real-pack",
      version: "1.0.0",
      rules: [
        defineRule({
          id: "core/real-smt",
          title: "Real SMT rule",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "smt-proved",
          trustBoundary: "QF_LRA",
          needs: ["smt"],
          appliesTo: () => true,
          run: async (ctx) => {
            const res = await ctx.smt.check("(declare-const x Int) (assert (> x 0)) (assert (< x 1)) (check-sat)")
            if (!res.receipt) return []
            return [
              {
                ruleId: "core/real-smt",
                severity: "warn",
                location: "layout.ts:1",
                message: "verified warning",
                proofLevel: "smt-proved",
                receipt: res.receipt,
              },
            ]
          },
        }),
      ],
    })
    const receipt = await runRules({
      target: "app",
      project: { rootDir: ".", files: [], readFile: () => undefined },
      config: {},
      builtInPlugins: [plugin],
      providers: {
        smtCheck: async () => ({ status: "unsat" }),
      },
    })
    expect(receipt.passed).toBe(true)
    expect(receipt.findings[0]?.level).toBe("unverified")
    expect(receipt.trustBoundary[0]?.reason).toContain("refutation")
  })

  test("sat receipt backs smt-proved violation without downgrade and never backs a passing claim", async () => {
    const satFindingPlugin = definePlugin({
      name: "sat-pack",
      version: "1.0.0",
      rules: [
        defineRule({
          id: "custom/retry-floor-positive",
          title: "Retry floor positive",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "smt-proved",
          trustBoundary: "QF_LIA",
          needs: ["smt"],
          appliesTo: () => true,
          run: async (ctx) => {
            const res = await ctx.smt.check("(declare-const base Int) (assert (= base (- 5))) (assert (not (> base 0))) (check-sat)")
            if (res.status !== "sat") return []
            return [
              {
                ruleId: ctx.ruleId,
                severity: "error",
                location: "retry.ts:2",
                message: "Retry baseMs=-5 violates strictly positive backoff.",
                proofLevel: "smt-proved",
                ...(res.receipt ? { receipt: res.receipt } : {}),
              },
            ]
          },
        }),
      ],
    })
    const satReceipt = await runRules({
      target: "app",
      project: { rootDir: ".", files: [], readFile: () => undefined },
      config: {},
      builtInPlugins: [satFindingPlugin],
      providers: {
        smtCheck: async () => ({ status: "sat", model: "base = -5" }),
      },
    })
    expect(satReceipt.passed).toBe(false)
    expect(satReceipt.findings[0]?.level).toBe("smt-proved")
    expect(satReceipt.findings[0]?.message).not.toContain("downgraded")
    expect(satReceipt.trustBoundary).toHaveLength(0)

    const silentSatPlugin = definePlugin({
      name: "silent-sat-pack",
      version: "1.0.0",
      rules: [
        defineRule({
          id: "custom/silent-sat",
          title: "Silent sat rule",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "smt-proved",
          trustBoundary: "QF_LIA",
          needs: ["smt"],
          appliesTo: () => true,
          run: async (ctx) => {
            await ctx.smt.check("(declare-const x Int) (assert (= x 1)) (check-sat)")
            return []
          },
        }),
      ],
    })
    const silentReceipt = await runRules({
      target: "app",
      project: { rootDir: ".", files: [], readFile: () => undefined },
      config: {},
      builtInPlugins: [silentSatPlugin],
      providers: {
        smtCheck: async () => ({ status: "sat" }),
      },
    })
    expect(silentReceipt.proved).toHaveLength(0)
    expect(silentReceipt.trustBoundary.some((t) => t.surface === "custom/silent-sat")).toBe(true)
  })

  test("zero-dep option schema validator enforces bounds and unknown options", () => {
    const errors = validateRuleOptions(
      { type: "object", properties: { minLc: { type: "number", min: 30, max: 100, required: true } }, additionalProperties: false },
      { minLc: 120, extra: true }
    )
    expect(errors.length).toBe(2)
  })

  test("loadScreenproofConfig loads json and respects noConfig", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-cfg-"))
    try {
      writeFileSync(join(dir, "screenproof.config.json"), JSON.stringify({ extends: ["recommended", "a11yStrict"] }))
      const loaded = await loadScreenproofConfig(dir)
      expect(loaded.config.extends).toEqual(["recommended", "a11yStrict"])
      const skipped = await loadScreenproofConfig(dir, { noConfig: true })
      expect(skipped.path).toBeUndefined()
      expect(skipped.config.extends).toEqual(["recommended"])
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
})
