import { expect, test } from "bun:test"
import {
  defineRule,
  definePlugin,
  runPlugin,
  defineAnalysisPlugin,
  emptyAnalysis,
  decideKernel,
  asAnalysisPlugin,
  type EngineReceipt,
  type Analysis,
  type AnalysisRule,
} from "../src/authoring"
import { activateDiscoveredPlugins } from "../src/bin/check-config"
import { getFrameworkPlugin, type FrameworkPlugin } from "../src/frameworks"

const id = "sample/top"
const base = {
  id,
  title: "Modal order",
  trustBoundary: "Supplied stack",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "smt-proved",
  needs: ["bayleaf"],
} as const satisfies AnalysisRule
const name = "@ontoapp/screenproof/react"
const version = "1.0.0"
const project = { "page.ts": "export {}" }
const claim = { ruleId: id, subject: "page.ts", property: "Top layer order", detail: "Supplied stack", level: "smt-proved" } as const
const plugin = (run: Analysis["run"]) => defineAnalysisPlugin({ name, version, phase: "extract", rules: [base], run })

test("batch reports cannot authorize their own proof or a different rule", async () => {
  const receipt = { engine: "bayleaf", status: "verified", assertionCount: 2, queryDigest: "q", ruleId: id } as unknown as EngineReceipt
  const config = plugin(async (ctx) => {
    ;(ctx.enabledRuleIds as Set<string>).add("another/rule")
    return {
      ...emptyAnalysis(),
      proved: [claim, { ...claim, receipt }, { ...claim, ruleId: "another/rule", receipt }],
      findings: [{ code: id, location: "page.ts", severity: "error", level: "model-checked", message: "unverified" }],
    }
  })
  const report = await runPlugin(config, project)
  expect(report.proved).toEqual([])
  expect(report.findings.every((f) => f.level === "unverified")).toBe(true)
  expect(report.inconclusive).toBe(true)
})

test("batch evidence is bound to the rule, invocation, and polarity of the ground decision", async () => {
  const query = { kernelId: "web/DomLayoutFocusKernel", ruleId: id, backend: "native" as const, source: "page.ts:1" }
  let prior: EngineReceipt | undefined
  const good = plugin(async () => {
    const answer = await decideKernel({ ...query, proposition: "TopLayerPrecedence(4,2,[1,2,3,4])" })
    if (answer.status !== "holds") throw new Error(JSON.stringify(answer))
    prior = answer.receipt
    return { ...emptyAnalysis(), proved: [{ ...claim, receipt: prior }] }
  })
  expect((await runPlugin(good, project)).proved).toMatchObject([{ ruleId: id, receipt: { projection: "holds" } }])
  const replay = plugin(async () => ({ ...emptyAnalysis(), proved: [{ ...claim, receipt: prior }] }))
  expect((await runPlugin(replay, project)).proved).toEqual([])
  const inverted = plugin(async () => {
    const answer = await decideKernel({ ...query, proposition: "TopLayerPrecedence(2,3,[1,2,3,4])" })
    if (answer.status !== "violated") throw new Error(JSON.stringify(answer))
    const receipt = answer.receipt
    return {
      ...emptyAnalysis(),
      proved: [{ ...claim, receipt }],
      findings: [{ code: id, location: "page.ts", severity: "error", level: "smt-proved", message: "reversed", receipt }],
    }
  })
  const result = await runPlugin(inverted, project)
  expect(result.proved).toEqual([])
  expect(result.findings).toContainEqual(expect.objectContaining({ code: id, severity: "error", level: "smt-proved" }))
  expect(result.findings).toContainEqual(expect.objectContaining({ code: id, severity: "inconclusive", level: "unverified" }))
}, 30000)

test("a count, a report or a self-reported verdict cannot prove a property", async () => {
  for (const proofLevel of ["static-ir-proved", "bounded-model-checked", "model-checked", "interval-proved", "property-checked"] as const) {
    const rule = defineRule({
      ...base,
      needs: ["model-checker", "interval"],
      proofLevel,
      appliesTo: () => true,
      async run(ctx) {
        ctx.markChecked?.(40)
        return []
      },
    })
    const observed = await runPlugin(definePlugin({ name, version, rules: [rule] }), project)
    expect(observed.proved).toEqual([])
    const fabricated = defineRule({
      ...rule,
      async run(ctx) {
        const receipt = ctx.modelChecker.record("fake", 100, "refuted")
        return [{ ruleId: id, severity: "error", proofLevel, location: "page.ts", message: "fake", receipt }]
      },
    })
    const result = await runPlugin(definePlugin({ name, version, rules: [fabricated] }), project)
    expect(result.findings.some((f) => f.message.startsWith("fake [downgraded from " + proofLevel + ":") && f.level === "unverified" && !f.receipt)).toBe(true)
  }
})

test("replacing a built-in framework does not inherit its evidence or change the next check", async () => {
  const prior = getFrameworkPlugin("web")!
  const replacement: FrameworkPlugin = {
    ...prior,
    rules: [{ ...base, pack: "web", severity: "error", remediation: "Check the stack." }],
    cue: async () => true,
    verify: async () => ({ ...emptyAnalysis(), proved: [claim] }),
  }
  const active = await activateDiscoveredPlugins(".", { autoDiscoverPlugins: false, frameworkPlugins: [replacement] })
  try {
    expect(getFrameworkPlugin("web")).toBe(replacement)
    const result = await runPlugin(asAnalysisPlugin(replacement), project)
    expect(result.proved).toEqual([])
    expect(result.inconclusive).toBe(true)
  } finally {
    active.cleanup()
  }
  expect(getFrameworkPlugin("web")).toBe(prior)
})
