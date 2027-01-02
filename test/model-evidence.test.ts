import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { definePlugin, defineRule, runRules } from "../src/index"
import { corePlugin } from "../src/plugins"
import { verifyEngineReceipt, type VerificationReceipt } from "../src/receipt"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"

const chart = {
  id: "orders",
  initial: "entry",
  nodes: [
    { id: "entry", kind: "atomic", tags: ["visible"] },
    { id: "done", kind: "atomic", isTerminal: true, tags: ["visible"] },
  ],
  transitions: [{ id: "finish", from: "entry", to: "done", kind: "normal", event: "save", actionKey: "save" }],
  properties: [{ kind: "always", id: "visible", tag: "visible" }],
}
const wrong = { ...chart, properties: [{ kind: "always", id: "neverTrue", tag: "notVisible" }] }

const verify = async (entries: Readonly<Record<string, unknown>>, maxStates = 100, covered: string[] = []) =>
  runRules({
    project: {
      rootDir: ".",
      files: Object.keys(entries),
      readFile: (path) => {
        const input = entries[path]
        return typeof input === "string" ? input : JSON.stringify(input)
      },
    },
    target: ".",
    config: { engines: { maxStates } },
    builtInPlugins: [corePlugin],
    coveredSourceRuleIds: new Set(covered),
  })

const cli = (...args: string[]) => spawnSync(process.execPath, [join(import.meta.dir, "../src/bin/screenproof.ts"), ...args], { encoding: "utf8", timeout: 30000 })

describe("explicit model evidence", () => {
  test("a satisfied temporal property is a success, and a failure has a replayable prefix", async () => {
    const valid = await verify({ "a.statechart.json": chart })
    expect(valid.findings).toHaveLength(0)
    expect(valid.proved.map((p) => p.subject)).toContain("core/statechart")
    const invalid = await verify({ "a.statechart.json": chart, "b.statechart.json": wrong }, 100, ["core/statechart"])
    expect(invalid.passed).toBe(false)
    expect(invalid.proved.map((p) => p.subject)).not.toContain("core/statechart")
    expect(invalid.findings[0]?.location).toContain("b.statechart.json:neverTrue")
    expect(JSON.parse(invalid.findings[0]!.counterexample!).path).toEqual(["entry"])
  })

  test("parse failures, shape errors and unknown temporal kinds survive a valid sibling", async () => {
    const inputs = {
      "a.statechart.json": chart,
      "b.statechart.json": "{",
      "c.statechart.json": {},
      "d.statechart.json": { ...chart, properties: [{ kind: "invented", id: "bad" }] },
      "e.protocol.json": { roleA: {} },
      "f.timing.json": { automaton: { clocks: [false] } },
      "g.focus.json": { nodes: [null], edges: [] },
      "h.layout.json": { boxes: [{ id: "broken" }] },
      "i.statechart.json": { ...chart, nodes: [null] },
    }
    const result = await verify(inputs)
    expect(result.proved).toHaveLength(0)
    expect(result.findings.map((f) => f.location).sort()).toEqual(Object.keys(inputs).slice(1))
    expect(result.findings.every((f) => f.level === "unverified" && f.severity === "error")).toBe(true)
  })

  test("caps on products are inconclusive in every receipt", async () => {
    const role = (direction: string) => ({
      name: direction,
      initial: "s",
      states: ["s", "t"],
      terminalStates: ["t"],
      steps: [{ direction, message: "m", from: "s", to: "t" }],
    })
    const inputs = {
      "flow.statechart.json": chart,
      "flow.plasticity.json": { surfaceA: chart, surfaceB: { ...chart, id: "mobile" } },
      "flow.protocol.json": { roleA: role("send"), roleB: role("recv") },
    }
    const capped = await verify(inputs, 1)
    expect(capped.inconclusive).toBe(true)
    expect(capped.proved).toHaveLength(0)
    expect([...new Set(capped.findings.filter((f) => f.severity === "inconclusive").map((f) => f.code))].sort()).toEqual([
      "core/plasticity",
      "core/session-types",
      "core/statechart",
    ])
    const complete = await verify(inputs, 10)
    expect(complete.findings).toEqual([])
    expect(complete.proved).toHaveLength(3)
  })

  test("same action alphabet with different ordering still refutes plasticity", async () => {
    const web = {
      ...chart,
      nodes: [...chart.nodes, { id: "extra", kind: "atomic" }],
      transitions: [
        { ...chart.transitions[0], to: "extra" },
        { ...chart.transitions[0], id: "close", from: "extra", actionKey: "close" },
      ],
    }
    const mobile = { ...web, id: "phone", transitions: web.transitions.map((t, i) => ({ ...t, actionKey: i === 0 ? "close" : "save" })) }
    const bad = await verify({ "flow.plasticity.json": { surfaceA: web, surfaceB: mobile } })
    expect(bad.passed).toBe(false)
    expect(bad.findings[0]?.code).toBe("core/plasticity")
    expect(JSON.parse(bad.findings[0]!.counterexample!).steps[0].label).toBe("save")
  })

  test("a rule cannot turn a timeout or a satisfying counterexample into an empty successful run", async () => {
    const plugin = definePlugin({
      name: "probe",
      version: "1",
      rules: [
        defineRule({
          id: "probe/lower-bound",
          title: "Lower bound",
          trustBoundary: "real numbers",
          category: "correctness",
          preset: "recommended",
          defaultSeverity: "error",
          proofLevel: "smt-proved",
          needs: ["smt"],
          appliesTo: () => true,
          run: async (ctx) => {
            await ctx.smt.check("(declare-const y Real) (assert (>= y 0)) (assert (< y 0)) (check-sat)")
            await ctx.smt.check("(declare-const x Real) (assert (< x 0)) (check-sat)")
            return []
          },
        }),
      ],
    })
    for (const status of ["timeout", "sat"] as const) {
      const receipt = await runRules({
        target: ".",
        project: { rootDir: ".", files: [], readFile: () => undefined },
        config: {},
        builtInPlugins: [plugin],
        providers: { smtCheck: async (query) => ({ status: query.includes("declare-const x") ? status : "unsat" }) },
      })
      expect(receipt.proved).toHaveLength(0)
      expect(receipt.findings[0]?.severity).toBe(status === "sat" ? "error" : "inconclusive")
      expect(receipt.inconclusive).toBe(status === "timeout")
      expect(receipt.passed).toBe(status !== "sat")
    }
  })

  test("source evidence belongs only to the checked graph, even with a broken sibling", async () => {
    const source = (end: string) => `export const flow = createMachine({id:"save",initial:"edit",states:{edit:{on:{SAVE:"done"}},done:{${end}}}})`
    const inputs = new Map([
      ["valid.ts", source('type:"final"')],
      ["broken.ts", source("")],
    ])
    const check = async (maxStates: number) =>
      runAutoExtractAudit({ project: { rootDir: ".", files: [...inputs.keys()], readFile: (path) => inputs.get(path) }, enabledRuleIds: new Set(["core/statechart"]), maxStates })
    const full = await check(10)
    expect(full.findings).toContainEqual(expect.objectContaining({ code: "core/statechart", location: "broken.ts:1", severity: "error" }))
    expect(full.proved.map((p) => p.file)).toEqual(["valid.ts"])
    expect(verifyEngineReceipt(full.proved[0]?.receipt, "core/statechart", ["model-checker"])).toMatchObject({ ok: true, meta: { assertionCount: 2, status: "checked" } })
    const capped = await check(1)
    expect(capped.proved).toEqual([])
    expect(capped.findings).toContainEqual(expect.objectContaining({ code: "core/statechart", location: "valid.ts:1", severity: "inconclusive" }))
  })
  test("the CLI checks explicit properties alongside a valid source-extracted statechart", () => {
    const dir = mkdtempSync(join(tmpdir(), "screenproof-explicit-model-"))
    try {
      writeFileSync(
        join(dir, "good.ts"),
        'export const flow = createMachine({ id: "fetch", initial: "idle", states: { idle: { on: { START: "done" } }, done: { type: "final" } } })'
      )
      const file = join(dir, "bad.statechart.json")
      writeFileSync(file, JSON.stringify(wrong))
      const check = cli("check", dir, "--no-cache", "--json", "--strict", "--rule", "core/statechart")
      expect(check.status).toBe(1)
      const result = JSON.parse(check.stdout) as VerificationReceipt
      expect(result.findings.some((f) => f.location.includes("bad.statechart.json:neverTrue"))).toBe(true)
      expect(result.proved).toEqual([
        expect.objectContaining({
          subject: "statechart:fetch (good.ts:1)",
          ruleId: "core/statechart",
          file: "good.ts",
          line: 1,
          property: expect.stringContaining("Auto-extracted"),
          level: "model-checked",
          receipt: expect.objectContaining({ engine: "model-checker", ruleId: "core/statechart", status: "checked", assertionCount: 2 }),
        }),
      ])
      const standalone = cli("statechart", file, "--json")
      expect(standalone.status).toBe(1)
      expect(JSON.parse(standalone.stdout).temporal.checkedCount).toBe(1)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  }, 60000)
})
