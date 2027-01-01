import { expect, test } from "bun:test"
import { defineAnalysisPlugin, defineCompilerPlugin, emptyAnalysis, runAnalyses, type Analysis, type AnalysisInput } from "../src/kernel/analysis"
import { verifySources } from "../src/plugins/project-source"
import { objects } from "../src/standard/formal"

const id = "sample/isolation"
const rule = {
  id,
  title: "File check",
  trustBoundary: "Source files",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  needs: ["hir"],
} as const
const input: AnalysisInput = {
  project: { rootDir: "/project", files: ["one.ts", "bad.ts", "three.ts"], readFile: () => "export const x = 0" },
  enabledRuleIds: new Set([id]),
}
const definition = (run: Analysis["run"]) => ({ name: "sample", version: "1", phase: "source" as const, rules: [rule], run })
const finding = (location: string) => ({ code: id, location, level: "unverified" as const, severity: "warning" as const, message: "visited" })

test("a failing file preserves its neighbors and cannot publish partial evidence", async () => {
  const report = await verifySources(input, id, async (file, batch) => {
    batch.findings.push(finding(file.path))
    if (file.path === "bad.ts") {
      batch.proved.push({ subject: id, property: "did not finish", level: "unverified", detail: "pending" })
      throw new Error("visitor failed")
    }
  })
  expect(report.findings.map((f) => [f.location, f.severity])).toEqual([
    ["one.ts", "warning"],
    ["bad.ts", "inconclusive"],
    ["three.ts", "warning"],
  ])
  expect(report.findings[1]?.message).toContain("bad.ts")
  expect(report.findings[1]?.meta?.analysisFailure).toBeTrue()
  expect(report.proved).toEqual([])
})

test("the compiler recovers the failing root without removing dependencies from the project", async () => {
  const plugin = defineCompilerPlugin(
    definition(async (req) => {
      const targets = req.onlyFiles ?? new Set(req.project.files)
      if (targets.has("bad.ts")) throw new TypeError("failed conversion")
      expect(req.project).toBe(input.project)
      return { ...emptyAnalysis(), findings: Array.from(targets, finding) }
    })
  )
  const r = await runAnalyses(plugin.rules, input)
  expect(r.findings.map((f) => [f.location, f.severity])).toEqual([
    ["one.ts", "warning"],
    ["bad.ts", "inconclusive"],
    ["three.ts", "warning"],
  ])
  expect(r.findings[1]?.message).toContain("failed conversion")
  expect(r.proved).toEqual([])
})

test("cross-file failures remain inconclusive even when every smaller group finishes", async () => {
  const plugin = defineCompilerPlugin(
    definition(async (req) => {
      if (!req.onlyFiles) throw new Error("combined pass")
      return emptyAnalysis()
    })
  )
  const r = await runAnalyses(plugin.rules, input)
  expect(r.findings).toMatchObject([{ code: id, severity: "inconclusive", location: "/project" }])
})

test("user code is never retried when reporting a failed plugin", async () => {
  let calls = 0
  const plugin = defineAnalysisPlugin(
    definition(async () => {
      calls++
      throw new Error("user plugin")
    })
  )
  const r = await runAnalyses(plugin.rules, input)
  expect(calls).toBe(1)
  expect(r.findings).toMatchObject([{ code: id, severity: "inconclusive", level: "unverified" }])
})

test("built-in method names in conditions cannot call inherited registry values", async () => {
  const project = { ...input.project, files: ["utils.ts"], readFile: () => `export function valid(v:object){if (!v.hasOwnProperty("name")) return false;return true}` }
  const r = await runAnalyses(objects.rules, { project, enabledRuleIds: new Set(objects.rules.map((rule) => rule.id)), skipSmt: true })
  expect(r.findings).toEqual([])
})
