import { describe, expect, test } from "bun:test"
import { mkdtempSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { spawnSync } from "node:child_process"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { loadTypeScript } from "../src/verify/ast-utils"
import { getOrCreateDataflowProgram } from "../src/verify/ts-dataflow"
import { runSourceBatch } from "../src/kernel/source-batch"
import { runAnalyses } from "../src/kernel/analysis"
import { makeReactPlugin } from "../src/plugins/react-source"
import { runJs, jsRules } from "../src/frameworks/web/js"
import { runFetch, fetchRules } from "../src/frameworks/web/fetch"
import { lowerProject as lowerStorage } from "../src/frameworks/web/storage/source"
import { lowerProject as lowerLoop } from "../src/frameworks/web/loop/source"
import { lowerProject as lowerDom } from "../src/frameworks/web/dom/source"
import { domRules } from "../src/frameworks/web/dom"

const ROOT = resolve(import.meta.dir, "..")
const bayleaf = findBayleafBinary()
const describeBayleaf = bayleaf !== undefined ? describe : describe.skip

describeBayleaf("Dafny kernels emit zero Z3 pattern warnings on cold HOME", () => {
  test.each([
    ["solid/SignalsKernel.dfy", "57 verified, 0 errors"],
    ["db/TransactionKernel.dfy", "59 verified, 0 errors"],
  ])("%s verifies cleanly with empty stderr", (rel, expectedSummary) => {
    const fakeHome = mkdtempSync(join(tmpdir(), "screenproof-cold-home-"))
    try {
      const res = spawnSync(bayleaf!, ["verify", resolve(ROOT, "specs/frameworks", rel)], {
        env: { ...process.env, HOME: fakeHome },
        encoding: "utf8",
      })
      expect(res.status).toBe(0)
      expect(res.stdout).toContain(expectedSummary)
      expect(res.stderr).not.toContain("'if' cannot be used in patterns")
      expect(res.stderr.trim()).toBe("")
    } finally {
      rmSync(fakeHome, { recursive: true, force: true })
    }
  })
})

describe("react-source suppresses detached proved claims when async-unmount-race is incomplete", () => {
  const code = `import { useState, useEffect } from "react"
export function Comp() {
  const [n, setN] = useState(0)
  useEffect(() => {
    const h = setTimeout(() => setN(1), 10)
    return () => clearTimeout(h)
  }, [])
  return <div>{n}</div>
}`
  const makeSnapshot = () => ({ rootDir: ".", files: ["Comp.tsx"], readFile: (p: string) => (p === "Comp.tsx" ? code : undefined) })

  test("drops detached proved claims when incomplete=true, preserves trustBoundary", async () => {
    const plugin = makeReactPlugin(
      {
        verifyReactComponent: async () => ({
          ok: true,
          inconclusive: true,
          effectsUsed: [],
          receipts: [],
          component: "Comp",
          findings: [
            {
              component: "Comp",
              code: "async-unmount-race",
              severity: "info",
              fileName: "Comp.tsx",
              line: 5,
              column: 32,
              message: "detached",
              level: "static-ir-proved",
              queue: "detached",
              counterexample: "mount -> unmount -> setN(1)",
            },
          ],
          checked: [{ ruleId: "react/async-unmount-race", count: 1, level: "unverified", incomplete: true, reasons: ["path limit exceeded (160)"] }],
          termination: { status: "inconclusive", reason: "unresolved-cycle", level: "unverified", cycle: [] },
          proofLevel: "unverified",
          trustBoundary: [],
        }),
        verifyReactTree: async () => {
          throw new Error("unexpected tree call")
        },
      },
      true
    )
    const report = await runAnalyses(plugin.rules, { project: makeSnapshot(), enabledRuleIds: new Set(["react/async-unmount-race"]), skipSmt: true })
    expect(report.proved.filter((p) => p.ruleId === "react/async-unmount-race")).toEqual([])
    expect(report.trustBoundary).toContainEqual(
      expect.objectContaining({ surface: "react/async-unmount-race in Comp.tsx", reason: expect.stringContaining("path limit exceeded") })
    )
  })

  test("emits detached proved claim when incomplete=false", async () => {
    const plugin = makeReactPlugin(
      {
        verifyReactComponent: async () => ({
          ok: true,
          inconclusive: false,
          effectsUsed: [],
          receipts: [],
          component: "Comp",
          findings: [
            {
              component: "Comp",
              code: "async-unmount-race",
              severity: "info",
              fileName: "Comp.tsx",
              line: 5,
              column: 32,
              message: "detached",
              level: "static-ir-proved",
              queue: "detached",
              counterexample: "mount -> unmount -> setN(1)",
            },
          ],
          checked: [{ ruleId: "react/async-unmount-race", count: 1, level: "bounded-model-checked", incomplete: false }],
          termination: { status: "proved", reason: "acyclic", level: "static-ir-proved" },
          proofLevel: "bounded-model-checked",
          trustBoundary: [],
        }),
        verifyReactTree: async () => {
          throw new Error("unexpected tree call")
        },
      },
      true
    )
    const report = await runAnalyses(plugin.rules, { project: makeSnapshot(), enabledRuleIds: new Set(["react/async-unmount-race"]), skipSmt: true })
    expect(report.proved.filter((p) => p.ruleId === "react/async-unmount-race" && p.subject === "Comp.tsx:5")).toHaveLength(1)
  })
})

describe("web/* synchronous collection preserves semantics and handles abort cleanly", () => {
  test("storage lowerProject preserves Worker const alias, Atomics shadowing, and idb import", async () => {
    const files = [
      { path: "worker.ts", code: `export const buf = new SharedArrayBuffer(8)` },
      { path: "aliased.ts", code: `const W = Worker\nexport const run = () => new W("./worker.ts")` },
      { path: "shadowed.ts", code: `const Atomics = { add: () => 0 }\nexport const run = () => Atomics.add()` },
      { path: "idb-user.ts", code: `import { openDB } from "idb"\nexport const run = () => openDB("app", 1)` },
    ]
    const ts = (await loadTypeScript())!
    const project = { rootDir: ".", files: files.map((f) => f.path), readFile: (p: string) => files.find((f) => f.path === p)?.code }
    const report = await runSourceBatch({ project, enabledRuleIds: new Set(["web/sab-data-race-tear"]) }, async (batch) => {
      const lowered = await lowerStorage({ ...batch, ts })
      expect(lowered).toBeDefined()
      const aliasedScene = lowered!.scenes.find((s) => s.libraryEntry === "aliased.ts")
      expect(aliasedScene?.paths.has("worker.ts")).toBe(true)
      expect(lowered!.scenes.some((s) => s.libraryEntry === "shadowed.ts")).toBe(false)
      const idbScene = lowered!.scenes.find((s) => s.libraryEntry === "idb-user.ts")
      expect(idbScene?.candidates.some((c) => c.rules.includes("web/idb-tx-autocommit-deadlock"))).toBe(true)
    })
    expect(report.findings).toEqual([])
  })

  test("loop lowerProject distinguishes global setTimeout from shadowed binding and finds JSDoc tag", async () => {
    const files = [
      { path: "real.ts", code: `export const run = () => setTimeout(() => 1, 0)` },
      { path: "shadow.ts", code: `const setTimeout = (fn: () => void) => fn()\nexport const run = () => setTimeout(() => 1)` },
      { path: "tagged.ts", code: `/** @screenproof-no-effects */\nexport const pure = () => 1` },
    ]
    const project = { rootDir: ".", files: files.map((f) => f.path), readFile: (p: string) => files.find((f) => f.path === p)?.code }
    await runSourceBatch({ project, enabledRuleIds: new Set(["web/event-loop-task-race"]) }, async (batch) => {
      const lowered = await lowerLoop(batch)
      expect(lowered.loopScenes.some((s) => s.entry === "real.ts")).toBe(true)
      expect(lowered.loopScenes.some((s) => s.entry === "shadow.ts")).toBe(false)
      expect(lowered.loopScenes.some((s) => s.entry === "tagged.ts")).toBe(true)
    })
  })

  test("fetch lowerProject handles shadowed global and avoids unrelated files", async () => {
    const files = [
      { path: "plain.ts", code: `export const add = (a: number, b: number) => a + b` },
      { path: "shadow.ts", code: `const window = { custom: 1 }\nexport const read = () => window.custom` },
      { path: "real.ts", code: `export const load = () => fetch("https://example.com")` },
    ]
    const project = { rootDir: ".", files: files.map((f) => f.path), readFile: (p: string) => files.find((f) => f.path === p)?.code }
    const report = await runSourceBatch({ project, enabledRuleIds: new Set(fetchRules.map((r) => r.id)), skipSmt: true }, async (batch) => {
      await runFetch(batch)
    })
    expect(report.findings.some((f) => f.location.startsWith("plain.ts:"))).toBe(false)
    expect(report.findings.some((f) => f.location.startsWith("shadow.ts:"))).toBe(false)
    expect(report.findings.some((f) => f.location.startsWith("real.ts:"))).toBe(true)
  })

  test("dom lowerProject reuses shared program across repeated calls on the same batch inputs", async () => {
    const files = [{ path: "app.tsx", code: `export const App = () => <div className="x">hi</div>` }]
    const project = { rootDir: ".", files: files.map((f) => f.path), readFile: (p: string) => files.find((f) => f.path === p)?.code }
    await runSourceBatch({ project, enabledRuleIds: new Set(domRules.map((r) => r.id)) }, async (batch) => {
      const first = await lowerDom(batch)
      const second = await lowerDom(batch)
      expect(second.program).toBe(first.program)
      expect(second.sources).toBe(first.sources)
    })
  })

  test("js exploreSources deduplicates cancellation findings per rule and file when aborted", async () => {
    const code = Array.from({ length: 12 }, (_, i) => `export const f${i} = (x: number) => x + ${i}`).join("\n")
    const project = { rootDir: ".", files: ["math.ts"], readFile: () => code }
    const ac = new AbortController()
    ac.abort()
    const report = await runSourceBatch({ project, enabledRuleIds: new Set(jsRules.map((r) => r.id)), signal: ac.signal }, async (batch) => {
      const ts = (await loadTypeScript())!
      await getOrCreateDataflowProgram(ts, batch.codeFiles)
      await runJs(batch)
    })
    const cancelled = report.findings.filter((f) => f.message === "JavaScript runtime verification was cancelled.")
    expect(cancelled).toHaveLength(1)
    expect(cancelled[0]!.code).toBe("web/nan-guard-bypass")
  })
})
