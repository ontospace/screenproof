import { describe, expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { standardCatalog, standardPlugins, standardPlugin, corePlugin, typescriptPlugin, reactPlugin, effectPlugin, runPlugin } from "../src/authoring/index"
import type { VerificationReceipt } from "../src/receipt"
import { runShardedCheck } from "../src/verify/shard-dispatch"

const id = "a11y/contrast"
const files = { "paint.css": ".ink { color: #666; background: white; }" }
const options = { minRatio: 7 }
const config = { extends: [], rules: { [id]: ["error", options] } } as const
const check = (r: Pick<VerificationReceipt, "proved" | "findings">, pass: boolean) => {
  expect(r.findings.filter((f) => f.code === id).map((f) => [f.severity, f.level])).toEqual(pass ? [] : [["error", "interval-proved"]])
  expect(r.proved.some((p) => p.ruleId === id || p.subject === id)).toBe(pass)
}

describe("standard analysis plugins", () => {
  test("each public rule has exactly one implementation in the authoring API", () => {
    const rules = standardPlugins.flatMap((p) => p.rules)
    expect(rules.length).toBeGreaterThan(250)
    expect(new Set(rules.map((r) => r.id)).size).toBe(rules.length)
    expect(rules.map((r) => r.id).sort()).toEqual(standardCatalog.map((r) => r.id).sort())
    for (const rule of rules) expect(typeof rule.run).toBe("function")
    for (const p of [corePlugin, typescriptPlugin, reactPlugin, effectPlugin]) {
      expect(standardPlugin(p.name.split("/").at(-1)!)).toBe(p)
      expect(p.rules.some((r) => r.analysis)).toBe(true)
    }
  })
  test("a standard rule can run directly with a strict or default threshold", async () => {
    const plugin = standardPlugins.find((p) => p.rules.some((r) => r.id === id))!
    check(await runPlugin(plugin, files, { config }), false)
    check(await runPlugin(plugin, files, { config: { extends: [], rules: { [id]: "error" } } }), true)
  })
  test("CLI and workers respect a rule's options when they compile the same source", async () => {
    const rootDir = mkdtempSync(join(tmpdir(), "sp-threshold-"))
    try {
      const names = ["paint.css", ...Array.from({ length: 61 }, (_, i) => "f" + i + ".ts")]
      for (const file of names) writeFileSync(join(rootDir, file), file === "paint.css" ? files["paint.css"] : "export {}")
      writeFileSync(join(rootDir, "screenproof.config.json"), JSON.stringify(config))
      const project = { rootDir, files: names, readFile: (f: string) => readFileSync(join(rootDir, f), "utf8") }
      const report = await runShardedCheck({
        project,
        rootDir,
        options: new Map([[id, options]]),
        enabledRuleIds: new Set([id]),
        deepEnabledRuleIds: new Set(),
        skipFormal: true,
        skipStatic: true,
        skipSmt: false,
        runExtract: true,
      })
      expect(report?.extractResult).toBeDefined()
      check(report!.extractResult!, false)
      for (const shards of ["0", "3"]) {
        const res = Bun.spawnSync({
          cmd: [process.execPath, resolve(import.meta.dir, "../src/bin/screenproof.ts"), "check", ".", "--no-cache", "--format", "json"],
          cwd: rootDir,
          timeout: 20000,
          env: { ...process.env, SCREENPROOF_SHARDS: shards },
        })
        expect(res.exitCode, res.stderr.toString()).toBe(1)
        check(JSON.parse(res.stdout.toString()) as VerificationReceipt, false)
      }
    } finally {
      rmSync(rootDir, { recursive: true, force: true })
    }
  }, 45000)
})

test("an authored model and source cannot certify each other when a check fails", async () => {
  const plugin = standardPlugins.find((p) => p.rules.some((r) => r.id === id))!
  for (const [css, foreground] of [
    ["#666", "#111"],
    ["#111", "#666"],
    ["#111", "not-a-color"],
  ] as const) {
    const result = await runPlugin(
      plugin,
      {
        "paint.css": ".ink { color: " + css + "; background: white; }",
        "contrast.json": JSON.stringify({ pairs: [{ foreground, background: "#fff", id: "ink" }] }),
      },
      { config }
    )
    expect(result.findings.some((f) => f.code === id)).toBe(true)
    expect(result.proved.some((p) => p.subject === id)).toBe(false)
  }
})
