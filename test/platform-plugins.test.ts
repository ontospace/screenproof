import { describe, expect, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { asAnalysisPlugin, runPlugin, standardCatalog, webPlugin, type VerificationReceipt } from "../src/authoring/index"
import { webFrameworkPlugin } from "../src/frameworks/index"
import { isCatalogRuleInPresets } from "../src/kernel/presets"

const code = "web/live-collection-mutation-loop"
const markup = `<!doctype html>
<ul id="list"><li id="able">A</li><li id="bake">B</li><li id="cake">C</li></ul>
<script type="module">
const owner = document.getElementById("list")
const items = owner.children
for(let i=0;i<items.length;i++)items[i].remove()
</script>`
const source = `export function discard(parent:HTMLElement) {
  const nodes = parent.children
  for(let cursor=0; cursor<nodes.length; cursor+=1)parent.removeChild(nodes[cursor])
}`
const config = { extends: [], rules: { [code]: "error" } } as const
const site = (r: VerificationReceipt) => {
  const rows = r.findings.filter((f) => f.code === code)
  expect(rows).toHaveLength(1)
  const hit = rows[0]!
  expect(hit.severity).toBe("error")
  expect(hit.receipt).toMatchObject({ engine: "bayleaf", ruleId: code, status: "verified" })
  expect(hit.receipt!.assertionCount).toBeGreaterThan(0)
  expect(r.proved.some((p) => p.ruleId === code)).toBe(false)
  return hit
}
describe("Web platform source plugins", () => {
  test("strict and frontend profiles select web rules", () => {
    const entry = standardCatalog.find((r) => r.id === code)!
    expect(entry.summary).toContain("ascending")
    expect(entry.trustBoundary).toContain("DOM")
    expect(isCatalogRuleInPresets(entry, new Set(["strict"]))).toBe(true)
    expect(isCatalogRuleInPresets(entry, new Set(["frontend"]))).toBe(true)
    expect(isCatalogRuleInPresets(entry, new Set(["recommended"]))).toBe(false)
    expect(isCatalogRuleInPresets(entry, new Set(["backend"]))).toBe(false)
  })
  test("authoring and framework entry points preserve source evidence and scope", async () => {
    const report = await runPlugin(webPlugin, { "index.html": markup }, { config, bayleafBackend: "native" })
    const hit = site(report)
    expect(hit.location).toContain("index.html:6")
    expect(hit.meta?.model).toMatchObject({ final: ["#bake"] })
    const clean = await runPlugin(
      asAnalysisPlugin(webFrameworkPlugin),
      { "index.html": markup.replace("owner.children", "Array.from(owner.children)") },
      { config, bayleafBackend: "native" }
    )
    expect(clean.findings).toEqual([])
    expect(clean.proved.some((p) => p.receipt?.ruleId === code && p.receipt.status === "verified")).toBe(true)
    const skip = await runPlugin(webPlugin, { "index.html": markup }, { config, analysis: { skipSmt: true } })
    expect(skip.proved).toEqual([])
    expect(skip.findings).toContainEqual(expect.objectContaining({ code, severity: "inconclusive", level: "unverified" }))
  }, 30000)
  test("one shortest input witness survives the CLI and shard boundary", async () => {
    const cwd = mkdtempSync(join(tmpdir(), "sp-platform-"))
    try {
      writeFileSync(join(cwd, "discard.ts"), source)
      writeFileSync(join(cwd, "screenproof.config.json"), JSON.stringify(config))
      for (let i = 0; i < 61; i++) writeFileSync(join(cwd, "empty" + i + ".ts"), "export {}")
      const run = async (shards: string, extra: string[]) => {
        const proc = Bun.spawn({
          cmd: [process.execPath, resolve(import.meta.dir, "../src/bin/screenproof.ts"), "check", ".", "--format", "json", "--no-cache", ...extra],
          cwd,
          timeout: 30000,
          env: { ...process.env, SCREENPROOF_SHARDS: shards },
          stdout: "pipe",
          stderr: "pipe",
        })
        const [exit, out, err] = await Promise.all([proc.exited, new Response(proc.stdout).text(), new Response(proc.stderr).text()])
        expect(exit, err).toBe(extra.includes("--no-smt") ? 0 : 1)
        return JSON.parse(out) as VerificationReceipt
      }
      const direct = site(await run("0", ["--rule", code]))
      expect(direct.meta?.model).toMatchObject({ initial: ["#modeled-child-0", "#modeled-child-1"] })
      const parallel = site(await run("3", []))
      expect(parallel.receipt?.queryDigest).toBe(direct.receipt?.queryDigest)
      const skip = await run("3", ["--no-smt"])
      expect(skip.findings).toContainEqual(expect.objectContaining({ code, severity: "inconclusive" }))
      expect(skip.proved).toHaveLength(0)
    } finally {
      rmSync(cwd, { recursive: true, force: true })
    }
  }, 95000)
})
