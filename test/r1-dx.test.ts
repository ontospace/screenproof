// Regression tests for Round 1 DX, CLI, catalog, preset, init, bundler, packaging, and report formatting fixes.
import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { RULE_CATALOG } from "../src/bin/catalog"
import { formatGithubReceipt, formatPrettyReceipt, formatReceiptOutput, parseFindingLocation } from "../src/bin/format"
import { SKILL_TOPICS } from "../src/bin/skill-loader"
import { viteScreenproof } from "../src/bundler/index"
import { autofixFindingKey } from "../src/verify/autofix"
import { createReceipt } from "../src/receipt"

const ROOT = resolve(import.meta.dir, "..")
const CLI_PATH = join(ROOT, "src/bin/screenproof.ts")
const CANONICAL_SCHEMA_URL = "https://unpkg.com/@ontoapp/screenproof@latest/screenproof.config.schema.json"
const tempDirs: string[] = []

const makeTempDir = (prefix = "sp-r1-dx-"): string => {
  const dir = mkdtempSync(join(tmpdir(), prefix))
  tempDirs.push(dir)
  return dir
}

const runCli = (args: readonly string[], cwd: string = ROOT) => {
  const res = spawnSync(process.execPath, [CLI_PATH, ...args], { cwd, encoding: "utf8", timeout: 45_000 })
  return { status: res.status ?? -1, stdout: res.stdout ?? "", stderr: res.stderr ?? "" }
}

afterEach(() => {
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

describe("Round 1 DX, catalog, presets, and CLI fixes", () => {
  test("every finding code emitted across examples/ exists in RULE_CATALOG", () => {
    const res = runCli(["check", "examples/", "--json"])
    expect([0, 1]).toContain(res.status)
    const receipt = JSON.parse(res.stdout) as { findings: Array<{ code: string }> }
    const catalogIds = new Set(RULE_CATALOG.map((r) => r.id))
    const missing = [...new Set(receipt.findings.map((f) => f.code))].filter((code) => !catalogIds.has(code))
    expect(missing).toEqual([])
    expect(catalogIds.has("core/parse-error")).toBe(true)
  }, 45_000)

  test("explain resolves hero Effect rule, strips P1 prefix, omits duplicate Summary, and covers origin allowlist", () => {
    const fx = runCli(["explain", "screenproof/effect-command-switch-race"])
    expect(fx.status).toBe(0)
    expect(fx.stdout).toContain("screenproof/effect-command-switch-race")

    const sc = runCli(["explain", "core/statechart"])
    expect(sc.status).toBe(0)
    expect(sc.stdout).not.toContain("P1 statechart")
    expect(sc.stdout).not.toContain("Summary:")

    const pm = runCli(["explain", "core/postmessage-sandbox"])
    expect(pm.status).toBe(0)
    expect(pm.stdout).toContain("ALLOWED_ORIGINS.has(event.origin)")
    expect(pm.stdout).toContain("includes()")
  })

  test("rules --preset supports backend, contracts, and all 11 preset names", () => {
    for (const preset of ["recommended", "strict", "backend", "frontend", "contracts", "a11yStrict", "securityStrict", "compliance", "agentic", "performance", "all"]) {
      const res = runCli(["rules", "--preset", preset, "--json"])
      expect(res.status, `preset ${preset} failed: ${res.stderr}`).toBe(0)
      const parsed = JSON.parse(res.stdout) as { preset: string; count: number; rules: Array<{ id: string }> }
      expect(parsed.preset).toBe(preset)
      expect(parsed.count).toBeGreaterThan(0)
      expect(parsed.rules.length).toBe(parsed.count)
    }
    const bad = runCli(["rules", "--preset", "nope"])
    expect(bad.status).toBe(2)
  }, 30000)

  test("help includes guard, --preset, and all 15 SKILL_TOPICS", () => {
    const top = runCli(["--help"])
    expect(top.status).toBe(0)
    expect(top.stdout).toContain("guard [PATH]")
    expect(top.stdout).toContain("--preset <name>")
    expect(top.stdout).toContain("--check-mutations")

    const skillHelp = runCli(["skill", "--help"])
    expect(skillHelp.status).toBe(0)
    for (const topic of SKILL_TOPICS) {
      expect(skillHelp.stdout).toContain(topic)
    }
  })

  test("doctor detects Bayleaf (native or WASM) and labels TypeScript cleanly", () => {
    const res = runCli(["doctor", "--json"])
    expect(res.status).toBe(0)
    const parsed = JSON.parse(res.stdout) as { checks: Array<{ name: string; status: string; detail: string }> }
    const bayleaf = parsed.checks.find((c) => c.name === "Bayleaf verifier")
    expect(bayleaf).toBeDefined()
    expect(bayleaf?.detail).not.toBe("Not installed")
    expect(parsed.checks.some((c) => c.name === "TypeScript")).toBe(true)
    expect(parsed.checks.some((c) => c.name === "TypeScript peer")).toBe(false)
  })

  test("init respects screenproof.config.ts and exits 0 when requested --agents/--ci targets already exist", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "screenproof.config.ts"), `export default { extends: ["recommended"] }\n`, "utf8")

    const dry = runCli(["init", dir, "--dry-run"], dir)
    expect(dry.status).toBe(0)
    expect(dry.stdout).toContain("Skipped existing")
    expect(dry.stdout).toContain("screenproof.config.ts")
    expect(dry.stdout).not.toContain("Would create")

    const plain = runCli(["init", dir], dir)
    expect(plain.status).toBe(2)
    expect(plain.stderr).toContain("screenproof.config.ts")

    mkdirSync(join(dir, ".github/workflows"), { recursive: true })
    writeFileSync(join(dir, "AGENTS.md"), "# Agents\nRun `screenproof check`.\n", "utf8")
    writeFileSync(join(dir, ".github/workflows/screenproof.yml"), "name: Screenproof\n", "utf8")

    const allExist = runCli(["init", dir, "--agents", "--ci"], dir)
    expect(allExist.status).toBe(0)
    expect(allExist.stdout).toContain("Skipped existing")
    expect(allExist.stdout).toContain("All requested files already exist.")
  })

  test("init --ci detects bun, pnpm, and npm lockfiles and aligns actions/checkout@v7 + bayleaf cache", () => {
    const cases: readonly { readonly lock: string; readonly expectCmd: string }[] = [
      { lock: "package-lock.json", expectCmd: "npm ci" },
      { lock: "pnpm-lock.yaml", expectCmd: "pnpm install --frozen-lockfile" },
      { lock: "bun.lock", expectCmd: "bun install --frozen-lockfile" },
    ]
    for (const item of cases) {
      const dir = makeTempDir()
      writeFileSync(join(dir, item.lock), "", "utf8")
      const res = runCli(["init", dir, "--ci"], dir)
      expect(res.status).toBe(0)
      const wf = readFileSync(join(dir, ".github/workflows/screenproof.yml"), "utf8")
      expect(wf).toContain("actions/checkout@v7")
      expect(wf).toContain("~/.cache/bayleaf")
      expect(wf).not.toContain("steps.z3.outputs.version")
      expect(wf).toContain("pnpm-lock.yaml")
      expect(wf).toContain("yarn.lock")
      expect(wf).toContain("bun.lockb")
      expect(wf).toContain(item.expectCmd)
    }
  })

  test("formatGithubReceipt never emits %3Aentity in file= and SARIF results include properties.proofLevel", async () => {
    const parsed = parseFindingLocation("effect/InfiniteFeed.ts:activity-feed")
    expect(parsed.file).toBe("effect/InfiniteFeed.ts")
    expect(parsed.entity).toBe("activity-feed")

    const finding = {
      severity: "error" as const,
      code: "screenproof/effect-infinite-duplicate-page",
      location: "effect/InfiniteFeed.ts:activity-feed",
      message: "Missing page dedupe.",
    }
    const gh = formatGithubReceipt([finding])
    expect(gh).toContain("file=effect/InfiniteFeed.ts,")
    expect(gh).not.toContain("%3A")
    expect(gh).toContain("[activity-feed]")

    const receipt = createReceipt({ target: ".", proved: [], findings: [finding] })
    const sarif = JSON.parse(await formatReceiptOutput(receipt, { format: "sarif" })) as {
      runs: Array<{ results: Array<{ properties?: { proofLevel?: string } }> }>
    }
    expect(sarif.runs[0]?.results[0]?.properties?.proofLevel).toBe("unverified")
    const confirmed = createReceipt({ target: ".", proved: [], findings: [{ ...finding, level: "bounded-model-checked" }] })
    const rendered = JSON.parse(await formatReceiptOutput(confirmed, { format: "sarif" })) as typeof sarif
    expect(rendered.runs[0]?.results[0]?.properties?.proofLevel).toBe("bounded-model-checked")
  })

  test("formatPrettyReceipt counts scannedFiles separately and clarifies fixable rule wording", async () => {
    const clean = createReceipt({ target: ".", proved: [], findings: [] })
    const text = await formatPrettyReceipt(clean, [], { color: false, scannedFiles: 9, durationMs: 250 })
    expect(text).toContain("across 9 file(s)")

    const withFix = createReceipt({
      target: ".",
      proved: [],
      findings: [
        { severity: "error", code: "react/lost-updates", location: "a.tsx:1", message: "m1" },
        { severity: "error", code: "react/lost-updates", location: "a.tsx:2", message: "m2" },
      ],
    })
    const missing = await formatPrettyReceipt(withFix, withFix.findings, { color: false, scannedFiles: 3 })
    expect(missing).not.toContain("fixable rule(s)")
    const fixableKeys = new Set(withFix.findings.map(autofixFindingKey))
    const fixText = await formatPrettyReceipt(withFix, withFix.findings, { color: false, scannedFiles: 3, fixableKeys })
    expect(fixText).toContain("2 finding(s) in 1 fixable rule(s)")
    expect(fixText).toContain("across 3 file(s)")
  })

  test("bundler defaultVerifyFiles loads screenproof.config.* when options.config is omitted", async () => {
    const dir = makeTempDir()
    const badFile = join(dir, "Bad.tsx")
    writeFileSync(badFile, `export const Bad = ({ h }: { h: string }) => <div dangerouslySetInnerHTML={{ __html: h }} />\n`, "utf8")
    writeFileSync(join(dir, "screenproof.config.json"), JSON.stringify({ extends: ["recommended"], rules: { "dangerous-html": "off", "core/sanitizer-safety": "off" } }), "utf8")

    const plugin = viteScreenproof({ rootDir: dir, skipSmt: true, failOnError: true })
    plugin.configResolved({ root: dir })
    plugin.buildStart()
    plugin.transform("", badFile)
    let failed = false
    await plugin.buildEnd
      .call({
        error: () => {
          failed = true
          throw new Error("should not fail")
        },
      })
      .catch(() => undefined)
    expect(failed).toBe(false)
    expect(existsSync(join(dir, "screenproof.config.json"))).toBe(true)
  })

  test("packaging, canonical $schema URL, and ESLint doc anchors stay consistent", () => {
    const pkg = JSON.parse(readFileSync(join(ROOT, "package.json"), "utf8")) as {
      dependencies: Record<string, string>
      peerDependencies: Record<string, string>
      peerDependenciesMeta: Record<string, { optional?: boolean }>
      files: string[]
    }
    expect(pkg.dependencies["@ontoapp/bayleaf"]).toBe("^0.10.1")
    expect(pkg.dependencies["@anomaly/tear"]).toBeUndefined()
    expect(pkg.peerDependencies["@anomaly/tear"]).toBeDefined()
    expect(pkg.peerDependenciesMeta["@anomaly/tear"]?.optional).toBe(true)
    expect(pkg.files).toContain("!dist/bin/*.d.ts")
    expect(pkg.files).toContain("!assets/social-card.png")

    const schema = JSON.parse(readFileSync(join(ROOT, "screenproof.config.schema.json"), "utf8")) as { $id: string }
    expect(schema.$id).toBe(CANONICAL_SCHEMA_URL)
    expect(readFileSync(join(ROOT, "README.md"), "utf8")).toContain(CANONICAL_SCHEMA_URL)
    expect(readFileSync(join(ROOT, "docs/cli.md"), "utf8")).toContain(CANONICAL_SCHEMA_URL)

    const integrations = readFileSync(join(ROOT, "docs/integrations.md"), "utf8")
    expect(integrations).toContain("`no-unsafe-iframe-sandbox`")
    expect(integrations).toContain("`no-dynamic-eval-escape`")
    expect(integrations).toContain("`require-deps-intent`")
  })
})
