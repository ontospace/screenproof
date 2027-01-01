// Integration tests for v1.2.0 CLI commands, flags, config overrides, JSONC, .ts relative imports, bundler verification, and auto-fix.
import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { toSarifLog } from "../src/bin/format-sarif"
import { parseCliArgs } from "../src/bin/cli-args"
import { nextScreenproof, viteScreenproof } from "../src/bundler/index"
import { loadScreenproofConfig } from "../src/config/load"
import { matchGlob, resolveFileRuleSeverities } from "../src/kernel/define"
import { createReceipt } from "../src/receipt"

const ROOT = resolve(import.meta.dir, "..")
const CLI_PATH = join(ROOT, "src/bin/screenproof.ts")
const tempDirs: string[] = []

const makeTempDir = (): string => {
  const dir = mkdtempSync(join(tmpdir(), "sp-v12-cli-"))
  tempDirs.push(dir)
  return dir
}

const runCli = (args: readonly string[], cwd: string = ROOT) => {
  const res = spawnSync(process.execPath, [CLI_PATH, ...args], { cwd, encoding: "utf8", timeout: 25_000 })
  return { status: res.status ?? -1, stdout: res.stdout ?? "", stderr: res.stderr ?? "" }
}

afterEach(() => {
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

describe("v1.2.0 CLI UX, contracts, and workflows", () => {
  test("doctor reports runtime environment health in text and JSON", () => {
    const text = runCli(["doctor"])
    expect(text.status).toBe(0)
    expect(text.stdout).toContain("PASS")

    const json = runCli(["doctor", "--json"])
    expect(json.status).toBe(0)
    const parsed = JSON.parse(json.stdout) as { ok: boolean; checks: Array<{ name: string; status: string }> }
    expect(parsed.ok).toBe(true)
    expect(parsed.checks.length).toBeGreaterThanOrEqual(4)
  })

  test("unknown flags suggest the closest valid flag and subcommand --help works", () => {
    const bad = runCli(["check", "--profle", "fast"])
    expect(bad.status).toBe(2)
    expect(bad.stderr).toContain("--profile")

    const help = runCli(["check", "--help"])
    expect(help.status).toBe(0)
    expect(help.stdout).toContain("--format")
    expect(help.stdout).toContain("--baseline")
  })

  test("--strict fails on warnings and --max-warnings enforces warning budget", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "Bad.tsx"), `export const Bad = () => <div onClick={() => {}} />\n`, "utf8")
    writeFileSync(join(dir, "screenproof.config.json"), JSON.stringify({ extends: ["recommended"], rules: { "non-control-click": "warn" } }), "utf8")

    expect(runCli(["check", dir, "--profile", "fast"], dir).status).toBe(0)
    expect(runCli(["check", dir, "--profile", "fast", "--strict"], dir).status).toBe(1)
    expect(runCli(["check", dir, "--profile", "fast", "--max-warnings", "0"], dir).status).toBe(1)
    const allowed = runCli(["check", dir, "--profile", "fast", "--max-warnings", "5", "--json"], dir)
    expect(allowed.status).toBe(0)
    expect(JSON.parse(allowed.stdout).findings).toEqual([expect.objectContaining({ code: "non-control-click", severity: "warning" })])
  }, 25_000)

  test("--format supports pretty, compact, sarif, and github without polluting target dir", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "Bad.tsx"), `export const Bad = () => <div onClick={() => {}} />\n`, "utf8")

    const compact = runCli(["check", dir, "--no-config", "--profile", "fast", "--format", "compact"], dir)
    expect(compact.status).toBe(1)
    expect(compact.stdout).toContain("Bad.tsx:1:")
    expect(compact.stdout).toContain("[non-control-click]")

    const sarif = runCli(["check", dir, "--no-config", "--profile", "fast", "--format", "sarif"], dir)
    expect(sarif.status).toBe(1)
    const sarifJson = JSON.parse(sarif.stdout) as { version: string; runs: Array<{ results: Array<{ ruleId: string }> }> }
    expect(sarifJson.version).toBe("2.1.0")
    expect(sarifJson.runs[0]?.results.some((r) => r.ruleId === "non-control-click")).toBe(true)

    const gh = runCli(["check", dir, "--no-config", "--profile", "fast", "--format", "github"], dir)
    expect(gh.status).toBe(1)
    expect(gh.stdout).toContain("::error ")

    const pretty = runCli(["check", dir, "--no-config", "--profile", "fast", "--format", "pretty"], dir)
    expect(pretty.status).toBe(1)
    expect(pretty.stdout).toContain("Bad.tsx")
    expect(pretty.stdout).toContain("1 error(s)")

    // Default VC cache must NEVER pollute the scanned repo directory.
    expect(existsSync(join(dir, ".screenproof-cache"))).toBe(false)
  })

  test("--update-baseline and --baseline suppress legacy findings cleanly", () => {
    const dir = makeTempDir()
    const baseline = join(dir, "baseline.json")
    writeFileSync(join(dir, "Bad.tsx"), `export const Bad = () => <div onClick={() => {}} />\n`, "utf8")

    const created = runCli(["check", dir, "--no-config", "--profile", "fast", "--update-baseline", baseline], dir)
    expect(existsSync(baseline)).toBe(true)
    expect(created.status).toBe(1)

    const suppressed = runCli(["check", dir, "--no-config", "--profile", "fast", "--baseline", baseline], dir)
    expect(suppressed.status).toBe(0)
  })

  test("--fix --dry-run previews safe edits without writing, --fix applies them", () => {
    const dir = makeTempDir()
    const file = join(dir, "Cart.tsx")
    const buggy = `import { useState } from "react"
export function Cart() {
  const [count, setCount] = useState(0)
  const addTwo = () => {
    setCount(count + 1)
    setCount(count + 1)
  }
  return <button type="button" onClick={addTwo}>{count}</button>
}
`
    writeFileSync(file, buggy, "utf8")

    const dry = runCli(["check", dir, "--no-config", "--profile", "fast", "--fix", "--dry-run"], dir)
    expect(readFileSync(file, "utf8")).toBe(buggy)
    expect(dry.stderr + dry.stdout).toContain("dry-run")

    runCli(["check", dir, "--no-config", "--profile", "fast", "--fix"], dir)
    const fixed = readFileSync(file, "utf8")
    expect(fixed).toContain("setCount((prev) => prev + 1)")
  })

  test("explain resolves emitted jsx-audit and deep/* rule codes", () => {
    for (const code of ["non-control-click", "branch-budget", "react/hook-order", "deep/jank/non-passive-scroll-listener", "deep/security/tenant-purge/stale-async-write"]) {
      const res = runCli(["explain", code])
      expect(res.status).toBe(0)
      expect(res.stdout).toContain(code)
      expect(res.stdout).toContain("Remediation:")
    }
  })

  test("init writes $schema pointer into screenproof.config.json", () => {
    const dir = makeTempDir()
    const res = runCli(["init", dir], dir)
    expect(res.status).toBe(0)
    const cfg = JSON.parse(readFileSync(join(dir, "screenproof.config.json"), "utf8")) as { $schema?: string }
    expect(cfg.$schema).toContain("screenproof.config.schema.json")
  })

  test("shorthand `screenproof <path>` dispatches to check, and zero args prints help", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "App.tsx"), `export const App = () => <button type="button">OK</button>\n`, "utf8")

    const help = runCli([])
    expect(help.status).toBe(0)
    expect(help.stdout).toContain("screenproof check [PATH] [--crawl <url>] [--skip <step>]")
    expect(help.stdout).toContain("Standalone step aliases:")

    const shorthand = runCli([dir, "--no-config", "--no-smt", "--no-fuzz", "--json"])
    expect(shorthand.status).toBe(0)
    const receipt = JSON.parse(shorthand.stdout) as { target: string; passed: boolean }
    expect(receipt.target).toBe(dir)
    expect(receipt.passed).toBe(true)
  })

  test("--skip and --no-* flags validate steps and skip requested stages cleanly", () => {
    const badSkip = runCli(["check", ".", "--skip", "bogus"])
    expect(badSkip.status).toBe(2)
    expect(badSkip.stderr).toContain("Invalid --skip step")
    expect(badSkip.stderr).toContain("deep")
    expect(badSkip.stderr).toContain("fuzz")

    const badCrawl = runCli(["check", ".", "--crawl", "not-a-url"])
    expect(badCrawl.status).toBe(2)
    expect(badCrawl.stderr).toContain("Invalid --crawl URL")

    const dir = makeTempDir()
    writeFileSync(join(dir, "Bad.tsx"), `export const Bad = () => <div onClick={() => {}} />\n`, "utf8")

    const skipStatic = runCli(["check", dir, "--no-config", "--skip", "static,deep,fuzz", "--json"], dir)
    expect(skipStatic.status).toBe(0)
    const skippedReceipt = JSON.parse(skipStatic.stdout) as { findings: Array<{ code: string }>; trustBoundary: Array<{ surface: string; reason: string }> }
    expect(skippedReceipt.findings.some((f) => f.code === "non-control-click")).toBe(false)
    expect(skippedReceipt.trustBoundary.some((t) => t.surface === "Skipped check steps" && t.reason.includes("deep") && t.reason.includes("fuzz"))).toBe(true)

    const noFlags = runCli(["check", dir, "--no-config", "--no-deep", "--no-fuzz", "--no-prove", "--no-extract", "--no-plugins", "--json"], dir)
    expect(noFlags.status).toBe(1)
    const noFlagsReceipt = JSON.parse(noFlags.stdout) as { findings: Array<{ code: string }>; trustBoundary: Array<{ surface: string; reason: string }> }
    expect(noFlagsReceipt.findings.some((f) => f.code === "non-control-click")).toBe(true)
    const skippedEntry = noFlagsReceipt.trustBoundary.find((t) => t.surface === "Skipped check steps")
    expect(skippedEntry?.reason).toContain("deep")
    expect(skippedEntry?.reason).toContain("extract")
    expect(skippedEntry?.reason).toContain("fuzz")
    expect(skippedEntry?.reason).toContain("plugins")
    expect(skippedEntry?.reason).toContain("prove")
  }, 20_000)

  test("check auto-discovers and fuzzes UI machines, respecting --no-fuzz and --skip fuzz", () => {
    const dir = makeTempDir()
    writeFileSync(
      join(dir, "broken-machine.ts"),
      `export const init = () => ({ count: 0 })\n` +
        `export const update = (s: { count: number }, m: { type: "inc" }) => ({ state: { count: m.type === "inc" ? s.count + 1 : s.count }, effects: [] })\n` +
        `export const invariant = (s: { count: number }) => s.count < 2\n` +
        `export const sampleMessages = [{ type: "inc" as const }]\n`,
      "utf8"
    )
    writeFileSync(join(dir, "non-machine.ts"), `export const helper = () => 42\n`, "utf8")

    const withFuzz = runCli(["check", dir, "--no-config", "--no-smt", "--runs", "20", "--seed", "7", "--json"], dir)
    expect(withFuzz.status).toBe(1)
    const fuzzed = JSON.parse(withFuzz.stdout) as { findings: Array<{ code: string; location: string; replayToken?: string }> }
    const fuzzFinding = fuzzed.findings.find((f) => f.code === "fuzz/invariant-violation")
    expect(fuzzFinding).toBeDefined()
    expect(fuzzFinding?.location).toContain("broken-machine.ts")
    expect(fuzzFinding?.replayToken?.startsWith("sp1_")).toBe(true)

    const withoutFuzz = runCli(["check", dir, "--no-config", "--no-smt", "--no-fuzz", "--json"], dir)
    expect(withoutFuzz.status).toBe(0)
    const skipped = JSON.parse(withoutFuzz.stdout) as { findings: Array<{ code: string }> }
    expect(skipped.findings.some((f) => f.code === "fuzz/invariant-violation")).toBe(false)
  })
})

describe("v1.2.0 config overrides, JSONC, .ts relative imports, and bundler", () => {
  test("matchGlob and resolveFileRuleSeverities apply overrides in order", () => {
    expect(matchGlob("src/legacy/**", "src/legacy/old/App.tsx")).toBe(true)
    expect(matchGlob("src/legacy/**", "src/new/App.tsx")).toBe(false)
    expect(matchGlob("src/**/*.{ts,tsx}", "src/a/b.tsx")).toBe(true)

    const base = new Map<string, "off" | "warn" | "error">([["non-control-click", "error"]])
    const cfg = {
      overrides: [
        { files: ["src/legacy/**"], rules: { "non-control-click": "off" as const } },
        { files: ["src/legacy/critical/**"], rules: { "non-control-click": "warn" as const } },
      ],
    }
    expect(resolveFileRuleSeverities(cfg, "src/app.tsx", base).get("non-control-click")).toBe("error")
    expect(resolveFileRuleSeverities(cfg, "src/legacy/old.tsx", base).get("non-control-click")).toBe("off")
    expect(resolveFileRuleSeverities(cfg, "src/legacy/critical/pay.tsx", base).get("non-control-click")).toBe("warn")
  })

  test("loadScreenproofConfig parses JSONC comments, trailing commas, and warns on typos", async () => {
    const dir = makeTempDir()
    writeFileSync(
      join(dir, "screenproof.config.json"),
      `{
        // line comment
        "extend": ["recommended"],
        "extends": ["recommended"],
        "rules": {
          "non-control-click": "warn",
        },
      }`,
      "utf8"
    )
    const loaded = await loadScreenproofConfig(dir)
    expect(loaded.config.extends).toEqual(["recommended"])
    expect(loaded.warnings.some((w) => w.includes("extend") && w.includes("extends"))).toBe(true)
  })

  test("loadScreenproofConfig loads .ts config with relative imports cleanly", async () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "helper.ts"), `export const presetName = "recommended" as const\n`, "utf8")
    writeFileSync(
      join(dir, "screenproof.config.ts"),
      `import { presetName } from "./helper"\nexport default { extends: [presetName], rules: { "non-control-click": "warn" } }\n`,
      "utf8"
    )
    const loaded = await loadScreenproofConfig(dir)
    expect(loaded.config.extends).toEqual(["recommended"])
    expect(loaded.config.rules?.["non-control-click"]).toBe("warn")
  })

  test("viteScreenproof and nextScreenproof run real verification instead of stubbing", async () => {
    const dir = makeTempDir()
    const badFile = join(dir, "Bad.tsx")
    writeFileSync(badFile, `export const Bad = ({ h }: { h: string }) => <div dangerouslySetInnerHTML={{ __html: h }} />\n`, "utf8")

    const vitePlugin = viteScreenproof({ rootDir: dir, skipSmt: true, failOnError: true })
    vitePlugin.configResolved({ root: dir })
    vitePlugin.buildStart()
    vitePlugin.transform("", badFile)
    const errors: string[] = []
    await vitePlugin.buildEnd
      .call({
        error: (msg: string) => {
          errors.push(msg)
          throw new Error(msg)
        },
      })
      .catch(() => undefined)
    expect(errors.length).toBeGreaterThan(0)

    const nextWrap = nextScreenproof({ rootDir: dir, skipSmt: true, failOnError: true })
    const nextCfg = nextWrap({})
    const webpackCfg = nextCfg.webpack({ plugins: [] }, { dev: false })
    const nextPlugin = (webpackCfg.plugins ?? [])[0] as { apply: (c: unknown) => void }
    let tapFn: (() => Promise<void>) | undefined
    nextPlugin.apply({
      context: dir,
      hooks: {
        afterCompile: {
          tapPromise: (_n: string, fn: () => Promise<void>) => {
            tapFn = fn
          },
        },
      },
    })
    await expect(tapFn!()).resolves.toBeUndefined()
  })
})

describe("regression fixes (BUG-002 --seed, BUG-004 SARIF URL)", () => {
  test("parseCliArgs rejects negative --seed", () => {
    expect(() => parseCliArgs(["check", ".", "--seed", "-1"])).toThrow(/--seed/)
    expect(parseCliArgs(["check", ".", "--seed", "0"]).seed).toBe(0)
  })

  test("toSarifLog preserves https URL locations without splitting port or scheme", () => {
    const receipt = createReceipt({
      target: "https://example.com:8443/app",
      proved: [],
      findings: [{ severity: "warning", code: "a11y/contrast", location: "https://example.com:8443/app", message: "low contrast" }],
    })
    const sarif = toSarifLog(receipt)
    const loc = sarif.runs[0].results[0]?.locations[0]?.physicalLocation
    expect(loc?.artifactLocation.uri).toBe("https://example.com:8443/app")
    expect(loc?.region).toBeUndefined()
  })
})
