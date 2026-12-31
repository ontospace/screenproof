// lemmascript-exempt(test-harness): Enforces uniform drift manifest, Dafny kernel, conformance test, and example-bug coverage across all built-in framework plugins.
import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { existsSync, readdirSync, readFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { BUILTIN_FRAMEWORK_PLUGINS } from "../src/frameworks"

interface FrameworkManifestEntry {
  readonly packages: readonly string[]
  readonly verifiedVersions: Readonly<Record<string, string>>
  readonly peerRanges: Readonly<Record<string, string>>
  readonly specDir: string
  readonly modules: readonly string[]
  readonly conformanceTestCommand: string
}

interface FrameworkManifest {
  readonly schemaVersion: number
  readonly frameworks: Readonly<Record<string, FrameworkManifestEntry>>
}

interface DriftCliReport {
  readonly ok: boolean
  readonly offline: boolean
  readonly frameworks: readonly string[]
  readonly versionDrift: readonly { readonly framework: string; readonly package: string; readonly status: string }[]
  readonly specReport: {
    readonly ok: boolean
    readonly summary: {
      readonly total: number
      readonly failed: number
      readonly vacuous: number
      readonly missing: number
    }
  }
}

const ROOT = resolve(import.meta.dir, "..")
const MANIFEST_PATH = join(ROOT, "specs/frameworks/versions.json")
const DRIFT_SCRIPT = join(ROOT, "scripts/check-framework-drift.ts")
const EXAMPLES_DIR = join(ROOT, "example-bugs")

const loadManifest = (): FrameworkManifest => JSON.parse(readFileSync(MANIFEST_PATH, "utf8")) as FrameworkManifest

const countExampleFixtures = (dir: string): number => {
  if (!existsSync(dir)) return 0
  return readdirSync(dir, { withFileTypes: true }).filter((entry) => entry.isFile() && !entry.name.endsWith(".md")).length
}

describe("framework drift uniformity", () => {
  test("every built-in plugin has manifest entry, existing Dafny kernel(s), conformance command, and example-bugs fixture(s)", () => {
    const manifest = loadManifest()
    expect(BUILTIN_FRAMEWORK_PLUGINS.length).toBeGreaterThanOrEqual(8)

    for (const plugin of BUILTIN_FRAMEWORK_PLUGINS) {
      const entry = manifest.frameworks[plugin.id]
      expect(entry, `Missing versions.json entry for "${plugin.id}"`).toBeDefined()
      if (entry === undefined) continue

      expect(entry.modules.length, `Expected >= 1 .dfy kernel module for "${plugin.id}"`).toBeGreaterThanOrEqual(1)
      for (const mod of entry.modules) {
        expect(mod.endsWith(".dfy"), `Module "${mod}" for "${plugin.id}" must be a .dfy file`).toBe(true)
        const abs = join(ROOT, entry.specDir, mod)
        expect(existsSync(abs), `Missing kernel file ${abs}`).toBe(true)
      }

      expect(entry.conformanceTestCommand.trim().length, `Missing conformanceTestCommand for "${plugin.id}"`).toBeGreaterThan(0)

      const fixtureCount = countExampleFixtures(join(EXAMPLES_DIR, plugin.id))
      expect(fixtureCount, `Expected >= 1 fixture under example-bugs/${plugin.id}/`).toBeGreaterThanOrEqual(1)
    }
  })

  test("check-framework-drift.ts --offline --json exits 0 and covers all 12 frameworks and 18 kernels", () => {
    const res = spawnSync(process.execPath, [DRIFT_SCRIPT, "--offline", "--json"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 120_000,
    })
    expect(res.status, res.stderr).toBe(0)
    const report = JSON.parse(res.stdout) as DriftCliReport
    expect(report.ok).toBe(true)
    expect(report.offline).toBe(true)
    expect(report.frameworks.length).toBe(BUILTIN_FRAMEWORK_PLUGINS.length)
    for (const plugin of BUILTIN_FRAMEWORK_PLUGINS) {
      expect(report.frameworks).toContain(plugin.id)
    }
    expect(report.specReport.ok).toBe(true)
    expect(report.specReport.summary.total).toBe(18)
    expect(report.specReport.summary.failed).toBe(0)
    expect(report.specReport.summary.vacuous).toBe(0)
    expect(report.specReport.summary.missing).toBe(0)
    expect(report.versionDrift.every((d) => d.status === "skipped-offline")).toBe(true)
  }, 120_000)
})
