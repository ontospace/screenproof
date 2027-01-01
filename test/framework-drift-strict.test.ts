// Targeted tests verifying check-framework-drift.ts --strict fails on version drift, fetch errors, and missing bayleaf.
import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { join, resolve } from "node:path"
import { computeOverallOk, hasStrictFailure, isStrictDriftFailure, type SpecReport, type VersionDriftEntry } from "../scripts/check-framework-drift"

const ROOT = resolve(import.meta.dir, "..")
const DRIFT_SCRIPT = join(ROOT, "scripts/check-framework-drift.ts")

const okSpecReport = (bayleafAvailable = true): SpecReport => ({
  ok: true,
  strict: true,
  bayleafAvailable,
  bayleafPath: bayleafAvailable ? "/bin/bayleaf" : null,
  summary: { total: 19, verified: bayleafAvailable ? 19 : 0, failed: 0, vacuous: 0, missing: 0, skippedNoBayleaf: bayleafAvailable ? 0 : 19 },
  results: [],
})

const makeDrift = (overrides: Partial<VersionDriftEntry>): VersionDriftEntry => ({
  framework: "react",
  package: "react",
  verifiedVersion: "19.x",
  latestVersion: "19.1.0",
  status: "ok",
  drifted: false,
  ...overrides,
})

describe("check-framework-drift.ts strict mode", () => {
  test("isStrictDriftFailure catches drifted flag and drift/error/unavailable statuses", () => {
    expect(isStrictDriftFailure(makeDrift({ status: "ok", drifted: false }))).toBe(false)
    expect(isStrictDriftFailure(makeDrift({ status: "skipped-offline", latestVersion: null, drifted: false }))).toBe(false)
    expect(isStrictDriftFailure(makeDrift({ status: "drifted", latestVersion: "20.0.0", drifted: true }))).toBe(true)
    expect(isStrictDriftFailure(makeDrift({ status: "drifted", latestVersion: "20.0.0", drifted: false }))).toBe(true)
    expect(isStrictDriftFailure(makeDrift({ status: "fetch-error", latestVersion: null, drifted: false, reason: "HTTP 503" }))).toBe(true)
    expect(isStrictDriftFailure(makeDrift({ status: "error", latestVersion: null, drifted: false, reason: "network timeout" }))).toBe(true)
    expect(isStrictDriftFailure(makeDrift({ status: "unavailable", latestVersion: null, drifted: false, reason: "registry unreachable" }))).toBe(true)
  })

  test("hasStrictFailure and computeOverallOk fail under --strict for drift, fetch errors, and missing bayleaf", () => {
    const clean = [makeDrift({ status: "ok", drifted: false })]
    const offline = [makeDrift({ status: "skipped-offline", latestVersion: null, drifted: false })]
    const drifted = [makeDrift({ status: "drifted", latestVersion: "20.0.0", drifted: true })]
    const fetchError = [makeDrift({ status: "fetch-error", latestVersion: null, drifted: false, reason: "HTTP 500" })]
    const errorEntry = [makeDrift({ status: "error", latestVersion: null, drifted: false, reason: "dns" })]
    const unavailableEntry = [makeDrift({ status: "unavailable", latestVersion: null, drifted: false, reason: "offline" })]

    expect(hasStrictFailure(true, okSpecReport(true), clean)).toBe(false)
    expect(computeOverallOk(true, okSpecReport(true), offline)).toBe(true)

    expect(hasStrictFailure(true, okSpecReport(true), drifted)).toBe(true)
    expect(computeOverallOk(true, okSpecReport(true), drifted)).toBe(false)

    expect(hasStrictFailure(true, okSpecReport(true), fetchError)).toBe(true)
    expect(computeOverallOk(true, okSpecReport(true), fetchError)).toBe(false)

    expect(hasStrictFailure(true, okSpecReport(true), errorEntry)).toBe(true)
    expect(computeOverallOk(true, okSpecReport(true), errorEntry)).toBe(false)

    expect(hasStrictFailure(true, okSpecReport(true), unavailableEntry)).toBe(true)
    expect(computeOverallOk(true, okSpecReport(true), unavailableEntry)).toBe(false)

    expect(hasStrictFailure(true, okSpecReport(false), clean)).toBe(true)
    expect(computeOverallOk(true, okSpecReport(false), clean)).toBe(false)

    expect(hasStrictFailure(false, okSpecReport(false), drifted)).toBe(false)
    expect(computeOverallOk(false, okSpecReport(false), fetchError)).toBe(true)
  })

  test("CLI exits non-zero under --offline --strict --json when bayleaf is unavailable", () => {
    const res = spawnSync(process.execPath, [DRIFT_SCRIPT, "--offline", "--strict", "--json"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 120_000,
      env: { ...process.env, BAYLEAF_PATH: "/nonexistent/bayleaf-binary" },
    })
    expect(res.status).toBe(1)
    const report = JSON.parse(res.stdout) as { readonly ok: boolean; readonly strict: boolean; readonly specReport: { readonly bayleafAvailable: boolean } }
    expect(report.ok).toBe(false)
    expect(report.strict).toBe(true)
    expect(report.specReport.bayleafAvailable).toBe(false)
  }, 120_000)
})
