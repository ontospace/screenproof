// Tests for single-source solver timeout default, parseTimeoutFlag edge cases, and --timeout CLI flag.
import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { join, resolve } from "node:path"
import { parseCliArgs } from "../src/bin/cli-args"
import { DEFAULT_SOLVER_TIMEOUT_MS, parseTimeoutFlag } from "../src/verify/timeouts"

const ROOT = resolve(import.meta.dir, "..")
const CLI_PATH = join(ROOT, "src/bin/screenproof.ts")

const runCli = (args: readonly string[]) => {
  const res = spawnSync(process.execPath, [CLI_PATH, ...args], {
    cwd: ROOT,
    encoding: "utf8",
    timeout: 15_000,
  })
  return {
    status: res.status ?? -1,
    stdout: res.stdout ?? "",
    stderr: res.stderr ?? "",
  }
}

describe("solver timeout single source of truth & --timeout CLI flag", () => {
  test("DEFAULT_SOLVER_TIMEOUT_MS is 40_000", () => {
    expect(DEFAULT_SOLVER_TIMEOUT_MS).toBe(40_000)
  })

  test("parseTimeoutFlag accepts positive integer ms and seconds", () => {
    expect(parseTimeoutFlag("45000")).toBe(45_000)
    expect(parseTimeoutFlag("30000ms")).toBe(30_000)
    expect(parseTimeoutFlag("30000MS")).toBe(30_000)
    expect(parseTimeoutFlag("45s")).toBe(45_000)
    expect(parseTimeoutFlag("45S")).toBe(45_000)
    expect(parseTimeoutFlag(" 12s ")).toBe(12_000)
    expect(parseTimeoutFlag("1")).toBe(1)
  })

  test("parseTimeoutFlag rejects zero, negatives, floats, junk, and overflow", () => {
    for (const raw of ["0", "0ms", "0s", "-5s", "-100", "1.5s", "1.5", "NaN", "Infinity", "", "   ", "abc", "45m", "45 s", "99999999999999999999s"]) {
      expect(parseTimeoutFlag(raw)).toBeUndefined()
    }
  })

  test("parseCliArgs threads valid --timeout values and omits when unset", () => {
    expect(parseCliArgs(["check", "."]).timeout).toBeUndefined()
    expect(parseCliArgs(["check", ".", "--timeout", "45000"]).timeout).toBe(45_000)
    expect(parseCliArgs(["check", ".", "--timeout", "45s"]).timeout).toBe(45_000)
    expect(parseCliArgs(["check", ".", "--timeout", "30000ms"]).timeout).toBe(30_000)
  })

  test("parseCliArgs throws on invalid --timeout values", () => {
    expect(() => parseCliArgs(["check", ".", "--timeout", "0"])).toThrow(/--timeout/)
    expect(() => parseCliArgs(["check", ".", "--timeout", "-5s"])).toThrow(/--timeout/)
    expect(() => parseCliArgs(["check", ".", "--timeout", "abc"])).toThrow(/--timeout/)
  })

  test("CLI exits 2 on invalid --timeout and documents default 40s in --help", () => {
    for (const bad of ["0", "-5s", "abc"]) {
      const res = runCli(["check", ".", "--timeout", bad])
      expect(res.status).toBe(2)
      expect(res.stderr).toContain("--timeout")
    }
    const help = runCli(["--help"])
    expect(help.status).toBe(0)
    expect(help.stdout).toContain("--timeout <ms|Ns>")
    expect(help.stdout).toContain("default: 40s")
  })
})
