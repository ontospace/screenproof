import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { existsSync } from "node:fs"
import { join, resolve } from "node:path"
import type { VerificationReceipt } from "../src/receipt"

const ROOT = resolve(import.meta.dir, "..")
const DIST_CLI = join(ROOT, "dist/bin/screenproof.mjs")
const SRC_CLI = join(ROOT, "src/bin/screenproof.ts")
const CLI_PATH = existsSync(DIST_CLI) ? DIST_CLI : SRC_CLI
const EXAMPLES_DIR = join(ROOT, "examples")

const GIBBERISH_RE = /DafnyDt!|poly!|\bv_\d+__|_module\.|\(define-fun|\$Is_|\$Heap|!val!|http:cmd\d|(?<!\.)\.\.(?!\.|\/)/

describe("output legibility", () => {
  test("examples pretty and JSON output contain zero solver/internal gibberish symbols", () => {
    const pretty = spawnSync(process.execPath, [CLI_PATH, "check", EXAMPLES_DIR, "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 120_000,
    })
    expect(pretty.error, pretty.stderr).toBeUndefined()
    expect(pretty.signal, pretty.stderr).toBeNull()
    expect(pretty.status, pretty.stderr).toBe(1)
    expect(pretty.stdout).not.toMatch(GIBBERISH_RE)
    expect(pretty.stdout).not.toContain('Invariant violated after "')

    const jsonRes = spawnSync(process.execPath, [CLI_PATH, "check", EXAMPLES_DIR, "--json", "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 120_000,
    })
    expect(jsonRes.error, jsonRes.stderr).toBeUndefined()
    expect(jsonRes.signal, jsonRes.stderr).toBeNull()
    expect(jsonRes.status, jsonRes.stderr).toBe(1)
    const receipt = JSON.parse(jsonRes.stdout) as VerificationReceipt
    expect(receipt.findings.length).toBeGreaterThan(0)
    for (const f of receipt.findings) {
      expect(f.message.trim().length).toBeGreaterThan(10)
      expect(f.message).not.toMatch(GIBBERISH_RE)
      if (f.counterexample !== undefined) {
        expect(f.counterexample).not.toMatch(GIBBERISH_RE)
      }
    }
  }, 180_000)
})
