// The JavaScript examples must report these findings and no others.
import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { join, resolve } from "node:path"
import type { VerificationReceipt } from "../src/receipt"

const ROOT = resolve(import.meta.dir, "..")
const CLI = join(ROOT, "src/bin/screenproof.ts")

const check = (project: string) => {
  const run = spawnSync(process.execPath, [CLI, "check", join(ROOT, "examples/javascript", project), "--json", "--no-cache", "--no-config"], {
    cwd: ROOT,
    encoding: "utf8",
    timeout: 25_000,
  })
  const receipt = JSON.parse(run.stdout) as VerificationReceipt
  return {
    status: run.status,
    findings: receipt.findings.map((f) => `${f.severity} ${f.code} ${f.location} ${f.level}`).toSorted(),
    proved: receipt.proved.map((p) => `${p.ruleId} ${p.subject} ${p.level}`),
    receipt,
  }
}

const verified = (file: string) => {
  const run = spawnSync(process.execPath, [CLI, "contracts", join(ROOT, "examples/javascript", file), "--json", "--no-cache"], { cwd: ROOT, encoding: "utf8", timeout: 25_000 })
  return (JSON.parse(run.stdout) as { files: { verifiedFunctions: string[] }[] }).files.flatMap((f) => f.verifiedFunctions).toSorted()
}

describe("JavaScript examples", () => {
  test("plain JavaScript reports each seeded bug and proves each safe version", () => {
    const { status, findings, proved, receipt } = check("plain")
    expect(status).toBe(1)
    expect(findings).toEqual([
      "error ts/bounds-out-of-range proration.js:21 static-ir-proved",
      "error ts/div-by-zero proration.js:8 smt-proved",
      "error ts/integer-overflow-nan proration.js:21 static-ir-proved",
      "error ts/integer-overflow-nan proration.js:33 static-ir-proved",
      "error ts/non-termination proration.js:43 static-ir-proved",
    ])
    expect(receipt.findings.find((f) => f.code === "ts/div-by-zero")?.counterexample).toBe("days = 0, divisor = 0")
    expect(proved).toContain("ts/div-by-zero proration.js:13 smt-proved")
    expect(proved).toContain("ts/bounds-out-of-range proration.js:27 static-ir-proved")
    expect(proved).toContain("ts/non-termination proration.js:51 static-ir-proved")
  })

  test("JSDoc types give contracts and element types", () => {
    const { status, findings, proved } = check("jsdoc")
    expect(status).toBe(1)
    expect(findings).toEqual([
      "error ts/bounds-out-of-range escrow.js:58 smt-proved",
      "error ts/contract-violation escrow.js:14 smt-proved",
      "error ts/div-by-zero escrow.js:41 smt-proved",
    ])
    expect(proved).toEqual(["ts/div-by-zero escrow.js:49 smt-proved", "ts/bounds-out-of-range escrow.js:66 smt-proved"])
    expect(verified("jsdoc/escrow.js")).toEqual(["refund", "safeChargeWithFee"])
  })

  test("CommonJS calls keep the caller values and the callee body", () => {
    const { status, findings } = check("commonjs")
    expect(status).toBe(1)
    expect(findings).toEqual([
      "error ts/contract-violation server.js:22 smt-proved",
      "error ts/div-by-zero ledger.js:6 smt-proved",
      "error ts/div-by-zero server.js:8 static-ir-proved",
    ])
    expect(verified("commonjs/server.js")).toEqual(["safeInvoice"])
  })
})
