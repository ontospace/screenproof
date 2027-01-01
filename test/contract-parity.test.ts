import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { loadTypeScript } from "../src/verify/ast-utils"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { lowerTsModule, parseContractLines, verifyTsFilesWithBayleaf } from "../src/verify/ts-dafny"

const ROOT = join(import.meta.dir, "..")
const HAS_NATIVE_BAYLEAF = findBayleafBinary() !== undefined

const CORE_CONTRACT_FILES = [
  "src/browser/geometry-rules.ts",
  "src/check/algebra/rules.ts",
  "src/check/focus/rules.ts",
  "src/check/i18n/rules.ts",
  "src/check/plasticity/rules.ts",
  "src/check/protocol/rules.ts",
  "src/check/routing/rules.ts",
  "src/check/statechart/rules.ts",
  "src/check/timing/rules.ts",
  "src/kernel/options-rules.ts",
  "src/machine-rules.ts",
  "src/predicates.ts",
  "src/testing/prng.ts",
  "src/verify/audit-rules.ts",
] as const

describe("contract-parity across core rule modules", () => {
  it("parses and lowers every core rule module with zero unread or assume findings", async () => {
    const ts = (await loadTypeScript())!
    expect(CORE_CONTRACT_FILES.length).toBe(14)
    for (const rel of CORE_CONTRACT_FILES) {
      const code = readFileSync(join(ROOT, rel), "utf8")
      const parsed = await parseContractLines(ts, code, rel)
      expect(parsed.directives.length).toBeGreaterThan(0)
      expect(parsed.findings.filter((f) => f.ruleId === "ts/contract-assume-forbidden")).toHaveLength(0)

      const sf = await parseSource(rel, code)
      const mod = await lowerTsModule(ts, sf)
      const unread = mod.findings.filter((f) => f.ruleId === "ts/contract-unread-annotation")
      expect(unread, `Unexpected unread annotations in ${rel}: ${unread.map((u) => u.message).join("; ")}`).toHaveLength(0)
      expect(mod.functions.some((f) => f.hasContracts)).toBe(true)
    }
  }, 20_000)

  it("verifies all 14 core rule modules via real Bayleaf", async () => {
    if (!HAS_NATIVE_BAYLEAF) return
    const files = CORE_CONTRACT_FILES.map((rel) => ({ filePath: rel, code: readFileSync(join(ROOT, rel), "utf8") }))
    const results = await verifyTsFilesWithBayleaf(files, { timeoutMs: 20_000 })
    const failed = results.filter((r) => r.status !== "verified")
    for (const f of failed) {
      console.error(`PARITY GAP ${f.filePath}: status=${f.status} reason=${f.reason}\n${f.dfySource}`)
    }
    expect(failed.map((f) => f.filePath)).toEqual([])
    expect(results.filter((r) => r.status === "verified")).toHaveLength(CORE_CONTRACT_FILES.length)
  }, 20_000)
})
