import { test, expect } from "bun:test"
import { createReceipt, type ReceiptFinding } from "../src/receipt"
import { formatPrettyReceipt } from "../src/bin/format"
import { formatAgentReceiptOutput } from "../src/bin/agent-output"

test("cross-pass duplicates require identical evidence, severity and source position", async () => {
  const a: ReceiptFinding = {
    severity: "error",
    code: "ts/div-by-zero",
    location: "./src/a.ts:17:9",
    message: "Zero divisor",
    level: "smt-proved",
    counterexample: "x=0",
    meta: { logic: "QF_FP", queryDigest: "ab" },
  }
  const b: ReceiptFinding = {
    message: a.message,
    location: "src\\a.ts:17",
    column: 9,
    code: a.code,
    level: a.level!,
    severity: "error",
    meta: { queryDigest: "ab", logic: "QF_FP" },
    counterexample: "x=0",
  }
  const changed = [{ column: 10 }, { counterexample: "y=0" }, { meta: { logic: "QF_FP", queryDigest: "bc" } }, { location: "src/a.ts:other:17" }, { replayToken: "other" }]
  const inc: ReceiptFinding = { ...b, level: "unverified", severity: "inconclusive", message: "Unknown divisor type" }
  const result = createReceipt({ target: ".", proved: [], findings: [inc, a, b, ...changed.map((diff) => ({ ...b, ...diff }))] })
  expect(result.findings).toEqual([inc, a, ...changed.map((diff) => ({ ...b, ...diff }))])
  const pretty = await formatPrettyReceipt(result, result.findings, { color: false, suppressFixHint: true })
  expect(pretty).toContain("Violations (6)")
  expect(pretty).toContain("Inconclusive (1)")
  expect(pretty.indexOf("Zero divisor")).toBeLessThan(pretty.indexOf("Unknown divisor type"))
  const agent = JSON.parse(await formatAgentReceiptOutput(result, 1, { baseDir: ".", suppressFixHint: true }))
  expect(agent).toMatchObject({ findingCount: 7, violationCount: 6, inconclusiveCount: 1, violationsByRule: { [a.code]: 6 }, inconclusiveByRule: { [a.code]: 1 } })
})
